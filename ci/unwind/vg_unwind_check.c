/*
 * vg_unwind_check: checks the unwind information of the verified functions of
 * a program, as BoringSSL's `unwind_tests` does for its assembly, but from
 * outside the program: it runs the program under ptrace, stops it at the
 * entry of the first calls of each function the symbol file lists, steps it
 * one instruction at a time until the function returns (the functions it
 * calls included), and at every instruction it has not checked before (the
 * rules at an address do not change) unwinds the stack with libunwind
 * (`libunwind-ptrace`) and checks that it finds the caller:
 *
 *   - the first frame whose stack pointer is not below the one at entry has
 *     the return address the call stored, as its instruction pointer, and
 *     the caller's stack pointer (the one at entry plus 8), and every frame
 *     before it is in the listed functions;
 *   - every callee-saved register (rbx, rbp, r12-r15) whose value libunwind
 *     gives for that frame holds its value at entry (a register the
 *     information says is not known, `.cfi_undefined`, has none);
 *   - the unwind never stops inside the listed functions.
 *
 * x86-64 Linux only.
 *
 * Usage: vg_unwind_check [-R] [-c calls] [-s steps] SYMFILE -- PROGRAM [ARGS...]
 *
 * SYMFILE lists one function a line, "<hex address> <hex size> <name>", the
 * address as the symbol table gives it (`nm -S`). `-c` is the number of calls
 * of each function to check (default 2), `-s` the most instructions to step
 * through in one call (default 100000): the rest of a longer call runs
 * unchecked.
 * A walk that libunwind ends inside the functions, as it does at a frame
 * whose rules say `rbp` is not known, is counted, not failed; `-R` does not
 * check `rbp`, for code whose rules about it were removed, so that the walk
 * goes on and the rest is checked.
 * Exits 0 if the program exited 0, at least one instruction was checked and no
 * check failed.
 */
#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <inttypes.h>
#include <libunwind-ptrace.h>
#include <limits.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/types.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

struct fn {
  uint64_t start, end;
  char *name;
  long calls;   /* calls checked */
  long points;  /* instructions checked */
  int armed;
  long orig;    /* the byte at `start` before the breakpoint */
};

static struct fn *fns;
static size_t nfns;
static long max_calls = 2, max_steps = 100000;
static long failures, points, calls, truncated;
static int skip_rbp;
static unw_addr_space_t as;

static void die(const char *what);

/* The addresses already checked: the rules at an address are the same at
 * every visit, so a loop's are checked once, and stepping on is cheap. */
static uint64_t *seen;
static size_t seen_cap, seen_n;

static int seen_add(uint64_t a) {
  if (2 * (seen_n + 1) > seen_cap) {
    size_t cap = seen_cap ? 2 * seen_cap : 1 << 16;
    uint64_t *t = calloc(cap, sizeof *t), *old = seen;
    if (!t) die("calloc");
    seen = t, seen_cap = cap, seen_n = 0;
    for (size_t i = 0; old && i < cap / 2; i++)
      if (old[i]) seen_add(old[i]);
    free(old);
  }
  size_t i = (a * 0x9e3779b97f4a7c15ULL) >> 20 & (seen_cap - 1);
  for (; seen[i]; i = (i + 1) & (seen_cap - 1))
    if (seen[i] == a) return 0;
  seen[i] = a, seen_n++;
  return 1;
}

/* Return-address breakpoints already removed: a thread other than the one
 * checked may have stopped at one before it was. */
static uint64_t stale[4096];
static size_t nstale;

static void die(const char *what) {
  perror(what);
  exit(2);
}

static struct fn *find(uint64_t ip) {
  for (size_t i = 0; i < nfns; i++)
    if (fns[i].start <= ip && ip < fns[i].end) return &fns[i];
  return NULL;
}

static long peek(pid_t tid, uint64_t a) {
  errno = 0;
  long w = ptrace(PTRACE_PEEKDATA, tid, (void *)a, NULL);
  if (errno) die("PTRACE_PEEKDATA");
  return w;
}

static void poke(pid_t tid, uint64_t a, long w) {
  if (ptrace(PTRACE_POKEDATA, tid, (void *)a, (void *)w) == -1) die("PTRACE_POKEDATA");
}

static void getregs(pid_t tid, struct user_regs_struct *r) {
  if (ptrace(PTRACE_GETREGS, tid, NULL, r) == -1) die("PTRACE_GETREGS");
}

static void setregs(pid_t tid, struct user_regs_struct *r) {
  if (ptrace(PTRACE_SETREGS, tid, NULL, r) == -1) die("PTRACE_SETREGS");
}

static void arm(pid_t tid) {
  for (size_t i = 0; i < nfns; i++) {
    struct fn *f = &fns[i];
    if (f->armed || f->calls >= max_calls) continue;
    long w = peek(tid, f->start);
    f->orig = w & 0xff;
    poke(tid, f->start, (w & ~0xffL) | 0xcc);
    f->armed = 1;
  }
}

static void disarm(pid_t tid) {
  for (size_t i = 0; i < nfns; i++)
    if (fns[i].armed) {
      poke(tid, fns[i].start, (peek(tid, fns[i].start) & ~0xffL) | fns[i].orig);
      fns[i].armed = 0;
    }
}

/* What the unwind must find at every instruction of a call. */
struct entry {
  struct fn *f;
  uint64_t sp, ra;
  uint64_t saved[6];
};

static const int saved_regs[6] = {UNW_X86_64_RBP, UNW_X86_64_RBX, UNW_X86_64_R12,
                                  UNW_X86_64_R13, UNW_X86_64_R14, UNW_X86_64_R15};
static const char *const saved_names[6] = {"rbp", "rbx", "r12", "r13", "r14", "r15"};

static void fail(const struct entry *e, uint64_t ip, const char *fmt, ...)
    __attribute__((format(printf, 3, 4)));

static void fail(const struct entry *e, uint64_t ip, const char *fmt, ...) {
  failures++;
  if (failures > 50) return;
  struct fn *at = find(ip);
  fprintf(stderr, "FAIL: in a call of %s, at %s+0x%" PRIx64 ": ", e->f->name,
          at ? at->name : "?", at ? ip - at->start : ip);
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
}

/* `ui`: libunwind-ptrace's view of the thread, made once a call (it keeps
 * the binary's unwind tables it reads). */
static void check(void *ui, const struct entry *e, uint64_t rip) {
  unw_cursor_t c;
  int r = unw_init_remote(&c, as, ui);
  if (r < 0) {
    fail(e, rip, "unw_init_remote: %d", r);
    goto out;
  }
  for (int depth = 0; depth < 256; depth++) {
    unw_word_t ip, sp;
    unw_get_reg(&c, UNW_REG_IP, &ip);
    unw_get_reg(&c, UNW_REG_SP, &sp);
    /* The frames of the call's own callees are below its entry stack
     * pointer; the first frame at or above it must be its caller's. */
    if (depth > 0 && sp >= e->sp + 8) {
      if (ip != e->ra)
        fail(e, rip, "the caller's return address is 0x%" PRIx64 ", not 0x%" PRIx64,
             (uint64_t)ip, e->ra);
      if (sp != e->sp + 8)
        fail(e, rip, "the caller's stack pointer is 0x%" PRIx64 ", not 0x%" PRIx64,
             (uint64_t)sp, e->sp + 8);
      for (int i = skip_rbp; i < 6; i++) {
        unw_word_t v;
        if (unw_get_reg(&c, saved_regs[i], &v) == 0 && v != e->saved[i])
          fail(e, rip, "the caller's %s is 0x%" PRIx64 ", not 0x%" PRIx64, saved_names[i],
               (uint64_t)v, e->saved[i]);
      }
      goto out;
    }
    if (!find(ip)) {
      fail(e, rip, "frame %d, below the caller's stack pointer, is at 0x%" PRIx64
           ", outside the verified functions", depth, (uint64_t)ip);
      goto out;
    }
    r = unw_step(&c);
    if (r == 0) {
      /* libunwind ends the chain at a frame whose rules say `rbp` is not
       * known (x86_64/Gstep.c: "end of call-chain is marked with a NULL RBP
       * or undefined return address"), which the rules of a function that
       * writes `rbp` say: a walk from here stops, but finds no wrong
       * caller. Run with -R on code without that rule to check the rest. */
      truncated++;
      goto out;
    }
    if (r < 0) {
      fail(e, rip, "the unwind stopped (%d) in %s, %d frames up", r, find(ip)->name, depth);
      goto out;
    }
  }
  fail(e, rip, "no caller in 256 frames");
out:
  points++;
}

static int wait_tid(pid_t tid) {
  int st;
  if (waitpid(tid, &st, __WALL) == -1) die("waitpid");
  if (WIFEXITED(st) || WIFSIGNALED(st)) {
    fprintf(stderr, "vg_unwind_check: the thread %d ended in a checked call\n", tid);
    exit(2);
  }
  return st;
}

/* The thread `tid` stopped at the breakpoint at the entry of `f`. */
static void check_call(pid_t tid, struct fn *f, struct user_regs_struct *regs) {
  disarm(tid);
  regs->rip = f->start;
  setregs(tid, regs);
  struct entry e = {.f = f, .sp = regs->rsp, .ra = (uint64_t)peek(tid, regs->rsp)};
  e.saved[0] = regs->rbp, e.saved[1] = regs->rbx, e.saved[2] = regs->r12;
  e.saved[3] = regs->r13, e.saved[4] = regs->r14, e.saved[5] = regs->r15;
  f->calls++, calls++;
  void *ui = _UPT_create(tid);
  if (!ui) die("_UPT_create");
  int sig = 0;
  for (long steps = 0;; steps++) {
    struct fn *at = find(regs->rip);
    if (regs->rip == e.ra && regs->rsp == e.sp + 8) goto done;
    if (!at) {
      fail(&e, regs->rip, "left the verified functions at 0x%llx", regs->rip);
      goto done;
    }
    if (steps == max_steps) break;
    if (seen_add(regs->rip)) {
      check(ui, &e, regs->rip);
      at->points++;
    }
    if (ptrace(PTRACE_SINGLESTEP, tid, NULL, (void *)(long)sig) == -1) die("PTRACE_SINGLESTEP");
    int st = wait_tid(tid);
    sig = WIFSTOPPED(st) && WSTOPSIG(st) != SIGTRAP ? WSTOPSIG(st) : 0;
    getregs(tid, regs);
  }
  /* Run the rest of the call unchecked, to a breakpoint at its return
   * address. */
  long orig = peek(tid, e.ra) & 0xff;
  poke(tid, e.ra, (peek(tid, e.ra) & ~0xffL) | 0xcc);
  for (;;) {
    if (ptrace(PTRACE_CONT, tid, NULL, (void *)(long)sig) == -1) die("PTRACE_CONT");
    int st = wait_tid(tid);
    sig = WIFSTOPPED(st) && WSTOPSIG(st) != SIGTRAP ? WSTOPSIG(st) : 0;
    if (sig) continue;
    getregs(tid, regs);
    if (regs->rip - 1 == e.ra) break;
  }
  poke(tid, e.ra, (peek(tid, e.ra) & ~0xffL) | orig);
  if (nstale < sizeof stale / sizeof stale[0]) stale[nstale++] = e.ra;
  regs->rip = e.ra;
  setregs(tid, regs);
  if (regs->rsp != e.sp + 8)
    fail(&e, e.ra, "returned with the stack pointer 0x%llx", regs->rsp);
done:
  _UPT_destroy(ui);
}

static uint64_t load_base(pid_t pid, const char *path) {
  char real[PATH_MAX], maps[64], line[PATH_MAX + 128];
  if (!realpath(path, real)) die(path);
  FILE *f = fopen(path, "rb");
  if (!f) die(path);
  Elf64_Ehdr eh;
  if (fread(&eh, sizeof eh, 1, f) != 1) die("reading the ELF header");
  fclose(f);
  if (eh.e_type != ET_DYN) return 0;
  snprintf(maps, sizeof maps, "/proc/%d/maps", pid);
  f = fopen(maps, "r");
  if (!f) die(maps);
  while (fgets(line, sizeof line, f)) {
    uint64_t lo, off;
    int n = 0;
    if (sscanf(line, "%" SCNx64 "-%*x %*s %" SCNx64 " %*s %*s %n", &lo, &off, &n) < 2 ||
        !n)
      continue;
    char *p = line + n;
    p[strcspn(p, "\n")] = 0;
    if (off == 0 && strcmp(p, real) == 0) {
      fclose(f);
      return lo;
    }
  }
  fprintf(stderr, "vg_unwind_check: %s is not mapped\n", real);
  exit(2);
}

static void read_syms(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) die(path);
  char line[4096];
  size_t cap = 0;
  while (fgets(line, sizeof line, f)) {
    uint64_t a, n;
    char name[4000];
    if (sscanf(line, "%" SCNx64 " %" SCNx64 " %3999s", &a, &n, name) != 3 || n == 0) continue;
    if (nfns == cap) {
      cap = cap ? 2 * cap : 256;
      fns = realloc(fns, cap * sizeof *fns);
      if (!fns) die("realloc");
    }
    fns[nfns++] = (struct fn){.start = a, .end = a + n, .name = strdup(name)};
  }
  fclose(f);
  if (!nfns) {
    fprintf(stderr, "vg_unwind_check: no functions in %s\n", path);
    exit(2);
  }
}

int main(int argc, char **argv) {
  int opt;
  while ((opt = getopt(argc, argv, "+c:s:R")) != -1) {
    if (opt == 'R') skip_rbp = 1;
    else if (opt == 'c') max_calls = atol(optarg);
    else if (opt == 's') max_steps = atol(optarg);
    else return 2;
  }
  if (argc - optind < 3 || strcmp(argv[optind + 1], "--") != 0) {
    fprintf(stderr, "usage: %s [-R] [-c calls] [-s steps] SYMFILE -- PROGRAM [ARGS...]\n", argv[0]);
    return 2;
  }
  read_syms(argv[optind]);
  char **prog = &argv[optind + 2];

  as = unw_create_addr_space(&_UPT_accessors, 0);
  if (!as) die("unw_create_addr_space");

  pid_t pid = fork();
  if (pid == -1) die("fork");
  if (pid == 0) {
    ptrace(PTRACE_TRACEME, 0, NULL, NULL);
    execvp(prog[0], prog);
    die(prog[0]);
  }
  int st;
  if (waitpid(pid, &st, 0) == -1 || !WIFSTOPPED(st)) die("waiting for exec");
  if (ptrace(PTRACE_SETOPTIONS, pid, NULL,
             (void *)(long)(PTRACE_O_TRACECLONE | PTRACE_O_EXITKILL)) == -1)
    die("PTRACE_SETOPTIONS");
  uint64_t base = load_base(pid, prog[0]);
  for (size_t i = 0; i < nfns; i++) fns[i].start += base, fns[i].end += base;
  arm(pid);
  if (ptrace(PTRACE_CONT, pid, NULL, NULL) == -1) die("PTRACE_CONT");

  int status = 2;
  for (;;) {
    pid_t tid = waitpid(-1, &st, __WALL);
    if (tid == -1) {
      if (errno == ECHILD) break;
      die("waitpid");
    }
    if (WIFEXITED(st) || WIFSIGNALED(st)) {
      if (tid == pid) status = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
      continue;
    }
    int sig = WSTOPSIG(st);
    if (sig == SIGTRAP && (st >> 16) != 0) sig = 0;  /* a ptrace event: a new thread */
    else if (sig == SIGSTOP) sig = 0;                /* a new thread's first stop */
    else if (sig == SIGTRAP) {
      struct user_regs_struct regs;
      getregs(tid, &regs);
      struct fn *f = find(regs.rip - 1);
      int known = 0;
      for (size_t i = 0; i < nstale; i++) known |= stale[i] == regs.rip - 1;
      if (f && f->start == regs.rip - 1 && f->armed) {
        check_call(tid, f, &regs);
        arm(tid);
        sig = 0;
      } else if (known || (f && f->start == regs.rip - 1)) {
        /* A breakpoint removed while this thread was stopped at it. */
        regs.rip -= 1;
        setregs(tid, &regs);
        sig = 0;
      }
    }
    ptrace(PTRACE_CONT, tid, NULL, (void *)(long)sig);
  }

  long hit = 0;
  for (size_t i = 0; i < nfns; i++) hit += fns[i].points > 0;
  printf("vg_unwind_check: %ld of %zu functions checked, %ld calls and %ld instructions "
         "checked (at %ld the walk stopped, rbp unknown), %ld failures; the program exited %d\n",
         hit, nfns, calls, points, truncated, failures, status);
  return status == 0 && failures == 0 && points > 0 ? 0 : 1;
}
