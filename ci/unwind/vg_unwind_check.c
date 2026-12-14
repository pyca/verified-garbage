/*
 * vg_unwind_check: checks the unwind information of the verified functions of
 * a program, as BoringSSL's `unwind_tests` does for its assembly, but from
 * outside the program: it runs the program under ptrace, stops it at the
 * entry of the first calls of each function the symbol file lists, steps it
 * one instruction at a time until the function returns (the functions it
 * calls included, but those it has already stepped through to their return
 * as often as `-c` says, which it runs at full speed to their return address:
 * from inside them, the walk reads the caller's rules at the return address,
 * which do not depend on the call), and at every instruction it has not
 * checked before (the
 * rules at an address do not change) unwinds the stack with libunwind
 * (`libunwind-ptrace`) and checks that it finds the caller:
 *
 *   - the first frame whose stack pointer is not below the one at entry has
 *     the return address the call stored, as its instruction pointer, and
 *     the caller's stack pointer (the one at entry plus 8), and every frame
 *     before it is in the listed functions;
 *   - every callee-saved register (rbx, rbp, r12-r15) whose value libunwind
 *     gives for that frame holds its value at entry (a register the
 *     information says is not known, `.cfi_undefined`, has none), but in a
 *     call of an internal function, whose rules leave the registers it
 *     writes as in its caller ("same value", `TCB/Unwind.lean`): those
 *     calls' callers' registers are checked by the calls of the functions
 *     called from outside around them, from the same points;
 *   - the unwind never stops inside the listed functions.
 *
 * x86-64 Linux only.
 *
 * Usage: vg_unwind_check [-R] [-c calls] [-s steps] [-n steps] SYMFILE -- PROGRAM [ARGS...]
 *
 * SYMFILE lists one function a line, "<hex address> <hex size> <name>", the
 * address as the symbol table gives it (`nm -S`), then any of the words
 * "strict", for a function whose rules recover every callee-saved register:
 * a walk from inside a call of it that stops fails; and "internal", for a
 * function only the verified functions call, whose callers' registers are
 * not checked. `-c` is the number of calls
 * of each function to check (default 2), `-s` the most instructions to step
 * through in one call (default 100000), `-n` the most in a row that reach no
 * instruction not checked before (default 20000: a long loop, whose
 * instructions are checked on its first pass): the rest of the call runs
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
#include <fcntl.h>
#include <unistd.h>

struct fn {
  uint64_t start, end;
  char *name;
  long calls;   /* calls checked */
  long done;    /* calls stepped through, entry to return */
  long points;  /* instructions checked */
  int armed;
  long orig;    /* the byte at `start` before the breakpoint */
  int strict;   /* a walk from inside a call of it must not stop */
  int internal; /* only verified functions call it: its caller's registers are not checked */
  long stops;   /* walks from inside its calls that stopped */
};

static struct fn *fns;
static size_t nfns;
static long max_calls = 2, max_steps = 100000, max_stale = 20000;
static long failures, points, calls, truncated;
static int skip_rbp;
static unw_addr_space_t as;

static void die(const char *what);

/* A set of nonzero addresses. */
struct set {
  uint64_t *a;
  size_t cap, n;
};

/* Adds `x`; returns whether it was not in the set. */
static int set_add(struct set *s, uint64_t x) {
  if (2 * (s->n + 1) > s->cap) {
    size_t cap = s->cap ? 2 * s->cap : 1 << 16, old_cap = s->cap;
    uint64_t *t = calloc(cap, sizeof *t), *old = s->a;
    if (!t) die("calloc");
    s->a = t, s->cap = cap, s->n = 0;
    for (size_t i = 0; i < old_cap; i++)
      if (old[i]) set_add(s, old[i]);
    free(old);
  }
  size_t i = (x * 0x9e3779b97f4a7c15ULL) >> 20 & (s->cap - 1);
  for (; s->a[i]; i = (i + 1) & (s->cap - 1))
    if (s->a[i] == x) return 0;
  s->a[i] = x, s->n++;
  return 1;
}

static int set_has(struct set *s, uint64_t x) {
  if (!s->cap) return 0;
  size_t i = (x * 0x9e3779b97f4a7c15ULL) >> 20 & (s->cap - 1);
  for (; s->a[i]; i = (i + 1) & (s->cap - 1))
    if (s->a[i] == x) return 1;
  return 0;
}

/* The addresses already checked: the rules at an address are the same at
 * every visit, so a loop's are checked once, and stepping on is cheap. */
static struct set seen;

/* Return-address breakpoints already removed: a thread other than the one
 * checked may have stopped at one before it was. */
static struct set stale;

static void die(const char *what) {
  perror(what);
  exit(2);
}

/* `fns` is sorted by address, and its functions do not overlap. */
static struct fn *find(uint64_t ip) {
  size_t lo = 0, hi = nfns;
  while (lo < hi) {
    size_t m = lo + (hi - lo) / 2;
    if (ip < fns[m].start) hi = m;
    else if (ip >= fns[m].end) lo = m + 1;
    else return &fns[m];
  }
  return NULL;
}

static int by_start(const void *a, const void *b) {
  uint64_t x = ((const struct fn *)a)->start, y = ((const struct fn *)b)->start;
  return x < y ? -1 : x > y;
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

/* libunwind-ptrace reads the program's memory a word, and a register, at a
 * time, each with a ptrace call: hundreds of calls an unwind. The accessors
 * below read instead the pages of its read-only, non-executable mappings
 * (where the unwind tables are, and no breakpoint) once, from
 * /proc/PID/mem, and the registers of the frame the walk starts from from
 * those the checker holds. */
static int mem_fd = -1;
static struct user_regs_struct *cur_regs;

struct ro {
  uint64_t lo, hi;
};
static struct ro *ros;
static size_t nros;

static void read_maps(pid_t pid) {
  char path[64], line[PATH_MAX + 128];
  snprintf(path, sizeof path, "/proc/%d/maps", pid);
  FILE *f = fopen(path, "r");
  if (!f) die(path);
  size_t cap = 0;
  while (fgets(line, sizeof line, f)) {
    uint64_t lo, hi;
    char perms[8];
    if (sscanf(line, "%" SCNx64 "-%" SCNx64 " %7s", &lo, &hi, perms) != 3) continue;
    if (perms[0] != 'r' || perms[1] != '-' || perms[2] != '-') continue;
    if (nros == cap) {
      cap = cap ? 2 * cap : 64;
      ros = realloc(ros, cap * sizeof *ros);
      if (!ros) die("realloc");
    }
    ros[nros++] = (struct ro){lo, hi};
  }
  fclose(f);
  snprintf(path, sizeof path, "/proc/%d/mem", pid);
  mem_fd = open(path, O_RDONLY);
  if (mem_fd == -1) die(path);
}

/* The read-only pages read: their addresses, and their bytes. */
static struct set page_set;
struct page {
  uint64_t a;
  unsigned char b[4096];
  struct page *next;
};
static struct page *pages[4096];

static const unsigned char *ro_page(uint64_t a) {
  uint64_t pa = a & ~4095ULL;
  struct page **slot = &pages[(pa >> 12) & 4095];
  if (set_has(&page_set, pa + 1))
    for (struct page *p = *slot; p; p = p->next)
      if (p->a == pa) return p->b;
  int ro = 0;
  for (size_t i = 0; i < nros && !ro; i++) ro = ros[i].lo <= pa && pa + 4096 <= ros[i].hi;
  if (!ro) return NULL;
  struct page *p = malloc(sizeof *p);
  if (!p) die("malloc");
  if (pread(mem_fd, p->b, 4096, (off_t)pa) != 4096) {
    free(p);
    return NULL;
  }
  p->a = pa, p->next = *slot, *slot = p;
  set_add(&page_set, pa + 1);
  return p->b;
}

static int access_mem(unw_addr_space_t a, unw_word_t addr, unw_word_t *val, int write, void *arg) {
  if (!write && (addr & 4095) <= 4096 - sizeof *val) {
    const unsigned char *b = ro_page(addr);
    if (b) {
      memcpy(val, b + (addr & 4095), sizeof *val);
      return 0;
    }
    if (pread(mem_fd, val, sizeof *val, (off_t)addr) == (ssize_t)sizeof *val) return 0;
  }
  return _UPT_access_mem(a, addr, val, write, arg);
}

static int access_reg(unw_addr_space_t a, unw_regnum_t reg, unw_word_t *val, int write,
                      void *arg) {
  struct user_regs_struct *r = cur_regs;
  if (!write && r && reg >= 0 && reg <= UNW_X86_64_RIP) {
    unsigned long long *by_number[] = {&r->rax, &r->rdx, &r->rcx, &r->rbx, &r->rsi, &r->rdi,
                                       &r->rbp, &r->rsp, &r->r8,  &r->r9,  &r->r10, &r->r11,
                                       &r->r12, &r->r13, &r->r14, &r->r15, &r->rip};
    *val = *by_number[reg];
    return 0;
  }
  return _UPT_access_reg(a, reg, val, write, arg);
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
      for (int i = skip_rbp; i < 6 && !e->f->internal; i++) {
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
      e->f->stops++;
      if (e->f->strict)
        fail(e, rip, "the unwind stopped in %s, %d frames up, though the rules of %s "
             "recover every callee-saved register", find(ip)->name, depth, e->f->name);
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

/* Runs the thread `tid` at full speed to the return address `ra` of the call
 * whose stack pointer at entry was `sp`, with a breakpoint there. */
static void run_to_return(pid_t tid, uint64_t ra, uint64_t sp, struct user_regs_struct *regs,
                          int *sig) {
  long orig = peek(tid, ra) & 0xff;
  poke(tid, ra, (peek(tid, ra) & ~0xffL) | 0xcc);
  for (;;) {
    if (ptrace(PTRACE_CONT, tid, NULL, (void *)(long)*sig) == -1) die("PTRACE_CONT");
    int st = wait_tid(tid);
    *sig = WIFSTOPPED(st) && WSTOPSIG(st) != SIGTRAP ? WSTOPSIG(st) : 0;
    if (*sig) continue;
    getregs(tid, regs);
    if (regs->rip - 1 != ra) continue;
    regs->rip = ra;
    setregs(tid, regs);
    if (regs->rsp == sp + 8) break;
    /* A deeper call returned there: step over the breakpoint. */
    poke(tid, ra, (peek(tid, ra) & ~0xffL) | orig);
    if (ptrace(PTRACE_SINGLESTEP, tid, NULL, NULL) == -1) die("PTRACE_SINGLESTEP");
    st = wait_tid(tid);
    *sig = WIFSTOPPED(st) && WSTOPSIG(st) != SIGTRAP ? WSTOPSIG(st) : 0;
    poke(tid, ra, (peek(tid, ra) & ~0xffL) | 0xcc);
  }
  poke(tid, ra, (peek(tid, ra) & ~0xffL) | orig);
  set_add(&stale, ra);
}

/* The calls of verified functions entered while one is stepped through. */
struct frame {
  struct fn *f;
  uint64_t sp, ra;
};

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
  static struct frame *stack;
  static size_t stack_cap;
  size_t depth = 0;
  int sig = 0;
  long last_new = 0;
  for (long steps = 0;; steps++) {
    while (depth && regs->rip == stack[depth - 1].ra && regs->rsp == stack[depth - 1].sp + 8)
      stack[--depth].f->done++;
    if (regs->rip == e.ra && regs->rsp == e.sp + 8) {
      f->done++;
      goto done;
    }
    struct fn *at = find(regs->rip);
    if (!at) {
      fail(&e, regs->rip, "left the verified functions at 0x%llx", regs->rip);
      goto done;
    }
    if (steps == max_steps || steps - last_new == max_stale) break;
    if (set_add(&seen, regs->rip)) {
      last_new = steps;
      if (mem_fd == -1) read_maps(tid);
      cur_regs = regs;
      check(ui, &e, regs->rip);
      cur_regs = NULL;
      at->points++;
    }
    if (steps > 0 && regs->rip == at->start) {
      /* A call, or a tail call, of a verified function. */
      if (depth == stack_cap) {
        stack_cap = stack_cap ? 2 * stack_cap : 64;
        stack = realloc(stack, stack_cap * sizeof *stack);
        if (!stack) die("realloc");
      }
      uint64_t ra = (uint64_t)peek(tid, regs->rsp);
      stack[depth++] = (struct frame){at, regs->rsp, ra};
      if (at->done >= max_calls) {
        run_to_return(tid, ra, regs->rsp, regs, &sig);
        continue;
      }
    }
    if (ptrace(PTRACE_SINGLESTEP, tid, NULL, (void *)(long)sig) == -1) die("PTRACE_SINGLESTEP");
    int st = wait_tid(tid);
    sig = WIFSTOPPED(st) && WSTOPSIG(st) != SIGTRAP ? WSTOPSIG(st) : 0;
    getregs(tid, regs);
  }
  /* Run the rest of the call unchecked. */
  run_to_return(tid, e.ra, e.sp, regs, &sig);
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
    int at = 0;
    int k = sscanf(line, "%" SCNx64 " %" SCNx64 " %3999s%n", &a, &n, name, &at);
    if (k < 3 || n == 0) continue;
    int strict = 0, internal = 0;
    for (char *w = strtok(line + at, " \t\n"); w; w = strtok(NULL, " \t\n")) {
      if (strcmp(w, "strict") == 0) strict = 1;
      else if (strcmp(w, "internal") == 0) internal = 1;
      else {
        fprintf(stderr, "vg_unwind_check: %s: unknown flag %s\n", path, w);
        exit(2);
      }
    }
    if (nfns == cap) {
      cap = cap ? 2 * cap : 256;
      fns = realloc(fns, cap * sizeof *fns);
      if (!fns) die("realloc");
    }
    fns[nfns++] = (struct fn){.start = a, .end = a + n, .name = strdup(name),
                              .strict = strict, .internal = internal};
  }
  fclose(f);
  qsort(fns, nfns, sizeof *fns, by_start);
  if (!nfns) {
    fprintf(stderr, "vg_unwind_check: no functions in %s\n", path);
    exit(2);
  }
}

int main(int argc, char **argv) {
  int opt;
  while ((opt = getopt(argc, argv, "+c:s:n:R")) != -1) {
    if (opt == 'R') skip_rbp = 1;
    else if (opt == 'c') max_calls = atol(optarg);
    else if (opt == 's') max_steps = atol(optarg);
    else if (opt == 'n') max_stale = atol(optarg);
    else return 2;
  }
  if (argc - optind < 3 || strcmp(argv[optind + 1], "--") != 0) {
    fprintf(stderr, "usage: %s [-R] [-c calls] [-s steps] [-n steps] SYMFILE -- PROGRAM [ARGS...]\n", argv[0]);
    return 2;
  }
  read_syms(argv[optind]);
  char **prog = &argv[optind + 2];

  unw_accessors_t acc = _UPT_accessors;
  acc.access_mem = access_mem;
  acc.access_reg = access_reg;
  as = unw_create_addr_space(&acc, 0);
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
      int known = set_has(&stale, regs.rip - 1);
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

  long hit = 0, strict = 0, whole = 0;
  for (size_t i = 0; i < nfns; i++) {
    hit += fns[i].points > 0;
    strict += fns[i].strict && fns[i].points > 0;
    whole += fns[i].points > 0 && fns[i].stops == 0;
  }
  printf("vg_unwind_check: %ld of the functions checked unwound whole from every point, "
         "%ld of them required to\n", whole, strict);
  printf("vg_unwind_check: %ld of %zu functions checked, %ld calls and %ld instructions "
         "checked (at %ld the walk stopped, rbp unknown), %ld failures; the program exited %d\n",
         hit, nfns, calls, points, truncated, failures, status);
  return status == 0 && failures == 0 && points > 0 ? 0 : 1;
}
