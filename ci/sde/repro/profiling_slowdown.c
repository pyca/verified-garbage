// Bug 2 of ../README.md. Prints the round, the seconds that a million loop
// iterations took, and the SIGPROF and SIGURG handled so far, every 100 rounds
// and for each loop over 10 ms. Exits with 1 at a loop over 250 ms (one takes
// 0.5 ms), and with 0 after 60 seconds without one.
#define _GNU_SOURCE
#include <linux/futex.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

static atomic_int seen, urg;
static pthread_t t[5];
static int word;

static void check(int result) {
    if (result) {
        fprintf(stderr, "reproducer setup or signal failed (%d)\n", result);
        _exit(2);
    }
}

static void handler(int sig) { atomic_fetch_add(sig == SIGPROF ? &seen : &urg, 1); }

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void *worker(void *arg) {
    (void)arg;
    struct sigevent e = {
        .sigev_notify = SIGEV_THREAD_ID, .sigev_signo = SIGPROF, ._sigev_un._tid = gettid()};
    timer_t timer;
    check(timer_create(CLOCK_THREAD_CPUTIME_ID, &e, &timer));
    struct itimerspec it = {{0, 1000000}, {0, 1000000}};
    check(timer_settime(timer, 0, &it, 0));
    for (;;) {
        for (volatile int i = 0; i < 5000; i++)
            ;
        syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
    }
    return NULL;
}

static void *drive(void *ptr) {
    (void)ptr;
    struct itimerval tv = {{0, 1000}, {0, 1000}};
    check(setitimer(ITIMER_PROF, &tv, NULL));
    double start = now();
    for (int i = 0; now() - start < 60; i++) {
        for (int j = 0; j < 100; j++) {
            syscall(SYS_futex, &word, FUTEX_WAKE_PRIVATE, 5, NULL, NULL, 0);
            check(pthread_kill(t[j % 5], SIGURG));
        }
        double a = now();
        for (volatile int j = 0; j < 1000000; j++)
            ;
        double took = now() - a;
        if (i % 100 == 0 || took > .01)
            fprintf(stderr, "%d %.5f %d %d\n", i, took, seen, urg);
        if (took > .25)
            _exit(1);
    }
    _exit(seen && urg ? 0 : 2);
}

int main(void) {
    struct sigaction sa = {.sa_handler = handler, .sa_flags = SA_RESTART | SA_ONSTACK};
    sigfillset(&sa.sa_mask);
    check(sigaction(SIGPROF, &sa, NULL));
    check(sigaction(SIGURG, &sa, NULL));
    for (int i = 0; i < 5; i++)
        check(pthread_create(&t[i], NULL, worker, NULL));
    pthread_t x;
    check(pthread_create(&x, NULL, drive, NULL));
    int zero = 0;
    for (;;)
        syscall(SYS_futex, &zero, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
}
