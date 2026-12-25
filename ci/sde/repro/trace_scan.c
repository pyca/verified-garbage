// Bug 3 of ../README.md. Runs 20,000 separate blocks of code once, so that Pin
// has a trace for each, and then a loop of AVX-512 instructions, which SDE
// emulates (with -force_emulate, on any host), while the other thread sends a
// signal every 5 ms. Exits with 1 if each signal costs the loop over 0.5 ms.
#define _GNU_SOURCE
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <time.h>
#include <unistd.h>

static atomic_int hits;
static atomic_long loops;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void handler(int sig) {
    (void)sig;
    hits++;
}

static void *work(void *arg) {
    (void)arg;
    __asm__ volatile(".rept 20000\n jmp 1f\n .byte 0xcc\n 1:\n .endr" ::: "cc");
    for (;; loops++)
        __asm__ volatile("mov $200, %%ecx\n"
                         "1: vpaddd %%zmm0, %%zmm1, %%zmm0\n"
                         "vpxord %%zmm0, %%zmm1, %%zmm1\n"
                         "vprold $7, %%zmm0, %%zmm0\n"
                         "dec %%ecx\n jnz 1b" ::: "ecx", "cc", "xmm0", "xmm1");
    return NULL;
}

// Loops a second over `seconds`, sending a signal every 5 ms or none.
static double rate(pthread_t t, int send, double seconds) {
    long before = loops;
    double start = now();
    while (now() - start < seconds) {
        if (send)
            pthread_kill(t, SIGURG);
        usleep(5000);
    }
    return (loops - before) / (now() - start);
}

int main(void) {
    struct sigaction sa = {.sa_handler = handler, .sa_flags = SA_RESTART | SA_ONSTACK};
    pthread_t t;
    if (sigaction(SIGURG, &sa, NULL) || pthread_create(&t, NULL, work, NULL))
        return 2;
    while (loops < 1000)
        usleep(1000);
    double quiet = rate(t, 0, 5), signals = rate(t, 1, 10);
    quiet = (quiet + rate(t, 0, 5)) / 2;
    double cost = 10 * (1 - signals / quiet) / hits;
    printf("%d signals, %.2f ms each\n", hits, cost * 1e3);
    return cost > 0.5e-3;
}
