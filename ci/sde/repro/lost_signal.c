// Bug 1 of ../README.md. One thread only sleeps in a futex. The other sends it
// two signals up to 0.4 ms apart, and waits for both handlers to run, for a
// second. Nothing else wakes the sleeper. Exits with 1 if a handler did not run
// until a futex wake, and with 0 after 20 seconds without that.
#define _GNU_SOURCE
#include <linux/futex.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static atomic_int hits;
static int word;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void handler(int sig) {
    (void)sig;
    hits++;
}

static void *sleeper(void *arg) {
    (void)arg;
    for (;;)
        syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
    return NULL;
}

static int handled(int want) {
    for (double end = now() + 1; now() < end;)
        if (hits >= want)
            return 1;
    return 0;
}

int main(void) {
    struct sigaction sa = {.sa_handler = handler, .sa_flags = SA_RESTART | SA_ONSTACK};
    sigfillset(&sa.sa_mask);
    pthread_t t;
    if (sigaction(SIGURG, &sa, NULL) || sigaction(SIGPROF, &sa, NULL) ||
        pthread_create(&t, NULL, sleeper, NULL))
        return 2;
    usleep(200000);
    int pairs = 0;
    unsigned random = 1;
    for (double end = now() + 20; now() < end; pairs++) {
        int want = hits + 2;
        random = random * 1103515245 + 12345;
        pthread_kill(t, SIGURG);
        for (double next = now() + (random >> 16) % 400 * 1e-6; now() < next;)
            ;
        pthread_kill(t, SIGPROF);
        if (!handled(want)) {
            syscall(SYS_futex, &word, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
            printf("pair %d: not handled in a second, %s after a futex wake\n", pairs,
                   handled(want) ? "handled" : "nor");
            return 1;
        }
    }
    printf("%d pairs of signals handled\n", pairs);
    return 0;
}
