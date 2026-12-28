set -e
cc -O2 -o /tmp/t k/w1.c k/w1.S
taskset -c 2 /tmp/t
