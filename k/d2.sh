set -e
cc -O2 -o /tmp/t k/d2.c k/d2.S
taskset -c 2 /tmp/t
