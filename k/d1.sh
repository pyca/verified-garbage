set -e
cc -O2 -o /tmp/t k/d1.c k/d1.S
taskset -c 2 /tmp/t
