set -e
cc -O2 -o /tmp/t k/d4.c k/d4.S
taskset -c 2 /tmp/t
