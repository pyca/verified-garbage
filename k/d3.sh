set -e
cc -O2 -o /tmp/t k/d3.c k/d3.S
taskset -c 2 /tmp/t
