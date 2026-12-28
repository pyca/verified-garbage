set -e
cd "$(dirname "$0")"
grep -m1 'model name' /proc/cpuinfo
gcc -O2 h3.c a.S b.S c.S d.S e.S f.S tab.S -o h3 2>/dev/null
./h3; ./h3
