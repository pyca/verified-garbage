set -e
git clone -q --depth 1 https://github.com/anthropics/crypto-notes /tmp/cn
cd /tmp/cn/notes/000002-fast-p521-p384
(cd code/small && make -s build/bench_public 2>&1 | tail -3; for i in 1 2; do ./build/bench_public 28 284 2076 65948 329756; done)
cd bench/tuning/arm
for p in row scalar384 limbs48 neon384; do echo "== $p"; taskset -c 2 python3 $p.py | sort -t, -k3n | head -40; done
