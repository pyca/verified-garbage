set -e
cd "$(dirname "$0")"
grep -m1 'CPU part' /proc/cpuinfo || true
if [ "$(uname)" = Darwin ]; then
python3 gen.py /tmp/dbl.s /tmp/dbl.h
cat ours.s hx.s /tmp/dbl.s callh.s | sed -E 's/(^|[^_a-zA-Z0-9])(vg_|hx_|hyb_|callh|spin)/\1_\2/g; s/^[[:space:]]*\.type.*//' | perl -pe 's/^(\s*b\S* )(\d+)(b|f)$/$1$2$3/' > /tmp/all.s
clang -O2 -o /tmp/h.bin h.c /tmp/all.s && for i in 1 2; do /tmp/h.bin; done
exit
fi
[ -d /tmp/cn ] || GIT_LFS_SKIP_SMUDGE=1 git clone -q --depth 1 --filter=blob:none --sparse https://github.com/anthropics/crypto-notes /tmp/cn
(cd /tmp/cn && git sparse-checkout set notes/000002-fast-p521-p384/code)
C=/tmp/cn/notes/000002-fast-p521-p384/code
sh $C/parts/join.sh
CC=${CC:-gcc}
S=$C/small/asm/machine_aarch64.S
python3 theirs.py $S $C/small/asm
for n in 5 10; do $CC -I$C/small/asm -c /tmp/theirs$n.S -o /tmp/theirs$n.o; done
python3 gen.py /tmp/dbl.s /tmp/dbl.h
$CC -O2 -static -o /tmp/h.bin h.c callh.s /tmp/dbl.s ours.s hx.s /tmp/theirs5.o /tmp/theirs10.o
$RUN /tmp/h.bin || { which gdb && gdb -batch -ex run -ex bt -ex "x/3i $pc" -ex "info registers" /tmp/h.bin | tail -50; exit 1; }
