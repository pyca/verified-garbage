python3 gen.py /tmp/dbl.s /tmp/dbl.h && aarch64-linux-gnu-gcc -static -O2 -o /tmp/t.bin t.c callh.s /tmp/dbl.s && for n in 1 2 7; do python3 test.py $n; done
