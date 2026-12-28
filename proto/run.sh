set -e
cd "$(dirname "$0")"
grep -h "^\.globl .*_" main.S x*.S | sed "s,.globl \(.*\),X(\1)," > fns.h
gcc -O2 h.c main.S x*.S tramp.S tab.S -o h
python3 t.py
