set -e
gcc -O2 h.c main.S pr.S x.S y.S tramp.S tab.S -o h
python3 t.py
./h time; ./h time | grep base
