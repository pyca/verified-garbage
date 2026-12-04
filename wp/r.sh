grep -m1 "model name" /proc/cpuinfo | sed 's/model name/Model name/'
grep -q Xeon /proc/cpuinfo -i && grep -q avx512ifma /proc/cpuinfo || { echo "no ifma"; exit 0; }
for i in 1 2 3 4 5 6 7 8; do for x in b c; do cp d_$x t_$x$i; for op in p384_pub p384_sign p384_ecdh; do echo "cycles $x $(./t_$x$i $op 0.4)"; done; rm t_$x$i; done; done | sort
