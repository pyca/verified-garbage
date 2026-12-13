# Parked: x86-64 Camellia key schedule S-box call

Not opened. vg_camellia_expand_key 10,816 -> 8,576 B plus vg_camellia_sbox
1,152 B: -1,088 B in all (the loop held only two inline copies).

Bench run 49105714158 (EPYC 9V45, cpu_features=none, fresh copies, ECB 16/32
and CBC 128/256): rows the key schedule dominates (/16, /64) -6.80% to
+1.14%; 16 KiB rows up to +3.73% (ecb-encrypt-16/16384, base 62313
[62313-66183], head 64635 [64635-65944]). Several rows over 1%, so held, as
agreed: the saving is too small to chase.
