# Shelved: Arm Camellia cipher S-box calls

`vg_camellia_crypt8` calling `vg_camellia_sbox` (stacked on #7574) saves 4,480 B
(11,008 → 6,528 B), but bench run 49102897678 (A32, Neoverse-N2,
`VG_CPU_FEATURES=none`, fresh copies, the reused ECB/CBC/CTR groups) measured it
slower on every row: +0.62% to +1.25%, worst `camellia-ecb-encrypt-reused-32/144`
(3,636.0 → 3,681.4 ns; copies 3,636.0–3,636.9 and 3,681.4–3,682.5). The Thumb
job did not run (its runner had no AArch32). Not opened.
