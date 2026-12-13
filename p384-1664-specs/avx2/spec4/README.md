# spec4: v6-sqr-t-noTCB (AVX2 (16,6,4) comb reading the transposed table)

Branch: bench/p384-avx2-1664-v6-sqr-t-notcb (on top of bench/p384-avx2-1664-v6-sqr-notcb).

Only `vg_p384_hcomb_point_avx2.s` differs from spec3 (all other functions are spec3's, byte-identical code):
the point now reads `VG_P384_HCOMB4T`, the transposed table shared with IFMA's kfrt
(`vg_p384_hcomb4t.rs`: plain-form HCOMB4, per comb 12 qword columns x 32 entries, column c = qword c of all 32
entries; 49,152 B; byte-for-byte the plain HCOMB4 transposed).

Selection (after the scalar digit/sign code, unchanged; `r8` = magnitude + 1 in 1..32, `rdx` = comb base, `r9` = sign mask):
1. ymm13 = r8 in every dword; ymm14 = dwords [1,1,2,2,3,3,4,4]; ymm12 = 4 in every dword.
2. Group masks: ymm_g (g = 0..7) = vpcmpeqd(ymm14 + 4g, ymm13): lane k all ones iff entry 4g+k is selected.
3. ymm13 = vpermd index broadcasting lane L = (r8-1) mod 4 (dwords 2L, 2L+1 everywhere), built in rax.
4. For each column c = 0..11: acc = OR_g (ymm_g AND [rdx + 256c + 32g]); acc = vpermd(idx, acc) (the selected qword
   in every lane); blend it into lane c mod 4 of ymm10/ymm11/ymm15 (qwords 0-3, 4-7, 8-11 of the entry).
5. ymm0..2 = the 96-byte entry; the limb conversion (vperm2i128 / vpalignr / vpshufb with the masks at rdi+5120, sign
   by r9) and the stores to slot SE are unchanged from spec3.
Selection ALU ops per point: 222 (spec3's shufconv selection: 247).

Checks: Python reference (8 random keys x 2 seeds), cargo test p384 under avx,avx2 / avx,avx2,bmi1,bmi2 /
avx,avx2,bmi1,bmi2,adx (19/19 each). forms.py: the same 2 forms outside main's generated code as spec3
(`lea r64, m` for the rip-relative table address, `vpshufb ymm, ymm, m256`), nothing new. sites.json/sites.md:
identical to spec3 (the interval model treats the point as producing limbs in (-2^48, 2^48), which is unchanged).

## spec4/t4: the same selection with 4 columns interleaved (recommended for Zen3)
Branch bench/p384-avx2-1664-v6-sqr-t4-notcb. Same instructions and count (222 ALU ops), reordered: for each group of
4 columns, the 4 accumulators (ymm8-11) take g = 0..7 in turn (temp ymm12), then 4 vpermd broadcasts, 3 vpblendd into
ymm14, stored to rdi+3648+32j (j = 0..2, the old EN area); ymm0..2 are reloaded from there before the limb conversion.
Measured vs main in one job: EPYC 7763 (Zen3) pk -0.81%, Xeon 6975P-C (GNR) -3.93% (run 49065762962). The
non-interleaved transposed selection was +0.77% vs main on Zen3 (run 49063991128). forms.py: the same 2 forms as spec3.
