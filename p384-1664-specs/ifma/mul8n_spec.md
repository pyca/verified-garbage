# mul8n: the IFMA P-384 field product without input normalisation (for the Lean proof)

Prototype in every round-2/3 branch (bench/p384-ifma-kb-mul8n onward) as `crates/verified-garbage-asm-x86_64/src/internal/vg_p384_mul8_ifma.rs`.

## Calling convention
- Inputs: A in zmm0-7, B in zmm8-15 (limb i in zmm i / zmm 8+i, 8 lanes, radix 2^48). r10 = scratch + 3296 (KC).
- Output: A*B mod p (congruence; limbs below) in zmm0-7. Clobbers zmm8-31 (zmm8-15 are left as B+K, not normalised B).
- Constants read: [r10+96] = 2^48-1 (existing), [r10+208..239] = vpshufb mask (existing, lane-wise x -> (x & 0xffff) << 32),
  and the new bias qwords [r10+304] = K0 = 2251834173423608 = 0x80007fffffff8, [r10+312] = K1 = 2251799813685240 = 0x7fffffffffff8,
  [r10+320] = K2 = 2251765453946864 = 0x7fff7fffffff0, written by mul_base's init. Limb i gets K_i with K_3..K_7 = K1.
- K = sum K_i 2^(48 i) = C / 2^11 where C is the old bias (limbs [r10], [r10+32], [r10+64]: 0x40003fffffffc000, 0x3fffffffffffc000,
  0x3fffbfffffff8000), every limb of C divisible by 2^14, so K is an exact integer multiple of p (checked: sum % p == 0).

## Contract checked by the models
- Interval model (model/iv.py, worst case, sound for 64-bit wrap, madd operand range and logical shifts): for every input limb in
  [-2^50.9, 2^50.9] (both operands, all lanes): every vpmadd52 operand in [0, 2^52), no intermediate outside [-2^63, 2^64),
  every vpsrlq on a non-negative value. Output limbs: limb 0 in [-2^42.77, 2^47.99], limb 1 and 3..7 in [0, 2^48.000],
  limb 2 in [0, 2^48.04] (exact per-site bounds below).
- Exact model (model/sim.py, lane arithmetic mod 2^64): value(out) == value(A) value(B) mod p for 3,000 random and extreme pairs
  with |limbs| <= 2^50.5; fails (as expected) at |limbs| = 2^51.
- The same interval model run on the old mul8 and the old mul_base (4qp) reports 0 violations, as a check of the model.

## Instruction text (Intel syntax; `{{1to8}}` is naked_asm's escape of `{1to8}`, an embedded broadcast)
```
vg_p384_mul8_ifma:
vpaddq zmm0, zmm0, QWORD PTR [r10+304]{{1to8}}
vpaddq zmm1, zmm1, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm2, zmm2, QWORD PTR [r10+320]{{1to8}}
vpaddq zmm3, zmm3, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm4, zmm4, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm5, zmm5, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm6, zmm6, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm7, zmm7, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm8, zmm8, QWORD PTR [r10+304]{{1to8}}
vpaddq zmm9, zmm9, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm10, zmm10, QWORD PTR [r10+320]{{1to8}}
vpaddq zmm11, zmm11, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm12, zmm12, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm13, zmm13, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm14, zmm14, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm15, zmm15, QWORD PTR [r10+312]{{1to8}}
vpxorq zmm31, zmm31, zmm31
vpmadd52luq zmm31, zmm7, zmm9
vpxorq zmm30, zmm30, zmm30
vpmadd52huq zmm30, zmm7, zmm9
vpxorq zmm29, zmm29, zmm29
vpmadd52luq zmm29, zmm7, zmm10
vpxorq zmm28, zmm28, zmm28
vpmadd52huq zmm28, zmm7, zmm10
vpxorq zmm27, zmm27, zmm27
vpmadd52luq zmm27, zmm7, zmm11
vpxorq zmm26, zmm26, zmm26
vpmadd52huq zmm26, zmm7, zmm11
vpxorq zmm25, zmm25, zmm25
vpmadd52luq zmm25, zmm7, zmm12
vpxorq zmm24, zmm24, zmm24
vpmadd52huq zmm24, zmm7, zmm12
vpxorq zmm23, zmm23, zmm23
vpmadd52luq zmm23, zmm7, zmm13
vpxorq zmm22, zmm22, zmm22
vpmadd52huq zmm22, zmm7, zmm13
vpxorq zmm21, zmm21, zmm21
vpmadd52luq zmm21, zmm7, zmm14
vpxorq zmm20, zmm20, zmm20
vpmadd52huq zmm20, zmm7, zmm14
vpxorq zmm19, zmm19, zmm19
vpmadd52luq zmm19, zmm7, zmm15
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm7, zmm15
vpxorq zmm17, zmm17, zmm17
vpmadd52huq zmm17, zmm7, zmm8
vpmadd52luq zmm31, zmm6, zmm10
vpmadd52huq zmm30, zmm6, zmm10
vpmadd52luq zmm29, zmm6, zmm11
vpmadd52huq zmm28, zmm6, zmm11
vpmadd52luq zmm27, zmm6, zmm12
vpmadd52huq zmm26, zmm6, zmm12
vpmadd52luq zmm25, zmm6, zmm13
vpmadd52huq zmm24, zmm6, zmm13
vpmadd52luq zmm23, zmm6, zmm14
vpmadd52huq zmm22, zmm6, zmm14
vpmadd52luq zmm21, zmm6, zmm15
vpmadd52huq zmm20, zmm6, zmm15
vpmadd52huq zmm17, zmm6, zmm9
vpmadd52luq zmm31, zmm5, zmm11
vpmadd52huq zmm30, zmm5, zmm11
vpmadd52luq zmm29, zmm5, zmm12
vpmadd52huq zmm28, zmm5, zmm12
vpmadd52luq zmm27, zmm5, zmm13
vpmadd52huq zmm26, zmm5, zmm13
vpmadd52luq zmm25, zmm5, zmm14
vpmadd52huq zmm24, zmm5, zmm14
vpmadd52luq zmm23, zmm5, zmm15
vpmadd52huq zmm22, zmm5, zmm15
vpmadd52huq zmm17, zmm5, zmm10
vpmadd52luq zmm31, zmm4, zmm12
vpmadd52huq zmm30, zmm4, zmm12
vpmadd52luq zmm29, zmm4, zmm13
vpmadd52huq zmm28, zmm4, zmm13
vpmadd52luq zmm27, zmm4, zmm14
vpmadd52huq zmm26, zmm4, zmm14
vpmadd52luq zmm25, zmm4, zmm15
vpmadd52huq zmm24, zmm4, zmm15
vpmadd52huq zmm17, zmm4, zmm11
vpmadd52luq zmm31, zmm3, zmm13
vpmadd52huq zmm30, zmm3, zmm13
vpmadd52luq zmm29, zmm3, zmm14
vpmadd52huq zmm28, zmm3, zmm14
vpmadd52luq zmm27, zmm3, zmm15
vpmadd52huq zmm26, zmm3, zmm15
vpmadd52huq zmm17, zmm3, zmm12
vpmadd52luq zmm31, zmm2, zmm14
vpmadd52huq zmm30, zmm2, zmm14
vpmadd52luq zmm29, zmm2, zmm15
vpmadd52huq zmm28, zmm2, zmm15
vpmadd52huq zmm17, zmm2, zmm13
vpmadd52luq zmm31, zmm1, zmm15
vpmadd52huq zmm30, zmm1, zmm15
vpmadd52huq zmm17, zmm1, zmm14
vpmadd52huq zmm17, zmm0, zmm15
vpsllq zmm17, zmm17, 4
vpaddq zmm31, zmm31, zmm17
vpsllq zmm30, zmm30, 4
vpaddq zmm30, zmm29, zmm30
vpsllq zmm29, zmm28, 4
vpaddq zmm29, zmm27, zmm29
vpsllq zmm28, zmm26, 4
vpaddq zmm28, zmm25, zmm28
vpsllq zmm27, zmm24, 4
vpaddq zmm27, zmm23, zmm27
vpsllq zmm26, zmm22, 4
vpaddq zmm26, zmm21, zmm26
vpsllq zmm25, zmm20, 4
vpaddq zmm25, zmm19, zmm25
vpsllq zmm24, zmm18, 4
vbroadcasti64x4 zmm23, YMMWORD PTR [r10+208]
vpshufb zmm23, zmm25, zmm23
vpsrlq zmm22, zmm26, 16
vpaddq zmm23, zmm23, zmm22
vbroadcasti64x4 zmm22, YMMWORD PTR [r10+208]
vpshufb zmm22, zmm24, zmm22
vpsrlq zmm21, zmm25, 16
vpaddq zmm22, zmm22, zmm21
vpsrlq zmm21, zmm24, 16
vpaddq zmm20, zmm25, zmm23
vpsubq zmm20, zmm20, zmm21
vpaddq zmm31, zmm31, zmm20
vpaddq zmm20, zmm24, zmm22
vpaddq zmm30, zmm30, zmm20
vpaddq zmm29, zmm29, zmm21
vbroadcasti64x4 zmm21, YMMWORD PTR [r10+208]
vpshufb zmm21, zmm31, zmm21
vpsubq zmm20, zmm31, zmm21
vpaddq zmm21, zmm31, zmm21
vbroadcasti64x4 zmm19, YMMWORD PTR [r10+208]
vpshufb zmm19, zmm30, zmm19
vpsraq zmm31, zmm31, 16
vpaddq zmm31, zmm19, zmm31
vpsubq zmm19, zmm30, zmm31
vpaddq zmm31, zmm30, zmm31
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm29, zmm18
vpsrlq zmm30, zmm30, 16
vpaddq zmm30, zmm18, zmm30
vpsubq zmm18, zmm29, zmm30
vpaddq zmm30, zmm29, zmm30
vpaddq zmm21, zmm18, zmm21
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm28, zmm18
vpsrlq zmm29, zmm29, 16
vpaddq zmm29, zmm18, zmm29
vpsubq zmm18, zmm28, zmm29
vpaddq zmm29, zmm28, zmm29
vpaddq zmm31, zmm18, zmm31
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm27, zmm18
vpsrlq zmm28, zmm28, 16
vpaddq zmm28, zmm18, zmm28
vpsubq zmm18, zmm27, zmm28
vpaddq zmm28, zmm27, zmm28
vpaddq zmm30, zmm18, zmm30
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm26, zmm18
vpsrlq zmm27, zmm27, 16
vpaddq zmm27, zmm18, zmm27
vpsubq zmm18, zmm26, zmm27
vpaddq zmm27, zmm26, zmm27
vpaddq zmm29, zmm18, zmm29
vpsubq zmm26, zmm25, zmm23
vpaddq zmm28, zmm26, zmm28
vpsubq zmm26, zmm24, zmm22
vpaddq zmm27, zmm26, zmm27
vpxorq zmm26, zmm26, zmm26
vpmadd52luq zmm26, zmm4, zmm8
vpxorq zmm25, zmm25, zmm25
vpmadd52huq zmm25, zmm4, zmm8
vpxorq zmm24, zmm24, zmm24
vpmadd52luq zmm24, zmm5, zmm8
vpxorq zmm23, zmm23, zmm23
vpmadd52huq zmm23, zmm5, zmm8
vpxorq zmm22, zmm22, zmm22
vpmadd52luq zmm22, zmm6, zmm8
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm6, zmm8
vpxorq zmm17, zmm17, zmm17
vpmadd52luq zmm17, zmm7, zmm8
vpmadd52luq zmm26, zmm3, zmm9
vpmadd52huq zmm25, zmm3, zmm9
vpmadd52luq zmm24, zmm4, zmm9
vpmadd52huq zmm23, zmm4, zmm9
vpmadd52luq zmm22, zmm5, zmm9
vpmadd52huq zmm18, zmm5, zmm9
vpmadd52luq zmm17, zmm6, zmm9
vpmadd52luq zmm26, zmm2, zmm10
vpmadd52huq zmm25, zmm2, zmm10
vpmadd52luq zmm24, zmm3, zmm10
vpmadd52huq zmm23, zmm3, zmm10
vpmadd52luq zmm22, zmm4, zmm10
vpmadd52huq zmm18, zmm4, zmm10
vpmadd52luq zmm17, zmm5, zmm10
vpmadd52luq zmm26, zmm1, zmm11
vpmadd52huq zmm25, zmm1, zmm11
vpmadd52luq zmm24, zmm2, zmm11
vpmadd52huq zmm23, zmm2, zmm11
vpmadd52luq zmm22, zmm3, zmm11
vpmadd52huq zmm18, zmm3, zmm11
vpmadd52luq zmm17, zmm4, zmm11
vpmadd52luq zmm26, zmm0, zmm12
vpmadd52huq zmm25, zmm0, zmm12
vpmadd52luq zmm24, zmm1, zmm12
vpmadd52huq zmm23, zmm1, zmm12
vpmadd52luq zmm22, zmm2, zmm12
vpmadd52huq zmm18, zmm2, zmm12
vpmadd52luq zmm17, zmm3, zmm12
vpmadd52luq zmm24, zmm0, zmm13
vpmadd52huq zmm23, zmm0, zmm13
vpmadd52luq zmm22, zmm1, zmm13
vpmadd52huq zmm18, zmm1, zmm13
vpmadd52luq zmm17, zmm2, zmm13
vpmadd52luq zmm22, zmm0, zmm14
vpmadd52huq zmm18, zmm0, zmm14
vpmadd52luq zmm17, zmm1, zmm14
vpmadd52luq zmm17, zmm0, zmm15
vpsllq zmm25, zmm25, 4
vpaddq zmm25, zmm24, zmm25
vpaddq zmm5, zmm25, zmm29
vpsllq zmm29, zmm23, 4
vpaddq zmm29, zmm22, zmm29
vpaddq zmm6, zmm29, zmm28
vpsllq zmm29, zmm18, 4
vpaddq zmm29, zmm17, zmm29
vpaddq zmm7, zmm29, zmm27
vpxorq zmm29, zmm29, zmm29
vpmadd52luq zmm29, zmm0, zmm8
vpxorq zmm28, zmm28, zmm28
vpmadd52huq zmm28, zmm0, zmm8
vpxorq zmm27, zmm27, zmm27
vpmadd52luq zmm27, zmm1, zmm8
vpxorq zmm25, zmm25, zmm25
vpmadd52huq zmm25, zmm1, zmm8
vpxorq zmm24, zmm24, zmm24
vpmadd52luq zmm24, zmm2, zmm8
vpxorq zmm23, zmm23, zmm23
vpmadd52huq zmm23, zmm2, zmm8
vpxorq zmm22, zmm22, zmm22
vpmadd52luq zmm22, zmm3, zmm8
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm3, zmm8
vpmadd52luq zmm27, zmm0, zmm9
vpmadd52huq zmm25, zmm0, zmm9
vpmadd52luq zmm24, zmm1, zmm9
vpmadd52huq zmm23, zmm1, zmm9
vpmadd52luq zmm22, zmm2, zmm9
vpmadd52huq zmm18, zmm2, zmm9
vpmadd52luq zmm24, zmm0, zmm10
vpmadd52huq zmm23, zmm0, zmm10
vpmadd52luq zmm22, zmm1, zmm10
vpmadd52huq zmm18, zmm1, zmm10
vpmadd52luq zmm22, zmm0, zmm11
vpmadd52huq zmm18, zmm0, zmm11
vpaddq zmm0, zmm29, zmm20
vpsllq zmm29, zmm28, 4
vpaddq zmm29, zmm27, zmm29
vpaddq zmm1, zmm29, zmm19
vpsllq zmm29, zmm25, 4
vpaddq zmm29, zmm24, zmm29
vpaddq zmm2, zmm29, zmm21
vpsllq zmm29, zmm23, 4
vpaddq zmm29, zmm22, zmm29
vpaddq zmm3, zmm29, zmm31
vpsllq zmm31, zmm18, 4
vpaddq zmm31, zmm26, zmm31
vpaddq zmm4, zmm31, zmm30
vpsrlq zmm16, zmm7, 48
vpsrlq zmm17, zmm0, 48
vpsrlq zmm18, zmm1, 48
vpsrlq zmm19, zmm2, 48
vpsrlq zmm20, zmm3, 48
vpsrlq zmm21, zmm4, 48
vpsrlq zmm22, zmm5, 48
vpsrlq zmm23, zmm6, 48
vpandq zmm0, zmm0, QWORD PTR [r10+96]{{1to8}}
vpandq zmm1, zmm1, QWORD PTR [r10+96]{{1to8}}
vpandq zmm2, zmm2, QWORD PTR [r10+96]{{1to8}}
vpandq zmm3, zmm3, QWORD PTR [r10+96]{{1to8}}
vpandq zmm4, zmm4, QWORD PTR [r10+96]{{1to8}}
vpandq zmm5, zmm5, QWORD PTR [r10+96]{{1to8}}
vpandq zmm6, zmm6, QWORD PTR [r10+96]{{1to8}}
vpandq zmm7, zmm7, QWORD PTR [r10+96]{{1to8}}
vpaddq zmm1, zmm1, zmm17
vpaddq zmm2, zmm2, zmm18
vpaddq zmm3, zmm3, zmm19
vpaddq zmm4, zmm4, zmm20
vpaddq zmm5, zmm5, zmm21
vpaddq zmm6, zmm6, zmm22
vpaddq zmm7, zmm7, zmm23
vpsllq zmm24, zmm16, 32
vpaddq zmm0, zmm0, zmm16
vpsubq zmm0, zmm0, zmm24
vpaddq zmm2, zmm2, zmm16
vpaddq zmm2, zmm2, zmm24
ret
```

Structure: 16 bias adds (one per limb of A and B), then the unchanged body of the old mul8 from its first `vpxorq zmm31, zmm31, zmm31`
(the 128 vpmadd52 and the Solinas reduction), then the output carry: c7 = o7 >> 48; o_i' = (o_i & M48) + (o_{i-1} >> 48) for i = 1..7;
o_0' = (o_0 & M48) + c7 - (c7 << 32); o_2' += c7 + (c7 << 32) (2^384 = 2^128 + 2^96 - 2^32 + 1 mod p).
The body's pre-carry outputs o_i are in [0, 2^55.6] for these inputs (interval model), so the logical shifts are sound.

## Worst-case bounds at each call site: kbnpl (bench/p384-ifma-kbnp-plain; glue as printed before the pair-conversion text edit)
Over all iterations of both passes (loops run to a fixpoint; secret keep-mask blends joined). Line numbers index the comment-free
lines of the model's input file (outplfix/ resp. outprfix/vg_p384_mul_base_ifma.s in the scratch dir; the shipped text differs only
by the pair-conversion and shared-loop edits, which change where SN's limbs come from but not their values in lanes 0,1; lanes 2,3
of SN then hold x limbs in [0, 2^48) instead of 0, and madd1 replaces those lanes before any product).

violations: 0

### mul8 call at line 559 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.000, 2^49.995] | [-2^49.000, 2^49.995] | [-2^42.770, 2^47.991] |
| 1 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.488, 2^48.000] |
| 2 | [-2^49.000, 2^50.022] | [-2^49.000, 2^50.022] | [2^40.622, 2^48.038] |
| 3 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^9.335, 2^48.000] |
| 4 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^9.165, 2^48.000] |
| 5 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.972, 2^48.000] |
| 6 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.864, 2^48.000] |
| 7 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.748, 2^48.000] |

### mul8 call at line 661 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.995] | [-2^42.770, 2^47.988] | [-2^42.398, 2^47.990] |
| 1 | [-2^49.585, 2^50.000] | [2^8.931, 2^48.000] | [2^8.637, 2^48.000] |
| 2 | [-2^49.607, 2^50.022] | [2^41.069, 2^48.038] | [2^40.775, 2^48.029] |
| 3 | [-2^49.585, 2^50.000] | [2^9.780, 2^48.000] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^50.000] | [2^9.611, 2^48.000] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^50.000] | [2^9.418, 2^48.000] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^50.000] | [2^9.311, 2^48.000] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^50.000] | [2^9.195, 2^48.000] | [2^8.901, 2^48.000] |

### mul8 call at line 784 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.000, 2^49.003] | [-2^48.088, 2^49.996] | [-2^42.532, 2^47.990] |
| 1 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.707, 2^48.000] |
| 2 | [-2^49.000, 2^49.018] | [-2^47.985, 2^50.022] | [2^40.845, 2^48.032] |
| 3 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.558, 2^48.000] |
| 4 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.388, 2^48.000] |
| 5 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |
| 6 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.087, 2^48.000] |
| 7 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.972, 2^48.000] |

### mul8 call at line 1252 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.995, 2^49.013] | [-2^49.591, 2^49.026] | [-2^42.300, 2^47.995] |
| 1 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^7.629, 2^48.000] |
| 2 | [-2^50.022, 2^49.019] | [-2^49.607, 2^49.019] | [2^39.768, 2^48.027] |
| 3 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.484, 2^48.000] |
| 4 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.313, 2^48.000] |
| 5 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.119, 2^48.000] |
| 6 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.011, 2^48.000] |
| 7 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^7.895, 2^48.000] |

### mul8 call at line 1384 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.580] | [-2^43.755, 2^49.580] | [-2^42.543, 2^47.990] |
| 1 | [-2^49.585, 2^49.585] | [2^8.484, 2^49.585] | [2^8.637, 2^48.000] |
| 2 | [-2^49.607, 2^49.610] | [2^40.622, 2^49.610] | [2^40.775, 2^48.032] |
| 3 | [-2^49.585, 2^49.585] | [2^9.333, 2^49.585] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^49.585] | [2^9.165, 2^49.585] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^49.585] | [2^8.972, 2^49.585] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^49.585] | [2^8.864, 2^49.585] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^49.585] | [2^8.748, 2^49.585] | [2^8.901, 2^48.000] |

### mul8 call at line 1558 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.584, 2^49.580] | [-2^49.018, 2^49.586] | [-2^42.543, 2^47.993] |
| 1 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.219, 2^48.000] |
| 2 | [-2^49.603, 2^49.610] | [-2^49.008, 2^49.603] | [2^40.358, 2^48.032] |
| 3 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.071, 2^48.000] |
| 4 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.901, 2^48.000] |
| 5 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.707, 2^48.000] |
| 6 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.600, 2^48.000] |
| 7 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.484, 2^48.000] |

### mul8 call at line 1748 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.019, 2^49.578] | [-2^49.019, 2^49.578] | [-2^42.543, 2^47.991] |
| 1 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.484, 2^48.000] |
| 2 | [-2^49.010, 2^49.610] | [-2^49.010, 2^49.610] | [2^40.622, 2^48.032] |
| 3 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.335, 2^48.000] |
| 4 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.165, 2^48.000] |
| 5 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.972, 2^48.000] |
| 6 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.864, 2^48.000] |
| 7 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.748, 2^48.000] |

### mul8 call at line 1850 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.019, 2^49.010] | [-2^42.300, 2^47.991] | [-2^42.169, 2^47.988] |
| 1 | [-2^49.000, 2^49.000] | [2^8.484, 2^48.000] | [2^8.901, 2^48.000] |
| 2 | [-2^49.015, 2^49.019] | [2^40.622, 2^48.027] | [2^41.039, 2^48.025] |
| 3 | [-2^49.000, 2^49.000] | [2^9.335, 2^48.000] | [2^9.752, 2^48.000] |
| 4 | [-2^49.000, 2^49.000] | [2^9.165, 2^48.000] | [2^9.581, 2^48.000] |
| 5 | [-2^49.000, 2^49.000] | [2^8.972, 2^48.000] | [2^9.388, 2^48.000] |
| 6 | [-2^49.000, 2^49.000] | [2^8.864, 2^48.000] | [2^9.281, 2^48.000] |
| 7 | [-2^49.000, 2^49.000] | [2^8.748, 2^48.000] | [2^9.165, 2^48.000] |

### mul8 call at line 2016 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^43.754, 2^49.578] | [-2^48.053, 2^49.584] | [-2^42.543, 2^47.986] |
| 1 | [2^8.901, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.124, 2^48.000] |
| 2 | [2^41.039, 2^49.610] | [-2^48.010, 2^49.603] | [2^41.262, 2^48.032] |
| 3 | [2^9.752, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.973, 2^48.000] |
| 4 | [2^9.581, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.804, 2^48.000] |
| 5 | [2^9.388, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.611, 2^48.000] |
| 6 | [2^9.281, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.504, 2^48.000] |
| 7 | [2^9.165, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.388, 2^48.000] |

### mul8 call at line 2209 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^48.085, 2^49.995] | [-2^48.085, 2^49.995] | [-2^42.770, 2^47.988] |
| 1 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^8.931, 2^48.000] |
| 2 | [-2^48.006, 2^50.022] | [-2^48.006, 2^50.022] | [2^41.069, 2^48.038] |
| 3 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.780, 2^48.000] |
| 4 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.611, 2^48.000] |
| 5 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.418, 2^48.000] |
| 6 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.311, 2^48.000] |
| 7 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |

### mul8 call at line 2311 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.995] | [-2^42.770, 2^47.988] | [-2^42.398, 2^47.990] |
| 1 | [-2^49.585, 2^50.000] | [2^8.931, 2^48.000] | [2^8.637, 2^48.000] |
| 2 | [-2^49.606, 2^50.022] | [2^41.069, 2^48.038] | [2^40.775, 2^48.029] |
| 3 | [-2^49.585, 2^50.000] | [2^9.780, 2^48.000] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^50.000] | [2^9.611, 2^48.000] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^50.000] | [2^9.418, 2^48.000] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^50.000] | [2^9.311, 2^48.000] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^50.000] | [2^9.195, 2^48.000] | [2^8.901, 2^48.000] |

### mul8 call at line 2434 of outplfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^48.034, 2^49.003] | [-2^48.085, 2^49.996] | [-2^42.532, 2^47.988] |
| 1 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.931, 2^48.000] |
| 2 | [-2^48.011, 2^49.017] | [-2^47.985, 2^50.022] | [2^41.069, 2^48.032] |
| 3 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.780, 2^48.000] |
| 4 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.611, 2^48.000] |
| 5 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.418, 2^48.000] |
| 6 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.311, 2^48.000] |
| 7 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |


## Worst-case bounds at each call site: rho fold (bench/p384-ifma-kbnpl-rhofold / -kbnps-rhofold)
Over all iterations of both passes (loops run to a fixpoint; secret keep-mask blends joined). Line numbers index the comment-free
lines of the model's input file (outplfix/ resp. outprfix/vg_p384_mul_base_ifma.s in the scratch dir; the shipped text differs only
by the pair-conversion and shared-loop edits, which change where SN's limbs come from but not their values in lanes 0,1; lanes 2,3
of SN then hold x limbs in [0, 2^48) instead of 0, and madd1 replaces those lanes before any product).

violations: 0

### mul8 call at line 559 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.000, 2^49.995] | [-2^49.000, 2^49.995] | [-2^42.770, 2^47.991] |
| 1 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.488, 2^48.000] |
| 2 | [-2^49.000, 2^50.022] | [-2^49.000, 2^50.022] | [2^40.622, 2^48.038] |
| 3 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^9.335, 2^48.000] |
| 4 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^9.165, 2^48.000] |
| 5 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.972, 2^48.000] |
| 6 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.864, 2^48.000] |
| 7 | [-2^49.000, 2^50.000] | [-2^49.000, 2^50.000] | [2^8.748, 2^48.000] |

### mul8 call at line 661 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.995] | [-2^42.770, 2^47.988] | [-2^42.398, 2^47.990] |
| 1 | [-2^49.585, 2^50.000] | [2^8.931, 2^48.000] | [2^8.637, 2^48.000] |
| 2 | [-2^49.607, 2^50.022] | [2^41.069, 2^48.038] | [2^40.775, 2^48.029] |
| 3 | [-2^49.585, 2^50.000] | [2^9.780, 2^48.000] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^50.000] | [2^9.611, 2^48.000] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^50.000] | [2^9.418, 2^48.000] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^50.000] | [2^9.311, 2^48.000] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^50.000] | [2^9.195, 2^48.000] | [2^8.901, 2^48.000] |

### mul8 call at line 784 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.000, 2^49.003] | [-2^48.088, 2^49.996] | [-2^42.532, 2^47.990] |
| 1 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.707, 2^48.000] |
| 2 | [-2^49.000, 2^49.018] | [-2^47.985, 2^50.022] | [2^40.845, 2^48.032] |
| 3 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.558, 2^48.000] |
| 4 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.388, 2^48.000] |
| 5 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |
| 6 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.087, 2^48.000] |
| 7 | [-2^49.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.972, 2^48.000] |

### mul8 call at line 1252 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.995, 2^49.013] | [-2^49.591, 2^49.026] | [-2^42.300, 2^47.995] |
| 1 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^7.629, 2^48.000] |
| 2 | [-2^50.022, 2^49.019] | [-2^49.607, 2^49.019] | [2^39.768, 2^48.027] |
| 3 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.484, 2^48.000] |
| 4 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.313, 2^48.000] |
| 5 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.119, 2^48.000] |
| 6 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^8.011, 2^48.000] |
| 7 | [-2^50.000, 2^49.000] | [-2^49.585, 2^49.000] | [2^7.895, 2^48.000] |

### mul8 call at line 1384 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.580] | [-2^43.755, 2^49.580] | [-2^42.543, 2^47.990] |
| 1 | [-2^49.585, 2^49.585] | [2^8.484, 2^49.585] | [2^8.637, 2^48.000] |
| 2 | [-2^49.607, 2^49.610] | [2^40.622, 2^49.610] | [2^40.775, 2^48.032] |
| 3 | [-2^49.585, 2^49.585] | [2^9.333, 2^49.585] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^49.585] | [2^9.165, 2^49.585] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^49.585] | [2^8.972, 2^49.585] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^49.585] | [2^8.864, 2^49.585] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^49.585] | [2^8.748, 2^49.585] | [2^8.901, 2^48.000] |

### mul8 call at line 1558 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.584, 2^49.580] | [-2^49.018, 2^49.586] | [-2^42.543, 2^47.993] |
| 1 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.219, 2^48.000] |
| 2 | [-2^49.603, 2^49.610] | [-2^49.008, 2^49.603] | [2^40.358, 2^48.032] |
| 3 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.071, 2^48.000] |
| 4 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.901, 2^48.000] |
| 5 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.707, 2^48.000] |
| 6 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.600, 2^48.000] |
| 7 | [-2^49.585, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.484, 2^48.000] |

### mul8 call at line 1748 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.019, 2^49.578] | [-2^49.019, 2^49.578] | [-2^42.543, 2^47.991] |
| 1 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.484, 2^48.000] |
| 2 | [-2^49.010, 2^49.610] | [-2^49.010, 2^49.610] | [2^40.622, 2^48.032] |
| 3 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.335, 2^48.000] |
| 4 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^9.165, 2^48.000] |
| 5 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.972, 2^48.000] |
| 6 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.864, 2^48.000] |
| 7 | [-2^49.000, 2^49.585] | [-2^49.000, 2^49.585] | [2^8.748, 2^48.000] |

### mul8 call at line 1850 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.019, 2^49.010] | [-2^42.300, 2^47.991] | [-2^42.169, 2^47.988] |
| 1 | [-2^49.000, 2^49.000] | [2^8.484, 2^48.000] | [2^8.901, 2^48.000] |
| 2 | [-2^49.015, 2^49.019] | [2^40.622, 2^48.027] | [2^41.039, 2^48.025] |
| 3 | [-2^49.000, 2^49.000] | [2^9.335, 2^48.000] | [2^9.752, 2^48.000] |
| 4 | [-2^49.000, 2^49.000] | [2^9.165, 2^48.000] | [2^9.581, 2^48.000] |
| 5 | [-2^49.000, 2^49.000] | [2^8.972, 2^48.000] | [2^9.388, 2^48.000] |
| 6 | [-2^49.000, 2^49.000] | [2^8.864, 2^48.000] | [2^9.281, 2^48.000] |
| 7 | [-2^49.000, 2^49.000] | [2^8.748, 2^48.000] | [2^9.165, 2^48.000] |

### mul8 call at line 2016 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^43.754, 2^49.578] | [-2^48.053, 2^49.584] | [-2^42.543, 2^47.986] |
| 1 | [2^8.901, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.124, 2^48.000] |
| 2 | [2^41.039, 2^49.610] | [-2^48.010, 2^49.603] | [2^41.262, 2^48.032] |
| 3 | [2^9.752, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.973, 2^48.000] |
| 4 | [2^9.581, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.804, 2^48.000] |
| 5 | [2^9.388, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.611, 2^48.000] |
| 6 | [2^9.281, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.504, 2^48.000] |
| 7 | [2^9.165, 2^49.585] | [-2^48.000, 2^49.585] | [2^9.388, 2^48.000] |

### mul8 call at line 2209 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^48.085, 2^49.995] | [-2^48.085, 2^49.995] | [-2^42.770, 2^47.988] |
| 1 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^8.931, 2^48.000] |
| 2 | [-2^48.006, 2^50.022] | [-2^48.006, 2^50.022] | [2^41.069, 2^48.038] |
| 3 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.780, 2^48.000] |
| 4 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.611, 2^48.000] |
| 5 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.418, 2^48.000] |
| 6 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.311, 2^48.000] |
| 7 | [-2^48.000, 2^50.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |

### mul8 call at line 2311 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^49.583, 2^49.995] | [-2^42.770, 2^47.988] | [-2^42.398, 2^47.990] |
| 1 | [-2^49.585, 2^50.000] | [2^8.931, 2^48.000] | [2^8.637, 2^48.000] |
| 2 | [-2^49.606, 2^50.022] | [2^41.069, 2^48.038] | [2^40.775, 2^48.029] |
| 3 | [-2^49.585, 2^50.000] | [2^9.780, 2^48.000] | [2^9.488, 2^48.000] |
| 4 | [-2^49.585, 2^50.000] | [2^9.611, 2^48.000] | [2^9.317, 2^48.000] |
| 5 | [-2^49.585, 2^50.000] | [2^9.418, 2^48.000] | [2^9.124, 2^48.000] |
| 6 | [-2^49.585, 2^50.000] | [2^9.311, 2^48.000] | [2^9.017, 2^48.000] |
| 7 | [-2^49.585, 2^50.000] | [2^9.195, 2^48.000] | [2^8.901, 2^48.000] |

### mul8 call at line 2434 of outprfix/vg_p384_mul_base_ifma.s (0-based, comment-free lines)
| limb | A (zmm0-7), lanes 0..7 joined | B (zmm8-15) | output |
|---|---|---|---|
| 0 | [-2^48.034, 2^49.003] | [-2^48.085, 2^49.996] | [-2^42.532, 2^47.988] |
| 1 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^8.931, 2^48.000] |
| 2 | [-2^48.011, 2^49.017] | [-2^47.985, 2^50.022] | [2^41.069, 2^48.032] |
| 3 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.780, 2^48.000] |
| 4 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.611, 2^48.000] |
| 5 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.418, 2^48.000] |
| 6 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.311, 2^48.000] |
| 7 | [-2^48.000, 2^49.000] | [-2^48.000, 2^50.000] | [2^9.195, 2^48.000] |

