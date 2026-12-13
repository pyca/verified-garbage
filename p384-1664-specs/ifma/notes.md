# IFMA (16,6,4) P-384 mul_base: notes (agent-ifma)

Base for all runs: main abe9e504 unless stated. Config: avx,avx2,avx512bw,avx512f,bmi2,adx,avx512ifma,avx512vl.
NOTE: the ubuntu-26.04 runner pool is heterogeneous: seen AMD EPYC 9V45 (Zen 5), AMD EPYC 9V74 (Zen 4),
Intel Xeon 6975P-C (Granite Rapids). Base vs head is always on one machine, but absolute numbers differ by CPU.

## Roofline kernels (hand asm, before/around mul_base; Delta = kernel time)
| run | CPU | kernel | Delta ns | per unit |
|---|---|---|---|---|
| 49050689642 | Zen4 9V74 | pk: 256 dependent mul8 | 14720 | L8 = 57.5 ns |
| 49050689642 | Zen4 9V74 | sign: 256 independent mul8 | 14636 (3 sizes avg) | T8 = 57.2 ns |
| 49050704730 | GNR 6975P-C | pk: 256 dependent mul4 (ymm) | 7074 | L4 = 27.6 ns |
| 49050704730 | GNR 6975P-C | sign: mul_base called twice | 6762 | T_mb = 6.76 us (pk base 9022) |
| 49050719159 | GNR 6975P-C | pk: 64 hcomb_point back to back | 1687 | T_pt = 26.4 ns |
| 49050719159 | GNR 6975P-C | sign: 32 x (2 points + 3 dep mul8, chain via memory) | 5296 | 165.5 ns/iter |
| 49051105767 | GNR 6975P-C | pk: 256 dependent mul8 | 9846 | L8 = 38.5 ns |
| 49051105767 | GNR 6975P-C | sign: mul_base twice | 6977 | T_mb = 6.98 us (pk base 9388) |
| 49051105767 | GNR 6975P-C | ecdh: 256 independent mul8 (stack operands) | 11278 | T8 = 44.1 ns (no faster than dependent) |
| 49051105767 | GNR 6975P-C | verify: 64 points | 1944 | T_pt = 30.4 ns |

Findings: independent mul8s are not faster than dependent ones (Zen4 57.2 vs 57.5; GNR 44.1 vs 38.5):
mul8 is throughput-bound, so a second independent chain (4 accumulators) cannot gain ILP on mul8 itself.

Local (Intel SPR-class VM, 2.1 GHz base; harness min of 400-pk batches, interleaved, pinned):
main 8744-8789 ns, 2x2 +5.0..5.4%, 4q +3.9..4.6%, 4qp +3.4%.
Component removal from 4qp (results garbage, timing only): no point selection in loops: -1435 ns (60 points, ~24 ns each);
no mul8 in loops: -3368 ns (96 mul8, 35 ns each); all selections from one 3 KB comb (L1 resident): -233 ns only.
=> selection is not L2-bound; it is vector-port bound (~95 vector ALU ops per point, ternlog tree 47 + limb conversion 34 + masks 10).

## Variants
| idea | branch | run | CPU | pk | sign 64/1024/16384 |
|---|---|---|---|---|---|
| 2x2 (prior) | bench/p384-ifma-16-6-4 | 49044590933 | Zen5 9V45 | +5.89% | +3.82/+2.10/+0.06% |
| 4q: fused quadruple+primer, 7 mul8 instead of 9 | bench/p384-ifma-4q | 49051556734 | Zen5 9V45 | +3.83% | +3.38/+3.01/+1.07% |
| 4q vs 2x2 (base = bench/p384-ifma-txt22) | bench/p384-ifma-4q | 49051578881 | Zen4 9V74 | -1.01% | -0.87/-0.76/-0.36% |
| 4qp: 4q + selection one step ahead | bench/p384-ifma-4qp | 49051977442 | Zen4 9V74 | +3.81% | +2.17/+1.94/+0.97% |
| 4a: four accumulators (one per round, 2 zmm chains), one pass, end: quad(B) + zmm sum A+4B (+1 sigma mul8) + hsum | bench/p384-ifma-4a | 49052941779 (not measured: Zen3 runner), rerun 49053520649 | | | |
| 4qp + kmask selection (kmovw + 2 merge-masked loads per entry) | bench/p384-ifma-4qp-kmask | 49053164406 (not measured), rerun 49053538720 | | | |
| 4qp + table pre-split into 48-bit limbs (64 KB) | bench/p384-ifma-4qp-split | 49053284630 (not measured), rerun 49053556557 | | | |

Local (same harness, 40 rounds): main 8783-8811; 4q 9189; 4qp 9038-9101; 4a 9280 (+5.7%); kmask 11468 (+30%); split 9030 (= 4qp).
NOTE: some ubuntu-26.04 runners are AMD EPYC 7763 (Zen 3, no AVX-512): the job then is "Not measured" (only benchmarks.html artifact).

## Masked-load selection: constant-time evidence
- Intel DOIT list ("Data Operand Independent Timing Instructions", Table 1) includes VMOVDQU64/VMOVDQU32 (0x6F/0x7F), KMOVW, VPTERNLOGD/Q,
  VPBLENDMQ, VPMADD52LUQ, VPCMPEQQ. But the DOIT ISA guidance page ("Data Operand Independent Timing ISA Guidance", section
  "Masked Operations") says: masked operations that do not access memory have invariant latency, while for masked operations that
  access memory the mask register may affect the addresses accessed and they "may cause different timing depending on mask register
  values". So a merge-masked load whose mask is secret is NOT covered by DOIT: timing may depend on the mask. Fault suppression of
  masked-off elements (SDM Vol. 1, ch. 15, AVX-512 memory fault suppression) is irrelevant here (all entries are in bounds) and does
  not address timing. Conclusion: do not add masked loads with secret masks to the ISA model; a register-only blend (VPBLENDMQ zmm{k},
  reg, reg) or VPTERNLOG is DOIT-covered.
- Measured anyway: the kmask prototype is +30% locally (it adds 32 kmovw + 64 merge loads per point; merge-masked loads are not
  load-port-only).

## Lane utilisation (field products per pk / 8 lanes vs mul8-equivalents issued; mul4 = 0.5)
- main: useful products 776 -> 97.0 mul8-eq; issued 94 mul8 + 9 mul4 = 98.5 -> 98.5% full.
- 4q (16,6,4): useful 824 -> 103.0; issued 101 mul8 + 9 mul4 = 105.5 -> 97.6% full. Loop mul8s are 8/8 full; quad 26/28 lanes per half
  (L5 has 2 idle lanes, which nothing ready at that level can fill); hsum uses 28 of 36 lanes.
  => products already fill the lanes; one-accumulator-per-round cannot save mul8 calls, and needs more combination products (4a: +5 mul8).
  The doubling is already fused into the next madd's first product batch (the primer lanes in quad L1/L4/L6/L7).

## Results landed (base main abe9e504 unless stated)
| idea | branch | net bytes (code delta of mul_base+point, + table delta) | pk | sign 64/1024/16384 | CPU | run |
|---|---|---|---|---|---|---|
| 4qp + kmask (kmovw + 2 merge-masked loads/entry) | bench/p384-ifma-4qp-kmask | +13056 - 49152 = -36096 | +3.89% | +2.42/+2.01/+0.85% | Zen4 9V74 | 49053538720 |
| 4qp + pre-split table (64 KB) | bench/p384-ifma-4qp-split | +12288 - 32768 = -20480 | +4.31% | +2.58/+2.39/+1.01% | Zen4 9V74 | 49053556557 |
| 4qp + kblend (kmovw masks + vpblendmq tree, register-only) | bench/p384-ifma-4qp-kblend | +12480 - 49152 = -36672 | -1.06% | +3.69/+1.21/+0.43% | Intel Xeon Platinum 8573C (EMR) | 49053682233 |
Code sizes (bytes, from nm of the local harness binaries): main mul_base+point 20736; 2x2 31424; 4q 32768; 4qp 33280; kblend 33216;
split 33024; kmask 33792; 4a 37760; inline-mul8 62208. (mul8/mul4 themselves are shared, 2240 B each.)

Local timing-only experiment (results wrong): skipping mul8's normalisation of the second operand (36 of its 286 ops): kblend 9058 -> 8559 ns (-5.5%).
=> mul8 operand normalisation is the largest remaining non-madd cost; making mul8 emit normalised limbs and keeping glue in range could recover part of it.

Inlining mul8 at all 14 call sites (no call/ret), on kblend: local 9065 -> 9177 (+1.2%); code +29 KB. Weaving selection into mul8 is not
possible without spills: mul8 uses zmm0-15 as operands and zmm17-31 as temporaries (only zmm16 free); the selection needs zmm0-4 + limb regs.
| 4qp-kblend + mul8 inlined at all 14 sites | bench/p384-ifma-4qp-inline | +41472 - 49152 = -7680 | +2.79% | -2.32/-3.06/-4.36% | Zen5 9V45 | 49053912360 |
| 4qp-kblend vs 4q (base = bench/p384-ifma-4q ef457640) | bench/p384-ifma-4qp-kblend | | -2.39% vs 4q | -0.06/-1.25/-1.06% vs 4q | GNR 6975P-C | 49054006340 |
| 4a | bench/p384-ifma-4a | +17024 - 49152 = -32128 | +3.75% | +1.59/+2.64/+1.43% | Zen5 9V45 | 49054329326 (two earlier runs unmeasured, Zen3) |

Port-model bound (Intel 512-bit: madd+shifts p0 only, permutes p5, rest p0/p5; cycles = max(p0only, all/2)):
main 21478; 2x2 23118 (+7.6%); 4q 22883 (+6.5%); 4qp 23071; kblend 22891; split 22675; 4a 23386 (+8.9%).

## Round 2 (base main abe9e504, same-run base vs head; config avx,avx2,avx512bw,avx512f,bmi2,adx,avx512ifma,avx512vl)
Net bytes = (mul_base + selection functions + mul8) code delta vs main (main 18,496 B) + table delta (-49,152).
Port-model cycles: main 21,478.
| idea | branch | net bytes | pk | sign 64/1024/16384 | CPU | run | port cycles |
|---|---|---|---|---|---|---|---|
| kblend (round-1 best) | p384-ifma-4qp-kblend | +12,480 -49,152 = -36,672 | -1.06% | +3.69/+1.21/+0.43 | EMR 8573C | 49053682233 | 22,891 |
| + mul8n: bias C>>11 instead of input normalisation, normalised outputs | p384-ifma-kb-mul8n | +12,160 -49,152 = -36,992 | -2.13% | -1.80/-2.06/-0.59 | EMR 8573C | 49055609631 (first try 49055310684 unmeasured) | 21,477 |
| + one step loop for both passes | p384-ifma-kb-mul8n-shared | +9,408 -49,152 = -39,744 | -1.65% | -0.54/-0.44/+0.20 | GNR 6975P-C | 49055550605 | 21,477 |
| + pair converted in one zmm | p384-ifma-kbns-pairconv | +12,288 -49,152 = -36,864 | -5.42% | -3.27/-3.10/-1.29 | Zen4 9V74 | 49056375717 (49055680554 unmeasured) | 21,081 |
| + plain table, sigma-free 6-level quadruple, no rho mul8 at start, rho-scale before hsum | p384-ifma-kbnp-plain | +12,288 -49,152 = -36,864 | -5.97% | -3.90/-3.66/-1.53 | Zen4 9V74 | 49056061975 | 20,968 |
| + pair as subroutine, one selection function (code size) | p384-ifma-kbnpl-small | +10,432 -49,152 = -38,720 | -1.81% | -2.50/-1.33/-1.31 | Zen5 9V45 | 49056465983 | ~20,970 |
Local (SPR VM, min of interleaved runs): main 8756-8787; kblend 9065; kbn 8695; kbns 8683; kbnp 8581-8635; kbnpl 8618-8702; kbnps 8733.

### mul8n bounds (checked by model/iv.py: worst-case interval abstract interpretation of the real mul_base text, all
### loop iterations to a fixpoint, keep-mask blends as joins; and model/sim.py exact lane simulation)
- mul8n: inputs a_i, b_i are added the bias K = C >> 11 (C the old bias; K_0 = 0x80007ffffff8, K_1 = 0x7ffffffffff8,
  K_2 = 0x7fff7ffffff0, K_3..7 = K_1; K = sum K_i 2^(48i) = C/2^11 is a multiple of p), so a_i + K_i must lie in [0, 2^52).
  Interval run of mul8n alone: no violation for inputs in [-2^50.9, 2^50.9] (madd operands in range, no 64-bit overflow, every
  logical shift of a non-negative value); exact simulation: 3000 random/extreme pairs correct mod p for |inputs| <= 2^50.5.
  Outputs after the added carry pass and fold: [-2^42.77, 2^48.04] (limb 0 can go slightly negative from the -c*2^32 fold).
- Whole mul_base (4qp/kblend glue and the plain variant's glue): worst-case mul8n operands A in [-2^50.03, 2^50.03],
  B in [-2^49.60, 2^50.03] over every call; 0 violations. With K = C>>12 or C>>13 the glue goes below -K (violations), with
  C>>10 operands exceed 2^52: C>>11 is the only shift of the existing bias that works.
- Point limbs: x in [0, 2^48), y in [-(2^48-1), 2^48-1] (conditional negation), unused lanes 0 (now x garbage in [0,2^48), blended out by madd1).
- mul8 is called only by mul_base, and mul4 (hsum) keeps the old big-bias normalisation, so nothing else depends on mul8's contract.

### Product counts (item 4)
- 2x2: two dbl8 (4 levels each) + primer mul8 = 9 levels. 4q: 7 levels, 26 products/half (2 doublings x 9 products + 2 z^2=sigma*ZZ
  + 6 primer-chain products), 2 idle lanes.
- Combined double-and-add at the boundary: already done in 4q (primer = the next madd's ZZ*x', ZZZ*y' lanes). The madd's R^2, P^2
  need X'', Y'' from the last level, so nothing more can share a level: no saving.
- a = -3 XYZZ doubling with unscaled ZZ (plain table): M = 3(X-ZZ)(X+ZZ) needs no sigma product, so 2 doublings + primer fit 6
  levels with all 4 lanes full (24 products): -1 mul8. Plain entries also make set's rho mul8 unnecessary (-1), but hsum still
  expects rho-scaled ZZ/ZZZ, so one rho-scale mul8 is added before it (+1): net -1 mul8 per pk (built: kbnp-plain).
  Removing the rho-scale too (fold rho into hsum's free sum2 lane, since rho*R^2 becomes R^2) would save one more; not built.

## Round 3: shipping candidates, each against main in its own run (base and head on one runner)
| variant | branch | net bytes | pk | sign 64/1024/16384 | CPU | run | port cycles |
|---|---|---|---|---|---|---|---|
| kbnp (mul8n+shared loop+pair conv, Montgomery table) | p384-ifma-kbns-pairconv | -36,864 | -1.93% | -1.03/-0.77/+0.46 | GNR 6975P-C | 49056864818 | 21,081 |
| kbnp | same | | -5.42% | -3.27/-3.10/-1.29 | Zen4 9V74 | 49056375717 | |
| kbnpl (kbnp + plain table, 6-level quad) | p384-ifma-kbnp-plain | -36,864 | -3.83% | -2.39/-1.37/-1.60 | EMR 8573C | 49059568756 | 20,968 |
| kbnpl | same | | -4.38% | -3.12/-2.61/-1.08 | Zen5 9V45 | 49056883569 | |
| kbnpl | same | | -5.97% | -3.90/-3.66/-1.53 | Zen4 9V74 | 49056061975 | |
| kbnpl | same | | -5.62% | -3.63/-3.35/-1.44 | Zen4 9V74 | 49058154207 (dispatched for Intel, landed AMD) | |
| kbnps (kbnpl + pair subroutine) | p384-ifma-kbnpl-small | -38,720 | -1.81% | -2.50/-1.33/-1.31 | Zen5 9V45 | 49056465983 | 20,968 |
| kbnps | same | | +0.98% | -0.45/-0.37/+0.28 | GNR 6975P-C | 49056901000 | |
| kbnps + rho fold | p384-ifma-kbnps-rhofold | -38,656 | -2.03% | -0.38/-0.63/+0.36 | GNR 6975P-C | 49058171669 | 20,858 |
| kbnps + rho fold | same | | -5.58% | -3.60/-3.41/-1.42 | Zen4 9V74 | 49058456855 | |
| kbnpl + rho fold | p384-ifma-kbnpl-rhofold | -36,800 | -1.92% | -1.36/-1.30/-1.07 | GNR 6975P-C | 49058475760 | 20,858 |
| kbnpl + rho fold | same | | +0.55% | -2.17/-1.20/-0.26 | GNR 6973P-C | 49059004339 (dispatched for AMD) | |
| kbnpl + rho fold | same | | -1.88% | -0.36/-1.29/-1.15 | GNR 6975P-C | 49059237369 (dispatched for AMD) | |
kbnpl already has the shared step loop (pipeline.py applies it). Unmeasured (Zen3) dispatches: 49057097932, 49058188978, 49058437531,
49058770440, 49058787594, 49058986995, 49059212982, 49059588311, 49059803088, 49060002377. kbnpl+rho fold has no AMD row (5 tries).
k1-only constraint: started (kconstrain.py), cancelled by the coordinator before it built; no numbers.
mul8n text + per-call-site interval tables: /tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/mul8n_spec.md

## Round 4: opmask-free variants, and kbnps vs kbnpl (one run per variant, base main abe9e504; same-job impossible)
Net bytes = code (mul_base + selection + mul8) - 18,496 (main) - 49,152 (table). Port cycles: main 21,478.
| variant | branch | net bytes | pk | sign 64/1024/16384 | CPU | run | port cycles |
|---|---|---|---|---|---|---|---|
| kbnpl (k regs) | p384-ifma-kbnp-plain | -36,864 | -5.72% | -3.55/-3.29/-1.40 | Zen4 9V74 | 49060774768 | 20,968 |
| kbnps (k regs) | p384-ifma-kbnpl-small | -38,720 | -4.08% | +0.04/-0.70/+1.65 | EMR 8573C | 49060793960 | 20,968 |
| kbnph (k regs; pair subroutine only off the hot loop) | p384-ifma-kbnph | -38,016 | -2.47% | -2.52/-2.09/+0.20 | EMR 8573C | 49060813953 | ~20,990 |
| kbnph | same | | -0.60% | -0.72/-0.73/-0.53 | GNR 6975P-C | 49061313543 | |
| kbnph | same | | -5.20% | -3.02/-2.83/-1.18 | Zen4 9V74 | 49061584282 | |
| kfr (no opmask: ternlog tree with vmovq+vpbroadcastq masks, vinserti64x4 pair conversion, rho fold) | p384-ifma-kfr | -36,288 | -5.93% | -3.78/-3.58/-1.49 | Zen4 9V74 | 49060833279 | 21,005 |
| kfr | same | | -6.04% | -3.87/-3.70/-1.52 | Zen4 9V74 | 49061294947 | |
| kfr | same | | -5.93% | -3.87/-3.64/-1.55 | Zen4 9V74 | 49061564590 | |
| kfrg (kfr, masks by vpbroadcastq zmm, r64) | p384-ifma-kfrg | -36,480 | -4.38% | -2.51/-2.69/-1.05 | EMR 8573C | 49060852232 | 20,825 |
| kfrg | same | | -4.87% | -2.51/-1.73/+0.72 | EMR 8573C | 49061333226 | |
| **kfrt (kfr + table stored by qword column, selection by 2 vpermt2q + 1 ternlog per qword, no tree, no opmask)** | p384-ifma-kfrt | -35,712 | **-8.63%** | -4.70/-5.10/-1.55 | EMR 8573C | 49061054413 | 20,825 |
| kfrt | same | | -6.53% | -3.83/-3.49/-1.38 | GNR 6975P-C | 49061276295 | |
| kfrt | same | | -7.84% | -4.91/-4.47/-1.97 | Zen4 9V74 | 49061546609 | |
Local (SPR VM): main 8777; kbnpl 8642-8663; kbnps 8690; kbnph 8737; kf 8735; kfr 8650-8666; kfrg 8578-8637; kfrh 8722; kfrt 8176.
kfr never landed on Intel (3 AMD runs); kfrg (kfr with one-instruction mask broadcasts) is its Intel stand-in.
kfrt: table layout is per comb 12 qword columns x 32 entries (still 49,152 B); entry e of comb c, column j at 3072c + 256j + 8e.
Python check: 200 random (c, e) reconstruct the original 96-byte entry. Index for vpermt2q = r8 broadcast (low 4 bits), bit 4 by a
broadcast mask and vpternlogq. Selected qwords stored with vmovq to EN (12 stores), then the unchanged pair conversion.
Instruction forms used by kfrt beyond main's: vpermt2q zmm,zmm,zmm; vmovq m64,xmm; embedded-broadcast vpaddq/vpandq {1to8} (mul8n and
pair conversion); vinserti64x4 zmm,zmm,ymm,1 and vpbroadcastq ymm,m64 (already used). No kmov, no {k}, no masked loads.

## Round 5: TCB gap audit of kfrt -> agent-ifma-scratch/kfrt_tcb_audit.md
124 distinct forms; 113 already in main's generated code. Missing: vpermt2q (alt: vpermt2d, Avx512.lean:114, dword-pair
index), vmovq m64,xmm (alt: ascending ymm evStore), vpaddq m64{1to8} (alt: vbroadcasti64x4 rows + reg vpaddq, or add to
ZBcstOp), mov m64,imm and cmp m64,imm (alt: via rax), the rsp frame (alt: SN/sign/EN2/K in the SLOTS region 2240..3296),
the jmp of the shared loop (alt: nested .loop with a memory pass counter). All alternatives: no extra vector ALU op.
DOIT: VPERMT2Q 0x7e, VPERMT2D 0x7e, VPERMI2Q 0x76 listed in Intel's DOIT Table 1 (VPERMB not).

## Round 6: kfrt0 (kfrt with only forms main's generated code already uses) -> spec agent-ifma-scratch/kfrt0_spec.md
| variant | branch | net bytes | pk | sign 64/1024/16384 | CPU | run | port cycles |
|---|---|---|---|---|---|---|---|
| kfrt0 | p384-ifma-kfrt0 | 32,064 - 18,496 - 49,152 = -35,584 | -7.13% | -4.40/-4.08/-1.79 | Zen4 9V74 | 49062470307 | 20,393 |
| kfrt0 | same | | -7.20% | -4.55/-4.10/-1.80 | Zen4 9V74 | 49062807653 (aimed at Intel) | |
| kfrt0 | same | | -7.38% | -4.40/-4.09/-1.85 | Zen4 9V74 | 49063073498 (aimed at Intel) | |
| kfrt0 | same | | -8.64% | -4.82/-4.70/+0.29 | EMR 8573C | 49063349887 | |
| kfrt (reference) | p384-ifma-kfrt | -35,712 | -8.63 / -6.53 / -7.84% | EMR / GNR / Zen4 | | 49061054413 / 49061276295 / 49061546609 | 20,393 (corrected: kfrt's 20,825 counted vmovq stores as p5) |
Local: main 8807, kfrt 8182, kfrt0 8170.

## Round 7 (kfr0) - cancelled by the coordinator
Built bench/p384-ifma-kfr0 (fe982bfb, pushed): kfr's ternlog-tree selection on the entry layout + kfrt0's no-TCB avoidances.
Checks done: cargo test p384 (IFMA config) passes; form audit 115 forms, only the same 3 E5Op register combinations as kfrt0;
mul8n interval tables identical (0 violations); Python model of the tree selection text matches the plain table (300 cases).
Local only: main 8806, kfr 8637, kfr0 8522 (-3.2%), kfrt0 8138. Port model 21,005. Code 31,296 B (net -36,352).
CI run 49064983731 cancelled before measuring. Spec written anyway: agent-ifma-scratch/kfr0_spec.md.
