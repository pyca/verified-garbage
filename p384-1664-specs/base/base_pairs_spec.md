# SHIPPED VARIANT (supersedes the row-layout text below): pairs on the TRANSPOSED plain table

Branch `bench/p384-base-pairs-t` (on bench/p384-avx2-1664-v7, plus `consts/vg_p384_hcomb4t.rs` = the IFMA agent's
`VG_P384_HCOMB4T`, checked byte for byte to be the plain HCOMB4 transposed). Exact text:
`/tmp/claude-0/s/046297993360/scratchpad/agent-base-scratch/base_pairs_t.s` (3,515 lines; syms `{VG_P384_HCOMB4T}`,
`{vg_p384_mul_mod_p}`); `python3 fe/gen7.py` reproduces it byte for byte (gen7 = gen5 + the selection below).
Checks: Python reference 300 keys; `WYCHEPROOF_ROOT=... VG_CPU_FEATURES=none cargo test --release --features
cpu-features-env -- p384`. Size 18,112 B (net with the 49,152 B table: -41,664 B vs main's mul_base + HCOMB6).
Everything else (interface, plain-form scaling, madd/dbl pairs, mul2/sqr2 contracts, appendices A-C) is as below, with:
frame 424 B (+ [rsp+416] mask pointer), mul2 runs 3 selection units and sqr2 4 (16 per madd), state words MASKS
0x1200..0x1300 (16 masks) and ZEROS 0x1300..0x1500 (32 zero masks, written once in the prologue).

## Measurements of the shipped variant and of cheaper ones (config none, head vs main d9f8f02 in the same job)
| variant | branch | mul_base B | pk | sign 64/1024/16384 | CPU | run |
|---|---|---|---|---|---|---|
| SHIPPED: pairs, transposed plain table | bench/p384-base-pairs-t | 18,112 | -19.2% | -15.9/-15.2/-8.3% | Xeon 6975P-C (GNR) | 49065301067 |
| same | same | same | -19.6% | -15.7/-15.0/-8.9% | Xeon 6975P-C (GNR) | 49065318258 |
| same | same | same | -14.8% | -12.1/-11.6/-7.1% | EPYC 9V74 (Zen4) | 49065334714 |
| pairs, row plain table | bench/p384-base-pairs-plain | 15,360 | -20.1% / -15.6% | -16.3/-15.6/-8.9 / -12.6/-12.1/-7.6% | GNR 6973P-C / Zen4 | 49062807753 / 49062824688 |
| (a) mul_mod_p calls (main's structure) + plain scaling, row table | bench/p384-base-cheap-a | 8,128 | -0.2% / +0.3% | -0.0/-0.1/+0.0 / +0.1/+0.4/-0.3% | Zen3 7763 / Zen5 9V45 | 49064796925 / 49064816026 |
| (b) (a) + selection woven between the calls | bench/p384-base-cheap-b | 16,704 | -2.8% / -5.8% | -2.0/-2.1/-1.3 / -4.9/-4.4/-2.6% | Zen4 9V74 / Zen5 9V45 | 49064833816 / 49064850272 |
| (c) one local mul + one sqr subroutine, woven, row table | bench/p384-base-cheap-c | 12,032 | -13.6% / -12.8% | -11.1/-10.4/-5.9 / -10.3/-9.8/-6.1% | GNR 6975P-C / Zen4 9V74 | 49064867041 / 49064883681 |
(a)-(c) are gen6.py (fe/), all on the plain table with the same scaling; (a) and (b) were not measured on Intel.

## Transposed table: how it is read
Comb c at HCOMB4T + 3072 c; column q (q = 0..11: x0..x5, y0..y5, qword q of every entry) at + 256 q; entry e (0..31)
at + 8 e. A 16-byte load at comb + 256 q + 16 k gives qword q of entries 2k and 2k+1. Every selection reads the whole
comb (12 x 16 loads of 16 bytes, 3,072 bytes), column by column within each pair index k.

## Selection (column-wise, pair masks in memory)
- sel_begin (each step's top, after the digit: r8 = idx in 1..32, rdx = comb base):
```
movq xmm15, r8 ; pshufd xmm15, xmm15, 0          ; idx in every dword
mov rax, 0x100000001 ; movq xmm14, rax
mov rax, 0x200000002 ; movq xmm13, rax
punpcklqdq xmm14, xmm13                          ; [1, 1, 2, 2] (entry numbers 2k+1, 2k+2 per qword lane)
pshufd xmm13, xmm13, 0                           ; [2, 2, 2, 2]
16 x { movdqa xmm12, xmm14 ; pcmpeqd xmm12, xmm15 ; paddd xmm14, xmm13 ; movdqu [rdi+0x1200+16k], xmm12 }
pxor xmm0..xmm11                                 ; one accumulator per column
mov [rsp+24], rdx ; mov rax, rdi ; add rax, 0x1200 ; mov [rsp+416], rax
```
- unit k (woven at group boundaries in mul2/sqr2, where rax/rdx/flags are dead; slots +8 inside a call):
```
mov rax, [rsp+24] ; mov rdx, [rsp+416]
movdqu xmm12, [rdx]                              ; M_k
12 x { movdqu xmm13, [rax+256q] ; pand xmm13, xmm12 ; por xmm_q, xmm13 }
add rax, 16 ; add rdx, 16 ; mov [rsp+24], rax ; mov [rsp+416], rdx
```
- sel_store (next step's top): per column pair (q, q+1): `pshufd xmm12, xmm_q, 0x4e; por xmm_q, xmm12` (and for q+1:
  lane 0 | lane 1, i.e. the even and the odd entry, only one of which is non-zero), `punpcklqdq xmm_q, xmm_q+1`,
  `movdqu [rdi+0x400+8q], xmm_q`: the 12 words of the entry into XS, YS (contiguous). Then the negation as before.
- Doubling and the init/end pairs: column pointer = table base, mask pointer = ZEROS, so the units OR nothing.
- The template's first point (comb 15, round 3) uses the same masks and 16 units in a loop with pointers in r10, r11
  (no frame yet), then the fold; the second selection is a loop of 16 units.
- Count per selection: masks 84 + pointers 4 + 16 units x 41 + fold 36 = 780 instructions (row layout: 692). Above the
  660 estimated because SSE `pand` has no memory form in the model (the mask is loaded, 16) and each unit reloads and
  stores its two pointers (96). Locally the pk time is the same as the row version (20.29 vs 20.32 us).

# Baseline (no AVX2) P-384 (16,6,4) comb to ship: `vg_p384_mul_base` with pair subroutines

Bench branch: `bench/p384-base-pairs-plain` (on bench/p384-avx2-1664-v7, so the table is the shared PLAIN `VG_P384_HCOMB4`).
Exact instruction text: `/tmp/claude-0/s/046297993360/scratchpad/agent-base-scratch/base_pairs_plain.s`
(3,118 lines; Intel syntax; it becomes the `naked_asm!` body of `internal/vg_p384_mul_base.rs` with the syms
`{VG_P384_HCOMB4}` and `{vg_p384_mul_mod_p}`). Generated by `fe/gen5.py` (on `gen3.py`, `gen2.py`, `gen.py`, `fe.py`, `fe2.py`
in the same scratch dir); `python3 fe/gen5.py > base_pairs_plain.s` reproduces it byte for byte.
Correctness checked: Python P-384 reference (300 keys, `h384/check.py`), `WYCHEPROOF_ROOT=... VG_CPU_FEATURES=none cargo test
--release --features cpu-features-env -- p384`.
Size: 15,360 B (`nm -S`), main's `vg_p384_mul_base` is 10,624 B. Regions: prologue 2,476, loop 3,378, epilogue 2,722,
mul2 3,600, sqr2 3,162.

## Interface (unchanged from main's vg_p384_mul_base)
Called from `vg_ec_p384_public_key` / `vg_ecdsa_p384_sign_k` after `vg_p384_setup`, rdi = scratch (state), rsi preserved
(caller's out pointer), rbx/rbp/r12-r15 saved to [rdi+0x5b0..0x5d8] and restored by the epilogue (template code).
State words used (6 little-endian qwords each, Montgomery form unless said):
- p at [rdi+0x40]; the integer 1 at [rdi+0x100] (setup's; used as ONE below).
- X1 0x2e0, Y1 0x310, ZZ1 0x340, ZZZ1 0x580 (accumulator, XYZZ); XS 0x400, YS 0x430 (selected entry, PLAIN);
  temporaries T = 0x460, 0x490, 0x4c0, 0x4f0, 0x520, 0x550, 0x5e0; scalar bits at [rdi+0x8b0 + 24 c + r + 4 t]
  (comb c, round r, tooth t; template's recode).
- Output: X1, Y1, ZZ1, ZZZ1 in the usual (unscaled) form for the epilogue (3 x vg_p384_mul_mod_p, infinity handling).
Frame (sub rsp, 408): [rsp] saved rsi; +8 comb counter; +16 round counter; +24 selection pointer; +32 next comb;
+40 next sign; +48 next round; +56 OUTS1; +64 OUTS2; +72..168 P1 (lo, hi of product 1); +168..264 P2; +264 DUMMY (48 B);
+312 RR (R^2 mod p, 6 words); +360 ZZT (true ZZ in the doubling).

## Structure (line numbers in base_pairs_plain.s)
- 1-373: template prologue (main's emitted code adapted by the earlier (16,6,4) prototype): saves, scalar recode into
  bits, first point = comb 15 round 3 (selection loop `21:`, negation by sign, index-0 handling that never fires since the
  signed index is in 1..32), X1 = XS, Y1 = YS, frame, then digit of (comb 14, round 3) and `sel_begin`.
- 374-400: second selection as a loop (`79:`, 32 single entries).
- 401-437: plain-table init: RR to the frame; mul2(X1 = X1*RR, Y1 = Y1*RR); ZZ1 = ZZZ1 = RR.
- 438 `22:` .. `jne 22b`: per step: store the selected point (xmm0-5) to XS/YS, negate YS by sign (cmov), compute the
  next (comb, round) and its digit, `sel_begin`, madd (5 pairs, the 32 entries of the next selection woven in),
  loop control; after comb 0 of rounds 3, 2, 1: the doubling, then `jmp 22b`.
- 1058 `23:`: mul2(ZZ1 = ZZ1*ONE, ZZZ1 = ZZZ1*ONE) (unscale), frame pop, template epilogue.
- 1532 `90:` mul2; 2401 `91:` sqr2.

## Plain table: ZZ, ZZZ kept scaled by R (the only change for the shared plain HCOMB4)
Montgomery form: stored s represents s/R; mont(a, b) = a b / R mod p.
Stored ZZ1 = ZZ R^2, stored ZZZ1 = ZZZ R^2 (they represent R ZZ, R ZZZ; the true ZZ^3 = ZZZ^2 holds).
Then mont(x, ZZ1) = x ZZ R = stored form of x ZZ: U2 and S2 are exact with plain x, y; every product with ZZ1/ZZZ1
keeps the factor (madd ZZ3 = ZZ1 PP, ZZZ3 = ZZZ1 PPP; dbl ZZ' = V ZZ1, ZZZ' = W ZZZ1).
Init: X1 = mont(x, RR) = x R, Y1 = mont(y, RR), ZZ1 = ZZZ1 = RR (true Z = 1).
Doubling: M = 3 (X - ZZ)(X + ZZ) needs the true ZZ: ZZT = mont(ZZ1, ONE) (paired with V = U^2 in one mul2).
End: ZZ1 = mont(ZZ1, ONE), ZZZ1 = mont(ZZZ1, ONE).
Cost: 7 products per scalar multiplication (2 init + 3 doublings + 2 end); measured locally +0.75% pk vs the same code on
a Montgomery-form table (20.07 vs 19.92 us, pinned, min of 10), +384 B.

## madd and dbl (XYZZ, a = -3)
madd (madd-2008-s), 5 pair calls, all products fully reduced:
```
pair(P  = XS*ZZ1,  R  = YS*ZZZ1)          mul2   (7 entries)
P = P - X1; R = R - Y1                    (subs)
pair(PP = P^2,     RR = R^2)              sqr2   (4 entries)
pair(PPP = P*PP,   Q  = X1*PP)            mul2   (7)
pair(ZZZ1 = ZZZ1*PPP, TT = Y1*PPP)        mul2   (7)
X1 = RR - PPP - 2Q; RR = Q - X1 (V)       (subs)
pair(ZZ1 = ZZ1*PP, Q = R*RR)              mul2   (7)
Y1 = Q - TT
```
(7+4+7+7+7 = 32 entries.) Temp slots: P 0x460, R 0x490, PP 0x4c0, RR 0x4f0, PPP 0x520, Q 0x550, TT 0x5e0.
dbl (3 times): selection pointer reset to the table base first (the counter is past 32, so the entries read match
nothing and leave xmm0-5 unchanged); U = 2Y; pair(ZZT = ZZ1*ONE, V = U*U) (mul2); M = ZZT-based (X-ZZ), Tm = X+ZZ;
pair(W = U V, S = X1 V); pair(MM = M Tm, ZZ1 = V ZZ1); M = 3 MM; pair(ZZZ1 = W ZZZ1, Tm = W Y1); MM = M^2 (sqr2 with
dummy); X1 = MM - 2S; S = S - X1; MM = M S (mul2 with dummy); Y1 = MM - Tm.
subs/adds: 6-word sub with borrow, add back p masked (sub), add then subtract p and add back masked (add): inputs and
outputs in [0, p).

## mul2 (label 90) contract
- In: rsi = &a1, rbp = &b1, rbx = &out1, r14 = &a2, r15 = &b2, r13 = &out2 (absolute addresses: [rdi+off] or the caller's
  frame); rdi = state (reads p at [rdi+0x40]).
- Out: out_k = a_k b_k / 2^384 mod p in [0, p), for a_k, b_k < 2^384 with a_k b_k < p 2^384 (true when both < p, or one < p
  and the other < 2^384). All inputs in this comb are < p.
- Writes out1 during phase 2, while a2, b2 are still read: out1 must not alias a2 or b2 (the generator asserts it);
  out1 may alias a1/b1, out2 anything.
- Clobbers rax, rbx, rcx, rdx, rsi, rbp, r8-r15, flags, xmm14, xmm15, the caller's frame [rsp+56, rsp+264).
  Preserves rdi, rsp, xmm6-10, xmm12, xmm13. Saves nothing.
- Selection: runs 7 entries of the current selection (updates xmm0-5 accumulators, xmm11 counter, advances [rsp+24] of the
  caller by 7*96); inserted between groups at evenly spaced points.
- Phases: (1) product 1 by Comba with 3 accumulator registers, all 12 words stored to P1 (fe2.comba_mul);
  (2) product 2 likewise into P2, merged group by group with product 1's Montgomery reduction from P1 (six rounds:
  m = d0 + d0<<32; m*0xffffffff00000001 (high) and m*0xffffffff; subtract into d1..d3, borrow to d4, d5, top) plus the high
  half and the final subtraction (store V, subtract p, cmovc back from memory, store); (3) product 2's reduction.
  Groups never keep rax/rdx/flags live across a group boundary.
## sqr2 (label 91)
Same with rsi = &a1, rbx = &out1, r14 = &a2, r13 = &out2; products by the squaring Comba (21 products) and a doubling +
diagonal pass in memory (fe2.sqr_fix); 4 selection entries.

## Selection (SSE2) and where it reads the table
- Digit (gen.digit): rcx = 24 comb + round; index from 5 bits [rdi+0x8b0+rcx+4t] (t = 4..0), sign byte at +20; signed:
  idx = ((bits) xor ((sign-1) & 31)) + 1 in 1..32; r9 = sign; table address = HCOMB4 + 0xc00 comb.
- sel_begin: xmm13 = idx (dword broadcast, pshufd 0), xmm12 = 1 (broadcast), xmm11 = xmm12, xmm0-5 = 0,
  [rsp+24] = comb base.
- One entry (21 instructions): movdqa xmm15, xmm11; pcmpeqd xmm15, xmm13; paddd xmm11, xmm12;
  6 x (movdqu xmm14, [ptr + 16 i]; pand xmm14, xmm15; por xmm_i, xmm14); the pointer is reloaded from and stored back to
  [rsp+24] (+8 inside a call) around each chunk.
- Reads, for every selection, all 32 entries of the comb in address order: 96 B per entry = x (6 qwords) then y (6 qwords),
  16 bytes per load, unaligned allowed.
- After the madd: xmm0-5 = entry idx; at the next step's top stored to XS/YS, y negated (p - y) when sign = 0 (cmovz).

## Table layout dependence; cost of the transposed layout (12 qword columns x 32 entries per comb)
The selection above needs each entry's 12 qwords as 6 contiguous 16-byte pairs (row layout). In the transposed layout
(column c of comb holds qword c of entries 0..31, 256 B per column) a 16-byte load gets qword c of entries e and e+1:
- per selection: 12 columns x 16 loads = 192 loads (the same as now: 32 x 6), 192 pand, 192 por; masks per entry pair
  (qword lanes [e, e+1]: pcmpeqd of a [e,e,e+1,e+1] counter, paddd) = 32 ops, 16 masks kept in a frame area (16 stores) and
  used as memory operands (pand xmm, [mask]), then per column an OR of the two halves (pshufd + por = 24) and 6 punpcklqdq
  to rebuild the 6 xmm of the entry: about 660 instructions per selection vs 672 now (32 x 21). Count only, not built.
- Register limit: 12 column accumulators do not fit with mask/counter/temp in 16 xmm, so the selection must run column by
  column (one accumulator live, the 16 pair masks from memory). Woven into mul2/sqr2 that is a chunk = (column, pairs)
  with the column accumulator stored at chunk end, as the row version stores nothing (6 accumulators live in xmm0-5);
  about +2 instructions per chunk.
- So the transposed layout costs the baseline about the same instruction count (+-2%); the plain form costs 7 products.

## Measurements (config none; head vs base in the same job; earlier rows on the Montgomery-form table)
| variant | branch | mul_base B / net vs main (with the table) | pk | sign 64/1024/16384 | CPU | run |
|---|---|---|---|---|---|---|
| one mul + one sqr subroutine | bench/p384-base-sub | 15,616 (11,648 looped) / -44,160 (-48,128) | -13.7% | -11.1/-10.6/-6.6% | EPYC 7763 | 49054303738 |
| pairs mul2+sqr2 | bench/p384-base-pair | 19,008 (14,976 looped) / -40,768 (-44,800) | -16.1% | -13.0/-12.5/-7.6% | EPYC 7763 | 49054842652 |
| pairs + lazy, looped | bench/p384-base-pair-lazy | 15,488 / -44,288 | -20.5% | -17.1/-15.9/-10.1% | EPYC 9V45 | 49055174276 |
| THIS: pairs, looped, plain table | bench/p384-base-pairs-plain | 15,360 / -44,416 | -20.1% | -16.3/-15.6/-8.9% | Xeon 6973P-C (GNR) | 49062807753 |
| same | same | same | -15.6% | -12.6/-12.1/-7.6% | EPYC 9V74 (Zen4) | 49062824688 |
Lazy (skipping the final subtraction where only reduced-operand products read the value) showed no measurable gain and
is left out of this variant.

---------------------------------------------------------------------------------------------------------------------

## Appendix A: instruction forms vs the x86-64 model (TCB gap list)

Method: every line of base_pairs_plain.s classified as mnemonic + operand kinds (r64/r32/r8/xmm, memory width and
addressing [base+disp] / [base+index*scale+disp] / [rsp+disp] / [rip], immediate size); the same for every generated
x86-64 text of main (`crates/verified-garbage-asm-x86_64/assembly/**/*.s` at d9f8f02, 3,897 lines of distinct forms),
which the emitter only prints from model constructors. Script: `agent-base-scratch/audit/forms.py`; lists `audit/mine.txt`,
`audit/main.txt`. base_pairs_plain.s has 80 distinct forms; 59 occur in main's text (covered), including every SSE2 form
(movdqu load/store, movdqa, movq xmm<-r64, pand, por, pxor, pcmpeqd, paddd, pshufd) and movzx8/store8 with an index.
The 21 others (count = static occurrences):

| # | form (example) | count | where | model | status |
|---|---|---|---|---|---|
| 1 | `mul m64` (`mul QWORD PTR [rbp+0]`) | 102 | Comba in mul2/sqr2 (b operand) | `Instr.mul (src : Reg)` (Isa.lean:473): register only | MISSING |
| 2 | `lea r64, [reg+disp]` (`lea rsi, [rdi+736]`, `lea rbp, [rax+rax]`, `lea rdx, [r9-1]`) | 91 | pair call setup (74), `_addback` (16), next-index (2) | no general lea; only `leaSym` (Isa.lean:303) | MISSING |
| 3 | `lea r64, [rsp+disp]` | 5 | pointers to frame operands (RR, DUMMY) | none | MISSING |
| 4 | `lea r64, [rip + {SYM}]` | 5 | table base | `leaSym` (Isa.lean:303), printed `lea rax, {SYM}` | covered |
| 5 | `adc m64, r64` / `add m64, r64` (`adc QWORD PTR [rsp+96], rax`) | 20 + 2 | sqr2's diagonal pass in memory (fe2.sqr_fix) | `Instr.alu (op) (dst : Reg) (src : Src)` (Isa.lean:252): register destination | MISSING |
| 6 | `mov m64, imm` / `sub m64, imm` / `cmp m64, imm` (`sub QWORD PTR [rsp+8], 1`) | 4 + 2 + 2 | loop counters in the frame | `store` takes a Reg (Isa.lean:250), `alu` has a Reg dst | MISSING |
| 7 | `imul r64, m64, imm` (`imul rcx, QWORD PTR [rsp+32], 24`) | 4 | digit: 24 c, 3072 c | `imul3 (dst src : Reg) imm` (Isa.lean:480): register source | MISSING |
| 8 | `cmovs r64, r64` | 1 | next round clamped at 0 | `cmov (cc : Cond)` (Isa.lean:506), `Cond` = e, ne, b, ae only (Isa.lean:211) | MISSING |
| 9 | `neg r64` | 10 | sqr_fix: carry from the saved borrow (`neg cy`) | no `neg` in `AluOp` (Gpr.lean:29) | MISSING |
| 10 | `adc r32, r32` (`adc eax, eax`) | 24 | reduction rounds (carry into eax) | `alu32 .adc` (Isa.lean:260) | covered (first use) |
| 11 | `cmovc` / `cmovz` / `cmovnz` | 24 / 7 / 1 | final subtraction, negation, next comb | `cmov .b` / `.e` / `.ne` (printed cmovb, cmove, cmovne) | covered (aliases) |
| 12 | `mov r32, 0xffffffff` / `mov r64, imm64` | 29 / 4 | reduction constant / RR | `mov32 (.imm)` / `movImm64` (Isa.lean:300, printed movabs) | covered |
| 13 | `adc`/`sbb`/`sub` r64, `m64[rsp+d]` | 25 / 5 / 1 | tails reading the frame | `alu` with `Src.mem`, base rsp (MemOp: any base, State.lean:69) | covered |
| 14 | `call 90f` / `call 91f` (local), `jmp 22b`, `je 23f`, `ret` inside the body | 16 / 1 / 1 / 2 | the subroutines, the round loop | the emitter's `Prog` is structured (`.loop`, `.ite`), calls are `Code.call` of functions | not forms: restructure |

### Avoidance and cost (no TCB change unless said)
1. `mul m64`: no free avoidance. Product 1 of each pair runs alone: load b's 6 words into registers first (+6 per product,
   registers suffice); product 2 is merged with product 1's reduction (7 registers) and the Comba's 3 accumulators and 2
   pointers, so each of its products needs `mov r, [b_j]` before `mul r` (+36 per mul2, +15 per sqr2). Per madd
   (4 mul2 + 1 sqr2): about +190 instructions of ~4,300 (+4%). Recommended instead: a TCB addition `mul (src : Src)` (MUL
   r/m64, SDM Vol. 2B "MUL", same operation and timing class as the modelled `mul r64`), one constructor beside `mul`.
2. `lea`: pass operands as offsets from rdi (as main's `vg_p384_mul_mod_p` takes esi/edx/ecx): `mov esi, imm32` (`mov32`)
   instead of `lea rsi, [rdi+imm]`, and address `[rdi+rsi+8i]` (MemOp with index) in mul2/sqr2. Cost 0. `_addback`'s
   `lea rbp, [rax+rax]` -> `mov rbp, rax; add rbp, rax` (+1 per subtraction, ~8 per madd); `lea rdx, [r9-1]` -> `mov; sub`.
3. Frame operands (RR, ZZT, DUMMY, P1, P2, OUTS1/2, selection pointer): move them from the frame into free state words
   (rdi-relative), so that every operand is an rdi offset (item 2) and the subroutines touch no caller frame. Cost 0.
   (Free state ranges must be chosen against setup/sign_k's use; the frame variant is what was measured.)
4. covered.
5. sqr_fix's diagonal adds into memory -> `mov t, [m]; adc t, rax; mov [m], t` (t is free in that pass; mov keeps the
   flags): +2 per memory add, 22 per sqr2 call x2 = +44 per madd (+1%). Or do the square's doubling and diagonal in
   registers in phase 3 (not counted).
6. -> through rax (`mov rax, [m]; sub rax, 1; mov [m], rax`, `mov eax, imm; mov [m], rax`, `mov rax, [m]; cmp rax, imm`):
   +1 or +2 per use, ~4 per step. Or keep the counters in a register across the step (r15 is free outside the calls only,
   so through memory is simpler).
7. -> `mov rcx, [m]; imul3 rcx, rcx, 24`: +1 per digit (2 per step).
8. `test rsi, rsi; cmovs rsi, r8` (clamp r-1 at 0) -> `mov rsi, rcx; cmp rcx, 1; adc rsi, -1` (rsi = r - 1 + [r = 0]): same count.
9. `neg cy` (cy in {0, -1}, to set CF = [cy != 0]) -> `add cy, cy`: same count, same CF.
14. mul2 and sqr2 become two internal functions (`Code.call`), each with the contract below; the round loop becomes
   `.loop (.seq madd-step (.ite ...dbl...)) .ne` as combHJ's `stepHJI` already is (its `ite` on `rbx`). Cost ~0.
Total without the `mul m64` TCB addition: about +5% instructions per madd (mostly item 1); with it: about +1.5%
(items 2, 5, 6, 7). Not built or measured (audit round).

## Appendix B: addition order vs combHJ

Same order. combHJ (`TCombHJ.lean:181`): A = entry of comb nc-1, round s-1 (affine, ZZ = ZZZ = 1; `selectLG`, `hnegY`,
`copyPt`), then `stepHJI` with rbx = c + nc r counting down from s nc - 1: comb nc-1 .. 0 of round s-1, doubling after
comb 0 of every round but round 0, then round s-2, ... This variant: first point = comb 15 of round 3; the loop runs
(comb 14..0, round 3), doubling, (comb 15..0, round 2), doubling, (round 1), doubling, (round 0) - i.e. exactly
`stepHJI`'s sequence for nc = 16, s = 4 (entries (c, r) in the order rbx = c + 16 r = 62, 61, ..., 0).
Differences that are not about order:
- the selection of each entry runs one step ahead (during the previous madd), so the step's digit is computed for the
  next (c', r') (`next comb/round` with r clamped at 0 on the last step, whose selection is discarded);
- the digits are read from main's (32,6,2)-style byte-per-bit table at 0x8b0 (index 24 c + r + 4 t, sign at +20) from the
  template, not combHJ's planes (`bitsPl` with s = 4): for the port, use combHJ's `bitsPl 4` and `hdigit`, which give the
  same digit;
- the madd's products are the same 8M + 2S as `maddZ` (`Impl/Weierstrass/Xyzz.lean:24`) and the doubling the same
  7M + 2S as `dblZ` (Xyzz.lean:35), M = 3 (X - ZZ)(X + ZZ), only regrouped into pairs (and V stored in RR's slot instead
  of t4 so that the last pair (ZZ1', R V) is legal).
Proof note: combHJ's safety argument covers two rounds (`HambSafeTwo.lean`: with s = 2 the incomplete mixed addition never
meets O or an equal point but at the last addition); with s = 4 the single accumulator needs the s-round version
(`HambSafe.lean` states it per round's own accumulator). The tests (300 keys incl. k = 1, 2; Wycheproof) pass but do not
prove that.

## Appendix C: mapping to the existing Lean

| part of this variant | existing Lean | reuse |
|---|---|---|
| bits of k (+ c0) and digits | `mulBaseH` (`Impl/Ecdsa/X86_64.lean:400`): `addConst`, `bitsPl h.s`, `hdigit` | unchanged with s = 4, nc = 16, w = 6 (the template's own byte layout should be replaced by these) |
| first entry, A = entry, ZZZ = 1 | `combHJ` prefix (`TCombHJ.lean:182-184`) | unchanged, plus the plain-table init below |
| loop order, doubling placement | `combHJ` / `stepHJI` (`TCombHJ.lean:163`) | unchanged structure; the step body changes (next two rows) |
| madd formulas | `maddZ` (Xyzz.lean:24) as `fprogB` of `FOp.mul` calls of `vg_p384_mul_mod_p` | formulas reused; NEW: a paired FOp (`mul2 o1 a1 b1 o2 a2 b2`, `sqr2`) lowered to calls of two new internal functions, with o1 not in {a2, b2}; the schedule of 5 pairs above |
| dbl formulas | `dblZ` (Xyzz.lean:35) / `dblHJI` | formulas reused, regrouped in pairs (NEW lowering as above); plus ZZT = ZZ1 * 1 (plain table) |
| mul_mod_p users | `outOpsZ` (3 products, `TCombHJ.lean:174`), `outFix`, `hfix` | unchanged (the epilogue keeps `vg_p384_mul_mod_p`) |
| field products in madd/dbl | `vg_p384_mul_mod_p` (CIOS, one product per call) | replaced by NEW `mul2`/`sqr2` (Comba + 6-round Montgomery reduction specialised to p, two products per call, final conditional subtraction) with the contract in "mul2 (label 90) contract" |
| selection | `selectLG` / `selHJ` (one full 32-entry selection before each madd) | NEW: the next entry's selection woven into mul2/sqr2 (7/4 entries per call, running pointer, accumulators xmm0-5 and counter xmm11 live across calls; reset to the table base in the doubling); the per-entry operation (mask by compare, and, or) is selectL's |
| negation | `hnegY` | unchanged (applied at the next step's top to the stored selection) |
| plain table | the existing comb reads a Montgomery-form table (main's HCOMB6 is x R) | NEW: RR constant, init pair X1 = X1 RR, Y1 = Y1 RR, ZZ1 = ZZZ1 = RR; ZZT in the doubling; unscale ZZ1, ZZZ1 before `outOpsZ` |
