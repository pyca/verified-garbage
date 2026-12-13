# kfrt: instruction forms vs the x86-64 model (TCB gap list)

Source: every vector/opmask and every new scalar form in kfrt's generated text
(`agent-ifma-scratch/outkfrt/*.s`: vg_p384_mul_base_ifma, vg_p384_hcomb_point_ifma, vg_p384_hcomb_sel_ifma,
vg_p384_hcomb_sel2_ifma, vg_p384_mul8_ifma (mul8n)). mul4 and mul_mod_p_adx are main's, unchanged.
A form = mnemonic + operand kinds (xmm/ymm/zmm 0-15 vs 16-31, memory width, {1to8}, imm). kfrt has 124 distinct forms
(full list: agent-ifma-scratch/forms.txt for the vector ones). 113 of them already occur in main's generated x86-64 code,
which the emitter only prints from model constructors, so they are covered. The 11 that occur nowhere in today's
generated code:

| # | form (example) | where | model constructor | status |
|---|---|---|---|---|
| 1 | `vpermt2q zmm0-15, zmm0-15, zmm0-15` (`vpermt2q zmm0, zmm10, zmm1`) | selection (sel, sel2, point) | none; sibling `ZOp.vpermt2d` (Avx512.lean:114, zmm0-15) | MISSING |
| 2 | `vmovq m64, xmm0-15` (`vmovq QWORD PTR [rdi+3648], xmm0`) | selection: 12 qword stores to EN/EN2 | none: `vmovqLoad` (Isa.lean:347) is load-only, `VOp.vmovq` (Avx.lean:77) / `EOp.vmovq` (Evex.lean:114) are xmm <- r64 | MISSING |
| 3 | `vpaddq zmm0-15, zmm0-15, m64{1to8}` | mul8n bias adds (16 per call) | none: `ZBcstOp` = vpmuludq, vpandq, vporq (Avx512.lean:250-251, used by `Instr.zbcst` Isa.lean:385) | MISSING |
| 4 | `vpsubq zmm0-15, zmm0-15, zmm16-31` | mul8n output fold | `E5Op.bin .vpsubq` (Evex.lean:240, EBinOp Evex.lean:62; VReg = all 32) | covered (first use) |
| 5 | `vpxorq zmm0-15, zmm0-15, zmm16-31` | pair conversion (sign) | `E5Op.bin .vpxorq` (Evex.lean:240) | covered (first use) |
| 6 | `vpermq zmm0-15, zmm16-31, imm` | quad6 glue | `E5Op.vpermq` (Evex.lean:246) | covered (first use) |
| 7 | `mov m64, imm32` (`mov QWORD PTR [rdi+7936], 0`) | init: pass counter, zero/one constants | none: `Instr.store (dst : MemOp) (src : Reg)` (Isa.lean:259) takes a register | MISSING |
| 8 | `cmp m64, imm32` (`cmp QWORD PTR [rdi+7936], 0`) | shared step loop: pass test | none: `Instr.alu (op) (dst : Reg) (src : Src)` (Isa.lean:261) has a register destination | MISSING |
| 9 | `vmovdqu64 m512(rsp), zmm` / `vmovdqu64 zmm, m512(rsp)` | SN slot (next entry) on the stack | `e5Store`/`e5Load` (Isa.lean:430/427) take any MemOp | covered as forms, but see 10 |
| 10 | `mov rsp, rbp` (+ `mov rbp, rsp`, `sub rsp, 640`, `and rsp, -64`) | stack frame for SN | model allows only `subRsp`/`addRsp` frames (< 4096, multiple of 8; Isa.lean:105-114), no alignment `and`, no `mov rsp` | MISSING (by the model's frame rules) |
| 11 | `jmp label` back to the step loop | shared step loop | the emitter's `Prog` is structured (`.loop`, `.ite`); no free jump | not a form: restructure |

Forms 4-6 are emitted by the printer from existing constructors (a register combination the generated code had not used yet).
Everything else in kfrt (vpmadd52 on zmm16-31 ← zmm0-15, vpshufb, vpsraq, vinserti64x4 with ymm16-31 sources,
vpbroadcastq ymm16-31 ← m64 (`evBroadcastLoad` Isa.lean:416), vmovq xmm0-15 ← r64 (`VOp.vmovq` Avx.lean:77),
vpbroadcastq zmm0-15 ← xmm0-15 (`ZOp.vpbroadcastq` Avx512.lean:79), vpandq zmm0-15, zmm0-15, m64{1to8} (`ZBcstOp.vpandq`,
Avx512.lean:251 via Isa.lean:385), vbroadcasti64x4 (`e5Broadcast` Isa.lean:433), vextracti64x4 m256 (`e5ExtractStore`
Isa.lean:424), ymm loads/stores (`evLoad`/`evStore` Isa.lean:403/405), zmm loads/stores (`e5Load`/`e5Store` Isa.lean:427/430),
vpternlogq (`EOp`/`E5Op.vpternlogq` Evex.lean:121/253), vzeroupper (Avx.lean:79)) already appears in main's code.

## Alternatives for each MISSING form (no TCB change), with cost

1. vpermt2q -> `vpermt2d zmm, zmm, zmm` (Avx512.lean:114; all registers used are zmm0-3, zmm10, zmm11, so the zmm0-15
   restriction does not bite). Build the index once per point as dword pairs: lo = 2*(e & 15), q = lo | (lo+1) << 32,
   then the existing `vmovq xmm10, r64` + `vpbroadcastq zmm10, xmm10`. vpermt2d over two registers selects among 32
   dwords = 16 qwords; dword index bit 4 is entry bit 3, as vpermt2q's qword index bit 3 was. Cost: ~3 scalar ops per
   point (shl/lea/or), 0 vector ops. Same semantics on every selected qword.
2. vmovq m64, xmm -> `vmovdqu64 YMMWORD PTR [EN+8j], ymm0` (evStore, Isa.lean:405), stores in ascending j: the selected
   qword is in every lane, each store writes qwords j..j+3, and store j+1 overwrites the three extras. Cost: none in ALU
   (same 12 stores, 32 bytes each); it writes 24 bytes past each 96-byte entry, so EN2 and the sign vector must not follow
   each other closely (move them, see 10). The later 8-byte broadcast loads that span two stores fail store forwarding
   exactly as they do with vmovq today.
3. vpaddq m64{1to8} -> keep K as three 32-byte rows (K_i repeated 4 times; 96 bytes in the SLOTS region, see 10), load each
   once per call with `vbroadcasti64x4 zmm29..31, m256` (e5Broadcast, before the body overwrites zmm29-31) and use
   `vpaddq zmm, zmm, zmm29..31` (E5Op.bin). Cost: 3 loads per mul8n call (load ports), 0 extra ALU. (Or add `vpaddq` to
   `ZBcstOp`, a one-line TCB change next to `vpandq`.)
7. mov m64, imm -> `xor eax, eax` (or `mov eax, 1`) then `mov [m], rax` (`store`). Cost: 1 scalar op once per pk.
8. cmp m64, imm -> `mov rax, [m]` then `cmp rax, imm` (`alu` with register dst). Cost: 1 scalar op per pass (2 per pk).
10. stack frame -> put SN (512 B), the sign vector (64 B), EN2 (128 B incl. the 24-byte overrun of item 2) and the K rows (96 B)
   in the SLOTS region, rdi+2240..3296 (1,056 B), which only hsum writes and nothing reads between init and hsum (all mul8n
   calls happen before hsum in kfrt's rho-fold layout). SN at 2240 (64-aligned), sign at 2752, EN2 at 2816, K at 2944.
   No frame at all. Cost: 0. (A `subRsp 640` frame without the alignment `and` is also modelled, but SN would be unaligned.)
11. shared loop -> `.loop (.seq (.loop stepP .ne) passBlock) .ne` with the pass counter in memory: passBlock =
   [mov rax, [cnt]; add rax, 1; mov [cnt], rax; cmp rax, 1] ; `.ite .e between []` ; [mov rax,[cnt]; cmp rax, 2].
   Cost: ~6 scalar ops per pass. Same code size.
Total cost of avoiding every MISSING form: ~10 scalar ops per point-pair (item 1, 64 points) plus 3 loads per mul8n call;
no extra vector ALU op, so the port model is unchanged (kfrt 20,825 cycles). Not built or measured (audit-only round).

## DOIT (timing) cross-check
Intel, "Data Operand Independent Timing Instructions" (software-security-guidance resources page), Table 1 lists:
VPERMT2Q (0x7e), VPERMT2D (0x7e), VPERMI2Q (0x76), VPERMI2D (0x76), VPERMQ (0x0 and 0x36), VPERMD (0x36), VPERMW (0x8d);
VMOVQ (0x6e, 0x7e, 0xd6); VPBROADCASTQ (0x59, 0x7c); VINSERTI64X4 (0x3a). (VPERMB is not listed.)
So VPERMT2Q and its vpermt2d replacement are both DOIT-listed: their latency does not depend on data operand values,
including the secret index. The page's caveats apply: listed instructions may still vary with memory addresses (only
register forms are used here) and the list says nothing about power/frequency channels.
