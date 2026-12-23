module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample
public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# ML-DSA on x86-64: `vg_mldsa_bounded_streams4`, `_avx2` and `_avx512`

`streams4Avx2(seed = rdi, r = esi, out = rdx) -> eax` starts four calls of
`vg_mldsa_rej_bounded_poly`, at once: those with the seeds `ρ′ ‖ r + k ‖ 0`,
for `k` from 0 to 3, with the 64 bytes `ρ′` at `seed`, and their working space
at `out + 2048 k`. It writes the first 272 bytes of SHAKE256 of seed `k` (2
blocks) to byte 840 of working space `k`, and its Keccak state after them to
byte 0 (25 lanes), where that function, called with `ready = 1`, expects them,
and returns 1. The baseline implementation (`streams4`) only returns 0, with
which that function hashes its seed itself.

The four states are interleaved in the four 64-bit elements of `ymm` registers
(`Impl/Sha3/X86_64/X4.lean`), in the working space at `r10 = out + 8192`: the
states (800 bytes), the second buffer of the permutation (800 bytes) and the
table of the round constants (768 bytes). `setup` writes the padded seeds, one
block each: `ρ′` in lanes 0 to 7 of every state, `r + k`, a zero byte and
SHAKE's suffix in lane 8, and the last bit of the padding in lane 16.

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Streams4

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb st permute4 permute4C rcTable)

/-- The states, in `out`. -/
def oW : Nat := 8192

def pro : List Instr := [.mov .r10 (.reg .rdx), .alu .add .r10 (.imm (BitVec.ofNat 32 oW)), .mov .r11 (.reg .rdx)]

/-- `rax` to lane `i` of every state. -/
def bc (i : Nat) : List Instr :=
  [.vop (.vmovq .xmm0 .rax), .vop (.vpbroadcastq .l256 .xmm0 .xmm0), st .r10 i .xmm0]

/-- `r + k`, a zero byte and the suffix, to lane 8 of state `k`. -/
def lane8 (k : Nat) : List Instr :=
  [.mov32 .rax (.reg .rsi), .alu32 .add .rax (.imm (BitVec.ofNat 32 (0x1f0000 + k))), .store (at_ .r10 (256 + 8 * k)) .rax]

/-- The lanes that are zero in the padded seeds. -/
def zLane (j : Nat) : Nat := if j < 7 then 9 + j else 10 + j

/-- The padded seeds. -/
def setup : List Instr :=
  (List.range 8).flatMap (fun i => .mov .rax (.mem (at_ .rdi (8 * i))) :: bc i) ++ (List.range 4).flatMap lane8 ++
    vb .vpxor .xmm0 .xmm0 .xmm0 :: (List.range 15).flatMap (fun j => [st .r10 (zLane j) .xmm0]) ++
    .movImm64 .rax 0x8000000000000000 :: bc 16

/-- The arguments of `permute4`. -/
def permArgs : List Instr :=
  [.mov .rdi (.reg .r10), .mov .rsi (.reg .r10), .alu .add .rsi (.imm 800), .mov .rdx (.reg .r10),
    .alu .add .rdx (.imm 1600), .mov .rcx (.reg .r10), .alu .add .rcx (.imm 2368)]

/-- The first `n` lanes of state `k` to `dst + 2048 k`. -/
def copy (dst : Reg) (n : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r10), .mov .rsi (.reg dst), .mov32 .rcx (.imm (BitVec.ofNat 32 n))])
    (.loop (.block ((List.range 4).flatMap (fun k => [.mov .rax (.mem (at_ .rdi (8 * k))), .store (at_ .rsi (2048 * k)) .rax]) ++
      ([.alu .add .rdi (.imm 32), .alu .add .rsi (.imm 8), .alu .sub .rcx (.imm 1)] : List Instr))) .ne)

/-- The two blocks of output, with the states permuted by `perm`. -/
def squeeze2 (perm : Prog isa) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .r11), .alu .add .r8 (.imm 840), .mov32 .r9 (.imm 2)])
    (.loop (.seq (.block permArgs) (.seq perm (.seq (copy .r8 17)
      (.block [.alu .add .r8 (.imm 136), .alu .sub .r9 (.imm 1)])))) .ne)

/-- The four streams, with the states permuted by `perm`. -/
def streams4With (perm : Prog isa) : Prog isa :=
  .seq (.block (pro ++ rcTable .r10 50 ++ setup)) (.seq (squeeze2 perm) (.seq (copy .r11 25)
    (.block [.vop .vzeroupper, .mov32 .rax (.imm 1)])))

/-- `vg_mldsa_bounded_streams4_avx2`, and with `fast` `_avx512`. -/
def streams4Avx2 (fast : Bool := false) : Prog isa := streams4With (permute4C fast)

/-- `streams4Avx2` with the permutation inlined, which its proofs are about. -/
def streams4I (fast : Bool) : Prog isa := streams4With (permute4 fast)

/-- `vg_mldsa_bounded_streams4`: the caller's samplers hash their seeds. -/
def streams4 : Prog isa := .block [.alu32 .xor .rax (.reg .rax)]

end VG.Impl.MlDsa.X86_64.Sample.Streams4
