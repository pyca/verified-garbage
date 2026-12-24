module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: `vg_mldsa_bounded_streams`, `_avx2` and `_avx512`

`streams(seed = rdi, r = esi, out = rdx, n = ecx) -> eax` starts `4 n` calls of
`vg_mldsa_rej_bounded_poly` (`n` is 1 or 2): those with the seeds
`ρ′ ‖ r - k ‖ 0`, for `k` from 0 to `4 n - 1`, with the 64 bytes `ρ′` at `seed`,
and their working space at `out + 1152 k`. It writes the first 272 bytes of
SHAKE256 of seed `k` (2 blocks) to byte 840 of working space `k`, and its Keccak
state after them to byte 0 (25 lanes), where that function, called with
`ready = 1`, expects them, and returns 1. The baseline implementation
(`streamsNone`) only returns 0, with which that function hashes its seed itself.

A working space is 2048 bytes, but what is written ahead of a call is in its first
1152 (`oWs`): the spaces overlap, and the seeds are in descending order, so that
a caller that samples in ascending order never overwrites what a later call
needs.

The states are interleaved, four in each 800 bytes, in the four 64-bit elements
of `ymm` registers (`Impl/Sha3/X86_64/X4.lean`), at `rdi = out + 9216`. With AVX2
(`streamsAvx2`) four are permuted at a time, with the permutation's second
buffer after them; with AVX-512 (`streamsAvx512`) all eight, or four.
`setup` writes the padded seeds, one
block each: `ρ′` in lanes 0 to 7 of every state, `r - k`, a zero byte and
SHAKE's suffix in lane 8, and the last bit of the padding in lane 16.
`copy` copies four lanes of four states at a time, and so a few more than
needed.

Every address and branch depends only on the pointers and on `n`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Streams

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.Shake34 (sOff nS nG)
open VG.Impl.Sha3.X86_64.X4 (vb st tr4 permute4 permute4C permuteN permuteNC)

/-- The distance between two working spaces. -/
def oWs : Nat := 1152

/-- The states, in `out`. -/
def oSt : Nat := 9216

/-- The pointers: `r10` to `ρ′`, `r11` to the output and `rdi` to the states; and `r` in `r9d` and `n` in `r8`. -/
def pro : List Instr :=
  [.mov32 .r8 (.reg .rcx), .mov32 .r9 (.reg .rsi), .mov .r10 (.reg .rdi), .mov .r11 (.reg .rdx), .mov .rdi (.reg .rdx),
    .alu .add .rdi (.imm (BitVec.ofNat 32 oSt))]

/-- `ymm0` to lane `i` of every state. -/
def row (w : Bool) (i : Nat) : List Instr := (List.range (nG w)).map fun g => st .rdi (25 * g + i) .xmm0

/-- `rax` to lane `i` of every state. -/
def bc (w : Bool) (i : Nat) : List Instr :=
  .vop (.vmovq .xmm0 .rax) :: .vop (.vpbroadcastq .l256 .xmm0 .xmm0) :: row w i

/-- `r - k`, a zero byte and the suffix, to lane 8 of state `k`. -/
def lane8 (k : Nat) : List Instr :=
  [.mov32 .rax (.reg .r9), .alu32 .add .rax (.imm (BitVec.ofNat 32 (0x1f0000 - k))), .store (at_ .rdi (sOff k 8)) .rax]

/-- The lanes that are zero in the padded seeds. -/
def zLane (j : Nat) : Nat := if j < 7 then 9 + j else 10 + j

/-- The padded seeds. -/
def setup (w : Bool) : List Instr :=
  (List.range 8).flatMap (fun i => .mov .rax (.mem (at_ .r10 (8 * i))) :: bc w i) ++ (List.range (nS w)).flatMap lane8 ++
    vb .vpxor .xmm0 .xmm0 .xmm0 :: (List.range 15).flatMap (fun j => row w (zLane j)) ++
    .movImm64 .rax 0x8000000000000000 :: bc w 16

/-- Four lanes of every state, from `rsi`, those of state `k` to `rcx + 1152 k`. -/
def lanes4 (w : Bool) : List Instr := (List.range (nG w)).flatMap fun g => tr4 .rsi .rcx (800 * g) (4 * oWs * g) oWs 0

/-- The first `4 n` lanes of state `k` to `r11 + 1152 k + off`. -/
def copy (w : Bool) (off n : Nat) : Prog isa :=
  .seq (.block [.mov .rsi (.reg .rdi), .mov .rcx (.reg .r11), .alu .add .rcx (.imm (BitVec.ofNat 32 off)),
      .mov32 .rdx (.imm (BitVec.ofNat 32 n))])
    (.loop (.block (lanes4 w ++
      ([.alu .add .rsi (.imm 128), .alu .add .rcx (.imm 32), .alu .sub .rdx (.imm 1)] : List Instr))) .ne)

/-- The states permuted by `perm`. -/
def permute (perm : Prog isa) : Prog isa := .seq (.block [.mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800)]) perm

/-- The streams of `nS w` states, permuted by `perm`, to the working spaces from `r11`. -/
def group (w : Bool) (perm : Prog isa) : Prog isa :=
  .seq (.block (setup w)) (.seq (permute perm) (.seq (copy w 840 5) (.seq (permute perm) (.seq (copy w 976 5) (copy w 0 7)))))

def epi : List Instr := [.vop .vzeroupper, .mov32 .rax (.imm 1)]

/-- With AVX2, `n` times four streams, permuted by `perm`. -/
def streamsAvx2With (perm : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (.loop (.seq (group false perm)
    (.block [.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * oWs))), .alu32 .sub .r9 (.imm 4), .alu .sub .r8 (.imm 1)])) .ne) (.block epi))

/-- With AVX-512, four streams or eight at once, permuted by `perm false` or `perm true`. -/
def streamsAvx512With (perm : Bool → Prog isa) : Prog isa :=
  .seq (.block (pro ++ ([.alu .cmp .r8 (.imm 1)] : List Instr)))
    (.seq (.ite .e (group false (perm false)) (group true (perm true))) (.block epi))

/-- `vg_mldsa_bounded_streams_avx2`, and with `fast` `_avx512`. -/
def streams (fast : Bool := false) : Prog isa :=
  bif fast then streamsAvx512With (permuteNC · true) else streamsAvx2With (permute4C false)

/-- `streams` with the permutations inlined, which its proofs are about. -/
def streamsI (fast : Bool) : Prog isa :=
  bif fast then streamsAvx512With (permuteN · true) else streamsAvx2With (permute4 false)

/-- `vg_mldsa_bounded_streams`: the caller's samplers hash their seeds. -/
def streamsNone : Prog isa := .block [.alu32 .xor .rax (.reg .rax)]

end VG.Impl.MlDsa.X86_64.Sample.Streams
