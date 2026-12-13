module

-- separate module: the IFMA comb's selection, which its comb (on its own branch) imports with this file's proof

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb

/-!
# P-384 on x86-64 with AVX512_IFMA: an entry from a table stored by columns

Comb `c`'s table is 12 columns of 32 quadwords, entry `e`'s word `j` at `256 j + 8 e` from `rdx`. With `r8`'s low
five bits `e`: every doubleword pair of `zmm10` is `(2 (e mod 16), 2 (e mod 16) + 1)`, `zmm11` is all ones iff
`e ≥ 16`; for each column, `vpermt2d` takes word `e mod 16` of its first 16 entries, and of its last 16, into every
quadword, `vpternlogq` the one that `zmm11` chooses, and a store of 32 bytes puts it at `en + 8 j` (ascending, so
that each store's last 24 bytes are the next one's first).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.SelKfrt

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- The index of the doubleword pairs into `zmm10`, the choice of the half into `zmm11`. -/
def selIdx : List Instr :=
  [.mov .rax (.reg .r8), .alu .and .rax (.imm 15), .alu .add .rax (.reg .rax), .mov .rcx (.reg .rax), .alu .add .rcx (.imm 1),
    .shift .shl .rcx 32, .alu .or .rax (.reg .rcx), .vop (.vmovq .xmm10 .rax), .zop (.vpbroadcastq .xmm10 .xmm10),
    .mov .rax (.reg .r8), .shift .shr .rax 4, .alu .and .rax (.imm 1), .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax),
    .vop (.vmovq .xmm11 .rcx), .zop (.vpbroadcastq .xmm11 .xmm11)]

/-- Column `j`'s word of the entry, to `en + 8 j`. -/
def selCol (en j : Nat) : List Instr :=
  [.e5Load (.lo .xmm0) (at_ .rdx (256 * j)), .e5Load (.lo .xmm1) (at_ .rdx (256 * j + 64)),
    .e5Load (.lo .xmm2) (at_ .rdx (256 * j + 128)), .e5Load (.lo .xmm3) (at_ .rdx (256 * j + 192)),
    .zop (.vpermt2d .xmm0 .xmm10 .xmm1), .zop (.vpermt2d .xmm2 .xmm10 .xmm3),
    .e5op (.vpternlogq (.lo .xmm0) (.lo .xmm2) (.lo .xmm11) 216), .evStore (at_ .rdi (en + 8 * j)) (.lo .xmm0)]

/-- The entry `r8 mod 32` of the table at `rdx` to the 12 words at `en` (and 24 bytes after them). -/
def selK (en : Nat) : List Instr := selIdx ++ (List.range 12).flatMap (selCol en) ++ [.vop .vzeroupper]

end VG.Impl.Fe48.X86_64.P384.SelKfrt
