module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16

/-!
# ML-KEM on x86-64 with AVX-512: decapsulation's hashes side by side

Decapsulation with the matrix given (`kemDecapsMat`, `Kem16.lean`) computes
`G(m' ‖ h)` (one permutation), then the `2k + 1` outputs of `PRF₂` from it,
and `J(z ‖ c)` (9 permutations for ML-KEM-768 and 12 for ML-KEM-1024), whose
blocks depend on none of the others. `kemDecapsMatL` computes the same, with
`J`'s first blocks in lanes of the permutations the others need:

* `jg` (`vg_mlkem_jg_avx512`): `G(m' ‖ h)` and the first block of `J`, `z`
  and the first 104 bytes of `c`, in two lanes of `X4R.permute4R`;
* `prf7j` (`vg_mlkem_prf7j_avx512`): `PRF₂(r', N)` for up to seven `N`, as
  `prf8` computes them, and the next block of `J` in the eighth lane of
  `X4R.permute8R`, called once for ML-KEM-768 and twice for ML-KEM-1024;
* `J`'s other blocks, one at a time.

`J`'s state is at `scratch`, where the sponge functions keep theirs.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

namespace Lanes

open VG.Impl.Sha3.X86_64.X4 (vb st rcTable)

/-! ## `G` and `J`'s first block

`jg(w = rdi, m' = rsi, hz = rdx, c = rcx, g = r8, j = r9)`: `G(m' ‖ h)` (64
bytes) to `g`, and `J`'s state after `z` and the first 104 bytes of `c` to
`j`, with `h ‖ z` at `hz`. The 2368 bytes at `w` are working space: four
states, of which two are used, 800 bytes that are not, and the round constants. -/

/-- The word at `p` to lane `j` of state `k` of the four at `rdi`. -/
def word (p : Ptr) (j k : Nat) : List Instr := [.mov .rax (.mem (at_ p.1 p.2)), .store (at_ .rdi (32 * j + 8 * k)) .rax]

/-- Every lane of the four states zero, and the last words of the two
padded blocks that do not come from the inputs: `G`'s with its suffix and the
last bit of the block of 72 bytes. -/
def jgZero : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: ((List.range 25).flatMap fun i => [st .rdi i .xmm0]) ++
    [.movImm64 .rax 0x8000000000000006#64, .store (at_ .rdi 256) .rax]

/-- `m' ‖ h` to the first state, and `z ‖ c[0 : 104]` to the second. -/
def jgFill : List Instr :=
  ((List.range 4).flatMap fun i => word (.rsi, 8 * i) i 0) ++ ((List.range 4).flatMap fun i => word (.rdx, 8 * i) (4 + i) 0) ++
    ((List.range 4).flatMap fun i => word (.rdx, 32 + 8 * i) i 1) ++ (List.range 13).flatMap fun i => word (.rcx, 8 * i) (4 + i) 1

/-- The arguments of the permutation. -/
def jgArgs : List Instr :=
  [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600), .mov .rcx (.reg .rdi), .alu .add .rcx (.imm 2368)]

/-- Lane `j` of state `k` of the four at `rdi` to `p`. -/
def unword (p : Ptr) (j k : Nat) : List Instr := [.mov .rax (.mem (at_ .rdi (32 * j + 8 * k))), .store (at_ p.1 p.2) .rax]

/-- The first 64 bytes of the first state to `r8`, and the second to `r9`. -/
def jgOut : List Instr :=
  ((List.range 8).flatMap fun i => unword (.r8, 8 * i) i 0) ++ (List.range 25).flatMap fun i => unword (.r9, 8 * i) i 1

/-- `vg_mlkem_jg_avx512`, with the states permuted by `perm`: see above. -/
def jgWith (perm : Prog isa) : Prog isa :=
  .seq (.block (rcTable .rdi 50 ++ jgZero ++ jgFill ++ jgArgs)) (.seq perm
    (.block (jgOut ++ [.vop .vzeroupper])))

/-- `vg_mlkem_jg_avx512`. -/
def jg : Prog isa := jgWith (Impl.Sha3.X86_64.X4.permute4C true)

/-- `jg` with the permutation inlined, which its proofs are about. -/
def jgI : Prog isa := jgWith Impl.Sha3.X86_64.X4R.permute4R

/-! ## `PRF₂` and another block of `J`

`prf7j(w = rdi, σ = rsi, n = rdx, out = r8, v = r9, c = rcx, j = rax)`: as
`prf8` for `n ≤ 7` outputs, and `J`'s state at `j`, kept in `r11`, with the 136 bytes at `c` absorbed. -/

/-- Lane `i` of the last state: `J`'s, with the word of `c` if it is in the block. -/
def lane (i : Nat) : List Instr :=
  .mov .rax (.mem (at_ .r11 (8 * i))) :: (if i < 17 then [.alu .xor .rax (.mem (at_ .rcx (8 * i)))] else []) ++
    [.store (at_ .rdi (824 + 32 * i)) .rax]

/-- The last state to `r11`: `rcx` is the end of the working space, as the permutation leaves it. -/
def back : List Instr :=
  .alu .sub .rcx (.imm 1544) :: (List.range 25).flatMap fun i =>
    [.mov .rax (.mem (at_ .rcx (32 * i))), .store (at_ .r11 (8 * i)) .rax]

open Prf8 in
/-- `vg_mlkem_prf7j_avx512`, with the states permuted by `perm`: see above. -/
def prf7jWith (perm : Prog isa) : Prog isa :=
  .seq (.block (.mov .r11 (.reg .rax) :: (rcTable .rdi 50 ++ fill ++ ((List.range 25).flatMap lane ++ args)))) (.seq perm
    (.seq (.loop (.block (out ++ next)) .ne) (.block (back ++ [.vop .vzeroupper]))))

/-- `vg_mlkem_prf7j_avx512`. -/
def prf7j : Prog isa := prf7jWith Impl.Sha3.X86_64.X4.permute8C

/-- `prf7j` with the permutation inlined, which its proofs are about. -/
def prf7jI : Prog isa := prf7jWith Impl.Sha3.X86_64.X4R.permute8R

/-! ## The callers -/

variable (K : Kem16)

/-- `jg`, of `m'`, the key at `r13` and the ciphertext at `r14`, with the working space at `scratch + w`. -/
def jgAt (w : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc w) ++ lea .rsi (sc oM) ++ lea .rdx (.r13, 768 * K.L.k + 32) ++ lea .rcx (.r14, 0) ++
    lea .r8 (sc oG) ++ lea .r9 (sc 0))) (.call "vg_mlkem_jg_avx512" jg)

/-- `prf7j`: `PRF₂(r', N + i)` for `i < n` to `scratch + o + 128 i`, and the 136 bytes at `c + a` to `J`'s state. -/
def prf7jAt (N n o w a : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc w) ++ lea .rsi sigP ++ lea .r8 (sc o) ++ lea .rcx (.r14, a) ++ lea .rax (sc 0) ++
    ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N)))] : List Instr))) (.call "vg_mlkem_prf7j_avx512" prf7j)

/-- `J`'s other blocks, from the byte `a` of `c`, its padding and its 32 bytes to `KB`. -/
def jRest (a : Nat) (c : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa :=
  .seq (absAllWith c 136 [((.r14, a), K.L.ctLen - a)] 0) (.seq (kpadWith c 136 ((32 + K.L.ctLen) % 136) 0x1f)
    (ksqzWith c 136 (sc oKB) 32))

/-- `G(m' ‖ h)`, the `2k + 1` outputs of `PRF₂` and `J(z ‖ c)`. -/
def hashes (c : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa :=
  .seq (jgAt K K.oW) (.seq (prf7jAt 0 7 K.oPR K.oW 104)
    (if 2 * K.L.k + 1 = 7 then jRest K 240 c
    else .seq (prf7jAt 7 (2 * K.L.k + 1 - 7) (K.oPR + 128 * 7) K.oW 240) (jRest K 376 c)))

end Lanes

open Decaps in
/-- `kemDecapsMat`, with its hashes side by side (`Lanes.hashes`). -/
def kemDecapsMatL (K : Kem16) (c : Callee4) : Prog isa :=
  .seq (.block pro) (.seq (K.L.kpkeDecAt c.mul (sc oM) (.r13, 0) (.r14, 0) (sc K.oZ)) (.seq (Lanes.hashes K c.keccak)
    (.seq (.seq (seqR (Top16.cbdN K c.arith) 0 (2 * K.L.k + 1))
      (K.L.kpkeEncAt c.mul (sc K.oCT16) (.r13, K.L.dkLen) (.r13, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ)))
      (.seq (selectAt K.oCT16 K.L.ctLen) (.block topEpi)))))

/-- Decapsulation with the matrix given, of an implementation `c` with 16-bit polynomials: with its hashes side by side with AVX-512. -/
def kemDecapsMatSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.mul with
  | .avx2 => kemDecapsMat K c
  | .avx512 => kemDecapsMatL K c

end VG.Impl.MlKem.X86_64
