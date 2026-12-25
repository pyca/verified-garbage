module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16

/-!
# ML-KEM on x86-64: decapsulation with the matrix given, its hashes side by side

Decapsulation computes `G(m' ‖ h)` (one permutation), then the `2k + 1`
outputs of `PRF₂` from it, and `J(z ‖ c)` (9 permutations for ML-KEM-768 and
12 for ML-KEM-1024), whose blocks depend on none of the others.
`kemDecapsMatL` computes `J`'s first blocks in lanes of the permutations the
others need:

* `jg` (`vg_mlkem_jg_avx512`, `vg_mlkem_jg_avx2`): `G(m' ‖ h)` and the first
  block of `J`, `z` and the first 104 bytes of `c`, in two lanes of
  `X4.permute4`;
* with AVX-512, `prf7j` (`vg_mlkem_prf7j_avx512`): `PRF₂(r', N)` for up to
  seven `N`, as `prf8` computes them, and the next block of `J` in the eighth
  lane of `X4R.permute8R`, called once for ML-KEM-768 and twice for
  ML-KEM-1024;
* with AVX2, `prf3j` (`vg_mlkem_prf3j_avx2`): `PRF₂(r', N)` for up to three
  `N`, and the next block of `J` in the fourth lane of `X4.permute4M`, called
  three times;
* `J`'s other blocks, one at a time.

`J`'s state is at `scratch`, where the sponge functions keep theirs.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

namespace Lanes

open VG.Impl.Sha3.X86_64.X4 (vb st)

/-! ## `G` and `J`'s first block

`jg(w = rdi, m' = rsi, hz = rdx, c = rcx, g = r8, j = r9)`: `G(m' ‖ h)` (64
bytes) to `g`, and `J`'s state after `z` and the first 104 bytes of `c` to
`j`, with `h ‖ z` at `hz`. The 1600 bytes at `w` are working space: four
states, of which two are used, and the second buffer of the permutation. -/

/-- The word at `p` to lane `j` of state `k` of the four at `rdi`. -/
def word (p : Ptr) (j k : Nat) : List Instr := [.mov .rax (.mem (at_ p.1 p.2)), .store (at_ .rdi (32 * j + 8 * k)) .rax]

/-- Every lane of the four states zero. -/
def zero4 : List Instr := vb .vpxor .xmm0 .xmm0 .xmm0 :: (List.range 25).flatMap fun i => [st .rdi i .xmm0]

/-- Every lane of the four states zero, and the last words of the two
padded blocks that do not come from the inputs: `G`'s with its suffix and the
last bit of the block of 72 bytes. -/
def jgZero : List Instr := zero4 ++ [.movImm64 .rax 0x8000000000000006#64, .store (at_ .rdi 256) .rax]

/-- `m' ‖ h` to the first state, and `z ‖ c[0 : 104]` to the second. -/
def jgFill : List Instr :=
  ((List.range 4).flatMap fun i => word (.rsi, 8 * i) i 0) ++ ((List.range 4).flatMap fun i => word (.rdx, 8 * i) (4 + i) 0) ++
    ((List.range 4).flatMap fun i => word (.rdx, 32 + 8 * i) i 1) ++ (List.range 13).flatMap fun i => word (.rcx, 8 * i) (4 + i) 1

/-- Lane `j` of state `k` of the four at `rdi` to `p`. -/
def unword (p : Ptr) (j k : Nat) : List Instr := [.mov .rax (.mem (at_ .rdi (32 * j + 8 * k))), .store (at_ p.1 p.2) .rax]

/-- The first 64 bytes of the first state to `r8`, and the second to `r9`. -/
def jgOut : List Instr :=
  ((List.range 8).flatMap fun i => unword (.r8, 8 * i) i 0) ++ (List.range 25).flatMap fun i => unword (.r9, 8 * i) i 1

/-- The second buffer of the permutation, after the states: `X4.permute4M` uses it. -/
def jgArgs : List Instr := [.mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800)]

/-- `vg_mlkem_jg_avx512`, with the states permuted by `perm`: see above. -/
def jgWith (perm : Prog isa) : Prog isa :=
  .seq (.block (jgZero ++ (jgFill ++ jgArgs))) (.seq perm
    (.block (jgOut ++ [.vop .vzeroupper])))

/-- `vg_mlkem_jg_avx512`, or `vg_mlkem_jg_avx2` without `fast`. -/
def jg (fast : Bool) : Prog isa := jgWith (Impl.Sha3.X86_64.X4.permute4C fast)

/-- `jg` with the permutation inlined, which its proofs are about. -/
def jgI (fast : Bool) : Prog isa := jgWith (Impl.Sha3.X86_64.X4.permute4 fast)

/-! ## `PRF₂` and another block of `J`

`prf7j(w = rdi, σ = rsi, n = rdx, out = r8, v = r9, c = rcx, j = rax)`: as
`prf8` for `n ≤ 7` outputs, and `J`'s state at `j`, kept in `r11`, with the 136 bytes at `c` absorbed. -/

/-- Lane `i` of the state whose lanes are at `rdi + o + 32 i`: `J`'s, with the word of `c` if it is in the block. -/
def laneAt (o i : Nat) : List Instr :=
  .mov .rax (.mem (at_ .r11 (8 * i))) :: (if i < 17 then [.alu .xor .rax (.mem (at_ .rcx (8 * i)))] else []) ++
    [.store (at_ .rdi (o + 32 * i)) .rax]

/-- Lane `i` of the last of eight states. -/
abbrev lane (i : Nat) : List Instr := laneAt 824 i

/-- The last state to `r11`: `rcx` is as `args` set it, since the permutation keeps it. -/
def back : List Instr :=
  .alu .sub .rcx (.imm 1544) :: (List.range 25).flatMap fun i =>
    [.mov .rax (.mem (at_ .rcx (32 * i))), .store (at_ .r11 (8 * i)) .rax]

open Prf8 in
/-- `vg_mlkem_prf7j_avx512`, with the states permuted by `perm`: see above. -/
def prf7jWith (perm : Prog isa) : Prog isa :=
  .seq (.block (.mov .r11 (.reg .rax) :: (fill ++ ((List.range 25).flatMap lane ++ args)))) (.seq perm
    (.seq (.loop (.block (out ++ next)) .ne) (.block (back ++ [.vop .vzeroupper]))))

/-- `vg_mlkem_prf7j_avx512`. -/
def prf7j : Prog isa := prf7jWith Impl.Sha3.X86_64.X4.permute8C

/-- `prf7j` with the permutation inlined, which its proofs are about. -/
def prf7jI : Prog isa := prf7jWith Impl.Sha3.X86_64.X4R.permute8R

/-! ## Up to three outputs of `PRF₂` and another block of `J`, with AVX2

`prf3j`: as `prf7j` for `n ≤ 3` outputs, in the four states of `X4.permute4M`. -/

/-- `rax` in lane `j` of every state. -/
def lane4 (j : Nat) : List Instr := Prf8.spread ++ [st .rdi j .xmm0]

/-- The padded blocks of `σ ‖ N`, `σ ‖ N + 1` and `σ ‖ N + 2`, as `Prf8.fill` has them, and what
`laneAt 24` writes over in the last state. -/
def fill3 : List Instr :=
  zero4 ++ (((List.range 4).flatMap fun j => .mov .rax (.mem (at_ .rsi (8 * j))) :: lane4 j) ++
    (.movImm64 .rax 0x8000000000000000#64 :: (lane4 16 ++
      (.mov .rax (.reg .r9) :: (List.range 3).flatMap fun k => [.store (at_ .rdi (128 + 8 * k)) .rax, .alu .add .rax (.imm 1)]))))

/-- The next state and output. -/
def next3 : List Instr := [.alu .add .rdi (.imm 8), .alu .add .r8 (.imm 128), .alu .sub .r10 (.imm 1)]

/-- The last state to `r11`: `rcx` is its place in the working space. -/
def back3 : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rcx (32 * i))), .store (at_ .r11 (8 * i)) .rax]

/-- The arguments of the permutation, `n` in `r10`, and the last state's place in `rcx`. -/
def args3 : List Instr := jgArgs ++ [.mov .r10 (.reg .rdx), .mov .rcx (.reg .rdi), .alu .add .rcx (.imm 24)]

/-- `vg_mlkem_prf3j_avx2`, with the states permuted by `perm`: see above. -/
def prf3jWith (perm : Prog isa) : Prog isa :=
  .seq (.block (.mov .r11 (.reg .rax) :: (fill3 ++ ((List.range 25).flatMap (laneAt 24) ++ args3)))) (.seq perm
    (.seq (.loop (.block (Prf8.out ++ next3)) .ne) (.block (back3 ++ [.vop .vzeroupper]))))

/-- `vg_mlkem_prf3j_avx2`. -/
def prf3j : Prog isa := prf3jWith Impl.Sha3.X86_64.X4.permute4C

/-- `prf3j` with the permutation inlined, which its proofs are about. -/
def prf3jI : Prog isa := prf3jWith Impl.Sha3.X86_64.X4.permute4

/-! ## The callers -/

variable (K : Kem16)

/-- `jg`, of `m'`, the key at `r13` and the ciphertext at `r14`, with the working space at `scratch + w`. -/
def jgAt (fast : Bool) (w : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc w) ++ lea .rsi (sc oM) ++ lea .rdx (.r13, 768 * K.L.k + 32) ++ lea .rcx (.r14, 0) ++
    lea .r8 (sc oG) ++ lea .r9 (sc 0))) (.call (bif fast then "vg_mlkem_jg_avx512" else "vg_mlkem_jg_avx2") (jg fast))

/-- `prf7j`, or without `fast` `prf3j`: `PRF₂(r', N + i)` for `i < n` to `scratch + o + 128 i`, and the 136 bytes at `c + a` to `J`'s state. -/
def prfjAt (fast : Bool) (N n o w a : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc w) ++ lea .rsi sigP ++ lea .r8 (sc o) ++ lea .rcx (.r14, a) ++ lea .rax (sc 0) ++
    ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N)))] : List Instr)))
    (.call (bif fast then "vg_mlkem_prf7j_avx512" else "vg_mlkem_prf3j_avx2") (bif fast then prf7j else prf3j))

/-- `J`'s other blocks, from the byte `a` of `c`, its padding and its 32 bytes to `KB`. -/
def jRest (a : Nat) (c : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa :=
  .seq (absAllWith c 136 [((.r14, a), K.L.ctLen - a)] 0) (.seq (kpadWith c 136 ((32 + K.L.ctLen) % 136) 0x1f)
    (ksqzWith c 136 (sc oKB) 32))

/-- `G(m' ‖ h)`, the `2k + 1` outputs of `PRF₂` and `J(z ‖ c)`, with AVX-512 (`fast`) or AVX2. -/
def hashes (fast : Bool) (c : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa :=
  .seq (jgAt K fast K.oW) (bif fast then
    .seq (prfjAt true 0 7 K.oPR K.oW 104)
      (if 2 * K.L.k + 1 = 7 then jRest K 240 c
      else .seq (prfjAt true 7 (2 * K.L.k + 1 - 7) (K.oPR + 128 * 7) K.oW 240) (jRest K 376 c))
  else .seq (prfjAt false 0 3 K.oPR K.oW 104) (.seq (prfjAt false 3 3 (K.oPR + 128 * 3) K.oW 240)
    (.seq (prfjAt false 6 (2 * K.L.k + 1 - 6) (K.oPR + 128 * 6) K.oW 376) (jRest K 512 c))))

end Lanes

open Decaps in
/-- The decapsulation of the parameter set of `K`, with 16-bit polynomials,
with `Â` given after the key in `dk`, as 16-bit polynomials from
`dk + dkLen` (`Spec.MlKem.matrixBytes`): `m'`, `G(m' ‖ h)`, the outputs of
`PRF₂` and `J(z ‖ c)`, side by side (`Lanes.hashes`), the re-encryption with
that `Â`, writing `c'` to `oCT16`, and the choice of the key. -/
def kemDecapsMatL (K : Kem16) (c : Callee4) : Prog isa :=
  .seq (.block pro) (.seq (K.L.kpkeDecAt c.mul (sc oM) (.r13, 0) (.r14, 0) (sc K.oZ))
    (.seq (Lanes.hashes K (decide (c.mul = .avx512)) c.keccak) (.seq (.seq (seqR (Top16.cbdN K c.arith) 0 (2 * K.L.k + 1))
      (K.L.kpkeEncAt c.mul (sc K.oCT16) (.r13, K.L.dkLen) (.r13, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ)))
      (.seq (selectAt K.oCT16 K.L.ctLen) (.block topEpi)))))

end VG.Impl.MlKem.X86_64
