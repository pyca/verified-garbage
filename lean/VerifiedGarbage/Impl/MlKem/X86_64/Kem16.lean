module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kpke16
public import VerifiedGarbage.Impl.MlKem.X86_64.KeyGen
public import VerifiedGarbage.Impl.MlKem.X86_64.Decaps
public import VerifiedGarbage.Impl.MlKem.X86_64.Frag16
public import VerifiedGarbage.Impl.MlKem.X86_64.EncapsH

/-!
# ML-KEM on x86-64: the layout of the top-level functions with 16-bit polynomials

With AVX2, key generation, encapsulation and decapsulation keep their
polynomials as `u16`s and run K-PKE in one call (`Kpke16.lean`). They keep
the layout of the first 2048 bytes of `scratch` (`Frag.lean`), and beyond
it (`Kem16`): the `k²` polynomials of `Â` from `oA` (512 bytes each), those
sampled with `SamplePolyCBD` (`s ‖ e`, or `y ‖ e₁ ‖ e₂`) from `oR`, and the
working space of the K-PKE function from `oZ`. While `Â` and the others are
sampled, the same bytes from `oZ` hold the working space of the samplers and
of `prfs` (from `oW`) and the outputs of `PRF₂` (from `oPR`).
Decapsulation's re-encryption writes `c'` to the working space of the
primitives (`oCT16`), which these functions do not call.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- Where the top-level functions with 16-bit polynomials keep them. -/
structure Kem16 where
  L : Kem
  oA : Nat
  oR : Nat
  oZ : Nat
  oW : Nat
  oPR : Nat
  /-- `c'` of decapsulation's re-encryption: after the K-PKE functions'
  working space. -/
  oCT16 : Nat
  /-- `ŝ` and `ê` of key generation a row at a time (`KeyGenH16.lean`), 1024
  bytes for each polynomial. -/
  oSH : Nat
  oEH : Nat

namespace Top16

variable (K : Kem16)

/-- Entry `e` of `Â`. -/
abbrev aP (e : Nat) : Ptr := sc (K.oA + 512 * e)
/-- `PRF₂(σ, N)`, and polynomial `N` of `s ‖ e` (or `y ‖ e₁ ‖ e₂`). -/
abbrev prfO (N : Nat) : Ptr := sc (K.oPR + 128 * N)
abbrev rP (N : Nat) : Ptr := sc (K.oR + 512 * N)

/-- The `k²` entries of `Â`, with the samplers `p` (an implementation's `Callee4.s16`),
or, if there are 16 and `s8`, eight at a time. -/
def mat (s8 : Bool) (p : String × Prog isa) (c : Bool := false) : Prog isa :=
  if K.L.k = 4 ∧ s8 = true then .seq (oct16 4 0 (sc K.oA) K.oW c) (oct16 4 8 (sc (K.oA + 4096)) K.oW c)
  else samples16 p K.L.k K.oA (sc K.oW)

/-- `SamplePolyCBD₂(PRF₂(σ, N))` to polynomial `N`. -/
def cbdN (A : Arith) (N : Nat) : Prog isa := cbd2_16At A (prfO K N) (rP K N)

/-- The `n` outputs of `PRF₂` and the polynomials sampled from them. -/
def noise (c : Callee4) (n : Nat) : Prog isa :=
  .seq (c.prfs 0 n K.oPR (K.oW / 32)) (seqR (cbdN K c.arith) 0 n)

/-- `ŝ`, `t̂` encoded to the keys, and the keys' last pieces, hashing with the permutation `kc`. -/
def kgTail (M : KMul) (kc : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa :=
  .seq (K.L.kpkeKgAt M (.r12, 0) (.r13, 0) (sc K.oA) (sc K.oR) (sc K.oZ)) (KeyGen.fin K.L kc)

/-- Key generation after `Â`, if every `SampleNTT` succeeded. -/
def kgRest (c : Callee4) : Prog isa := .seq (noise K c (2 * K.L.k)) (kgTail K c.mul c.keccak)

/-- `ρ` to `SB`, from the key at `E`, and `Â`. -/
def encMat (s8 : Bool) (p : String × Prog isa) (E : Ptr) (c : Bool := false) : Prog isa :=
  .seq (copy (sc oSB) (E.1, E.2 + 384 * K.L.k) 32) (mat K s8 p c)

/-- K-PKE.Encrypt after `Â`, of the key at `E` and the message at `M`, to `Cp`. -/
def encRest (c : Callee4) (E Cp : Ptr) : Prog isa :=
  .seq (noise K c (2 * K.L.k + 1)) (K.L.kpkeEncAt c.mul Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ))

/-- K-PKE.Encrypt after `Â`, of the key at `E` and the message at `M`, to
`Cp`, with `Â` at `Ap`. -/
def encRestA (c : Callee4) (E Cp Ap : Ptr) : Prog isa :=
  .seq (noise K c (2 * K.L.k + 1)) (K.L.kpkeEncAt c.mul Cp Ap E (sc K.oR) (sc oM) (sc K.oZ))

/-- K-PKE.Encrypt of the key at `E` and the message at `M`, with the randomness at `G + 32`, to `Cp`. -/
def encrypt (c : Callee4) (p : String × Prog isa) (E Cp : Ptr) : Prog isa :=
  .seq (encMat K c.s8 p E c.cmp) (ifOk (encRest K c E Cp))

end Top16

open KeyGen Top16 in
/-- The key generation of the parameter set of `K`, with 16-bit polynomials,
with the samplers `p` and the rest of the implementation `c`: `Â`, then
`rest` where every `SampleNTT` succeeded. -/
def kemKeyGen16With (K : Kem16) (c : Callee4) (p : String × Prog isa) (rest : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (gRho K.L c.keccak) (.seq (mat K c.s8 p c.cmp) (.seq (ifOk rest) (.block topEpi))))

/-- `kemKeyGen16With`, with key generation after `Â` (`kgRest`). -/
abbrev kemKeyGen16 (K : Kem16) (c : Callee4) (p : String × Prog isa) : Prog isa :=
  kemKeyGen16With K c p (Top16.kgRest K c)

open EncapsH in
/-- The encapsulation of the parameter set of `K` with `H(ek)` given, with
16-bit polynomials, with the samplers `p` and the rest of the implementation
`c`: the ciphertext straight to `ct`. -/
def kemEncapsH16 (K : Kem16) (c : Callee4) (p : String × Prog isa) : Prog isa :=
  .seq (.block pro) (.seq hCopy (.seq (mCopy .rdx) (.seq (hashes c.keccak) (.seq (Top16.encrypt K c p (.r14, 0) (.r13, 0))
    (.seq (copy (.r12, 0) (sc oG) 32) (.block topEpi))))))

open Decaps in
/-- The decapsulation of the parameter set of `K`, with 16-bit polynomials,
with `Â` given after the key in `dk`, as 16-bit polynomials from
`dk + dkLen` (`Spec.MlKem.matrixBytes`): `m'`, `G(m' ‖ h)` and `J(z ‖ c)`,
the re-encryption with that `Â`, writing `c'` to `oCT16`, and the choice of
the key. -/
def kemDecapsMat (K : Kem16) (c : Callee4) : Prog isa :=
  .seq (.block pro) (.seq (K.L.kpkeDecAt c.mul (sc oM) (.r13, 0) (.r14, 0) (sc K.oZ)) (.seq (hashesWith K.L c.keccak)
    (.seq (Top16.encRestA K c (.r13, 384 * K.L.k) (sc K.oCT16) (.r13, K.L.dkLen))
      (.seq (selectAt K.oCT16 K.L.ctLen) (.block topEpi)))))

/-! ## The top-level functions of each implementation

An implementation of `vg_mlkem_sample_ntt4` with a 16-bit one (`Callee4.s16`,
with AVX2) runs the top-level functions with 16-bit polynomials; the
baseline, those with polynomials of `u32`s. -/

def kemKeyGenSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16 with
  | some p => kemKeyGen16 K c p
  | none => kemKeyGen K.L c

def kemEncapsHSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16 with
  | some p => kemEncapsH16 K c p
  | none => kemEncapsH K.L c


/-- ML-KEM-768's layout: `Â` 4608 bytes from 2048, the others (at most
3584 bytes) from 6656, the K-PKE functions' working space (9216 bytes) from
10240, `c'` from 19456, and `ŝ` and `ê` from 18432. -/
def kem768w : Kem16 where
  L := kem768
  oA := 2048
  oR := 6656
  oZ := 10240
  oW := 10240
  oPR := 18432
  oCT16 := 19456
  oSH := 18432
  oEH := 21504

end VG.Impl.MlKem.X86_64
