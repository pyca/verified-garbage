module
public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.Sha3.X86_64.Stream
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8

/-!
# ML-DSA on x86-64: the primitives key generation calls

`vg_mldsa*_keygen` is a sequence of calls of ML-DSA's polynomial
primitives (`Proof/MlDsa/Contract.lean`) and of the SHA-3 sponge functions. Its
code is written for any implementations of the primitives, given as a
`Prims`: the code of each primitive it calls, which it calls by the name of
the artifact that has that code.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.KeyGen

open VG.X86_64

/-- The code of the primitives key generation calls. -/
structure Prims where
  /-- `vg_mldsa_ntt` -/
  ntt : Prog isa
  /-- `vg_mldsa_rej_bounded_poly` -/
  rejBounded : Prog isa
  /-- `vg_mldsa_row_pack` -/
  rowPack : Prog isa
  /-- `vg_mldsa_bit_pack` -/
  bitPack : Prog isa
  /-- `vg_mldsa_rej_ntt_poly8` -/
  rej8 : Prog isa
  /-- `vg_mldsa_rej_ntt_poly7_absorb` -/
  rej7 : Prog isa
  /-- `vg_mldsa_rej_ntt_poly3_absorb` -/
  rej3 : Prog isa
  /-- `vg_mldsa_bounded_streams` -/
  streams : Prog isa
  /-- `vg_mldsa_dot4`, `5` and `7`: a row's sum of products -/
  dot4 : Prog isa
  dot5 : Prog isa
  dot7 : Prog isa
  /-- `vg_mldsa_inv_ntt`, or `vg_mldsa_montgomery_inv_ntt` -/
  invNtt : Prog isa
  montgomery : Bool := false
  /-- What the names of the polynomial arithmetic's functions end with (`Arith.Backend`). -/
  sfx : String := ""
  /-- What the names of the polynomial arithmetic\'s functions but the samplers end with
  (`Arith.Backend.asfx`). -/
  asfx : String := sfx
  /-- What those that `Arith.Backend.nsfx` lists end with. -/
  nsfx : String := asfx
  /-- What the name of `vg_mldsa_rej_bounded_poly` ends with (`Arith.Backend.bsfx`). -/
  bsfx : String := asfx
  /-- The sponge functions `vg_keccak_absorb_scratch`, `_pad_scratch` and
  `_squeeze_scratch`, over an implementation of Keccak-f[1600], and what
  their names end with. -/
  absorb : Prog isa := Impl.Sha3.X86_64.Stream.absorb
  pad : Prog isa := Impl.Sha3.X86_64.Stream.pad
  squeeze : Prog isa := Impl.Sha3.X86_64.Stream.squeeze
  ksfx : String := ""

/-- `vg_mldsa_dot{c}`, for `c` of 4, 5 and 7. -/
abbrev Prims.dot (P : Prims) (c : Nat) : Prog isa :=
  if c = 4 then P.dot4 else if c = 5 then P.dot5 else P.dot7

/-- The sampler of the polynomials of `N` seeds but the first, which also absorbs blocks. -/
abbrev Prims.rejh (P : Prims) : Sample.Rej8.Count → Prog isa
  | .four => P.rej3
  | .eight => P.rej7

end VG.Impl.MlDsa.X86_64.KeyGen
