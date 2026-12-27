module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Impl.Zeroize.X86_64
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Dot
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.AddSub
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.T0
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Round
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.RowPack
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask4
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask8
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded

/-!
# ML-DSA on x86-64: implementations of the polynomial arithmetic

Key generation, signing and verification call the polynomial arithmetic of
one implementation, a `Backend`: the code of `vg_mldsa_ntt`, `vg_mldsa_ntt_from`,
`vg_mldsa_inv_ntt`, `vg_mldsa_sub` and `vg_mldsa_add_windows`, of `vg_mldsa_high_pack`, `vg_mldsa_low_bits`,
`vg_mldsa_norm_lt`, `vg_mldsa_hint_t0`, `vg_mldsa_use_hint_pack` and `vg_mldsa_row_pack`, of `vg_mldsa_bit_unpack`,
`vg_mldsa_unpack_t1` and `vg_mldsa_bit_pack`, of `vg_mldsa_rej_bounded_poly`, and of
`vg_mldsa_rej_ntt_poly8` and `vg_mldsa_expand_mask_poly4` (which sample eight and four polynomials at once) and
`vg_mldsa_bounded_streams` (which may start the hashes of four or eight), whose names end with `sfx` (e.g.
`_avx2`; nothing for the SSE2 code, `sse2`). Each is a variant of the
interface `MlDsaArith` on x86-64 (`Variants/MlDsaArith/X86_64/`), and the
functions that call them are emitted once for each
(`Generic/MlDsaArith/X86_64/`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64

/-- An implementation of the polynomial arithmetic. -/
structure Backend where
  ntt : Prog isa
  invNtt : Prog isa
  sub : Prog isa
  highPack : Prog isa
  lowBits : Prog isa
  normLt : Prog isa
  hintT0 : Prog isa
  useHintPack : Prog isa
  rej8 : Prog isa
  expandMask4 : Prog isa
  streams : Prog isa
  /-- What the names of its functions, and of those calling them, end with. -/
  sfx : String
  /-- Whether products and the inverse transform use Montgomery scaling. -/
  montgomery : Bool := false
  /-- `vg_mldsa_dot4` to `8`: a row's sum of products. Key generation and signing use `4`, `5` and `7`, verification `5`, `6` and `8`. -/
  dot4 : Prog isa
  dot5 : Prog isa
  dot6 : Prog isa
  dot7 : Prog isa
  dot8 : Prog isa
  /-- `vg_mldsa_add_windows`: a sum with the challenge times a small polynomial. -/
  addWin : Prog isa
  bitUnpack : Prog isa
  unpackT1 : Prog isa
  /-- `vg_mldsa_row_pack`: a row's `t₁` and `t₀`, packed, in key generation. -/
  rowPack : Prog isa
  bitPack : Prog isa
  rejBounded : Prog isa
  /-- What the names of its functions but those that hash several messages at once (`rej8`,
  `expandMask4`, `streams`) end with: `sfx` but for an implementation that shares another's functions, under that other's names. -/
  asfx : String
  /-- What the names of `vg_mldsa_ntt`, `vg_mldsa_ntt_from`, `vg_mldsa_inv_ntt`, `vg_mldsa_add_windows`, `vg_mldsa_dot4` to `8`,
  `vg_mldsa_sub`, `vg_mldsa_high_pack`, `vg_mldsa_low_bits`, `vg_mldsa_norm_lt`, `vg_mldsa_hint_t0`, `vg_mldsa_use_hint_pack`,
  `vg_mldsa_small_table2` and `4`, `vg_mldsa_bit_unpack` and `vg_mldsa_unpack_t1` end with: `asfx`, but for an implementation that shares the other functions of `asfx` and not these. -/
  nsfx : String
  /-- What the name of `vg_mldsa_rej_bounded_poly` ends with: `asfx`, but for an implementation that has one of its own. -/
  bsfx : String
  /-- `vg_mldsa_expand_mask_poly8`: eight polynomials of `ExpandMask` (named with `sfx`). -/
  expandMask8 : Prog isa
  /-- `vg_mldsa_masks_ahead4`, `5` or `7`, for `ℓ` masks, if signing with `ℓ` polynomials of `y` calls it (named with `sfx`). -/
  ahead : Nat → Option (Prog isa) := fun _ => none
  /-- `vg_mldsa_rej_ntt_poly7_absorb`: seven polynomials of the matrix, and blocks absorbed into a hash (named with `sfx`). -/
  rej7 : Prog isa
  /-- `vg_mldsa_rej_ntt_poly3_absorb`: the same for three polynomials. -/
  rej3 : Prog isa
  /-- `vg_mldsa_small_table2` and `4` (named with `nsfx`). -/
  smallTable : Nat → Prog isa
  /-- What they write. -/
  tables : Small.TableForm := .byte
  /-- `vg_mldsa_windows`, named as `tables` says. -/
  windows : Prog isa := Small.windows
  /-- `vg_mldsa_ntt_from`: `ntt` of a polynomial at another address (named with `nsfx`). -/
  nttFrom : Prog isa
  /-- Whether `ahead 5` also starts the sampling of the challenge, whose Keccak state it leaves where
  `vg_mldsa_ball_of_state` finds it (`Sign.ballW`). -/
  ballState : Bool := false
  /-- The wipe of the working space that signing calls (`Sign.Prims.zero`): the
  one for CPUs with AVX, which store 32 bytes at a time, where the code needs AVX. -/
  zero : Zeroize.X86_64.Form := .scalar

/-- The SSE2 code. -/
def Backend.sse2 : Backend :=
  ⟨Arith.ntt, Arith.nttInv, Arith.sub, Round.W1.highPack false,
    Round.lowBits, Round.normLt, T0.hintT0 .sse, Round.W1.useHintPack false, Sample.Rej8.rej8 none,
    Sample.Mask4.expandMask4, Sample.Streams.streamsNone, "", false, dotSse2 4, dotSse2 5, dotSse2 6, dotSse2 7, dotSse2 8,
    Small.addWindows false, Pack.bitUnpack, Pack.unpackT1, Round.RowPack.rowPack false, Pack.bitPack,
    Sample.rejBoundedShort, "", "", "", Sample.Mask8.expandMask8 none, fun _ => none, Sample.Rej8.rejh none .eight,
    Sample.Rej8.rejh none .four, Small.smallTable, .byte, Small.windows,
    fromCopy "vg_mldsa_ntt" Arith.ntt, false, .scalar⟩

/-- `vg_mldsa_dot{c}`, for `c` of 4, 5 and 7. -/
abbrev Backend.dot (B : Backend) (c : Nat) : Prog isa :=
  if c = 4 then B.dot4 else if c = 5 then B.dot5 else B.dot7

/-- `vg_mldsa_dot{c}`, for `c` of 5, 6 and 8. -/
abbrev Backend.dotV (B : Backend) (c : Nat) : Prog isa :=
  if c = 5 then B.dot5 else if c = 6 then B.dot6 else B.dot8

/-- Every function empty, which the proofs that the functions calling a
backend never write `rsp` (and load MXCSR only to restore it) evaluate in
its place. -/
def Backend.empty : Backend :=
  ⟨.block [], .block [], .block [], .block [], .block [], .block [], .block [],
    .block [], .block [], .block [], .block [], "", false, .block [], .block [], .block [], .block [], .block [], .block [],
    .block [], .block [], .block [], .block [], .block [], "", "", "", .block [], fun _ => none, .block [], .block [], fun _ => .block [], .byte, .block [], .block [], false, .scalar⟩

end VG.Impl.MlDsa.X86_64.Arith
