module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Impl.RsaPkcs1Enc.Arm.Decrypt
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Entry
public import VerifiedGarbage.Spec.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Mem
import VerifiedGarbage.Proof.Framework.Offset

/-!
# RSAES-PKCS1-v1_5 decryption on ARMv7: where everything is

`EP`: what two runs share (the frame's base `B`, the pointers, the lengths,
and the public key's bytes `nB` and `eB`), and its layout (`EP.lay`,
`Proof/RsaPkcs1Sig/Arm/Lay.lean`), with the 3488 bytes below the frame that
the private-key operation uses. `In P σ`: the state `σ` the body starts
from; `S P σ s`: a state of the body. The shared contract, with the stack of
the frames and of the calls, gives `In (ep s) (entered frameBytes s)`
(`in_of_pre`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.Arm.Dec

open VG VG.Arm VG.Impl.RsaPkcs1Enc.Arm.Decrypt VG.Proof.RsaPkcs1Sig.Arm

/-- What two runs share. -/
structure EP where
  B : BitVec 32
  out : BitVec 32
  ml : BitVec 32
  n : BitVec 32
  e : BitVec 32
  d : BitVec 32
  inp : BitVec 32
  p : BitVec 32
  q : BitVec 32
  dp : BitVec 32
  dq : BitVec 32
  qinv : BitVec 32
  scr : BitVec 32
  K : Nat
  el : Nat
  dl : Nat
  pl : Nat
  ql : Nat
  sl : Nat
  nB : List Byte
  eB : List Byte
  /-- `vg_rsa_pkcs1_decrypt_precomputed_body`, given the key's precomputed values
  `pre` (`prl` words), of which it may leak `preL`. -/
  pc : Bool
  pre : BitVec 32
  prl : Nat
  preL : List Nat

namespace EP

variable (P : EP)

abbrev OUT : Region := ⟨State.addr P.out, P.K⟩
abbrev ML : Region := ⟨State.addr P.ml, 8⟩
abbrev N : Region := ⟨State.addr P.n, P.K⟩
abbrev E : Region := ⟨State.addr P.e, P.el⟩
abbrev D : Region := ⟨State.addr P.d, P.dl⟩
abbrev INP : Region := ⟨State.addr P.inp, P.K⟩
abbrev PP : Region := ⟨State.addr P.p, P.pl⟩
abbrev QQ : Region := ⟨State.addr P.q, P.ql⟩
abbrev DP : Region := ⟨State.addr P.dp, P.pl⟩
abbrev DQ : Region := ⟨State.addr P.dq, P.ql⟩
abbrev QI : Region := ⟨State.addr P.qinv, P.pl⟩
abbrev SCR : Region := ⟨State.addr P.scr, P.sl * 8⟩
abbrev PRE : Region := ⟨State.addr P.pre, P.prl * 8⟩

/-- The arguments, in order. -/
abbrev argv : List (BitVec 32) :=
  [P.out, BitVec.ofNat 32 P.K, P.ml, P.n, BitVec.ofNat 32 P.K, P.e, BitVec.ofNat 32 P.el, P.d,
    BitVec.ofNat 32 P.dl, P.inp, BitVec.ofNat 32 P.K, P.p, BitVec.ofNat 32 P.pl, P.q, BitVec.ofNat 32 P.ql,
    P.dp, BitVec.ofNat 32 P.pl, P.dq, BitVec.ofNat 32 P.ql, P.qinv, BitVec.ofNat 32 P.pl, P.scr,
    BitVec.ofNat 32 P.sl] ++ if P.pc then [P.pre, BitVec.ofNat 32 P.prl] else []

/-- The buffers it reads. -/
abbrev ro : List Region :=
  [P.N, P.E, P.D, P.INP, P.PP, P.QQ, P.DP, P.DQ, P.QI] ++ if P.pc then [P.PRE] else []

abbrev lay : Lay where
  B := P.B
  F := frameBytes
  A := if P.pc then 84 else 76
  argv := P.argv
  ro := P.ro
  rw := [P.OUT, P.ML, P.SCR]
  C := 3488

theorem lt_lay {d : Nat} (h : d < frameBytes + 56 + 76) : d < P.lay.F + 56 + P.lay.A := by
  show d < frameBytes + 56 + (if P.pc then 84 else 76); split <;> omega_using [h]

end EP

/-- The state the body starts from. -/
structure In (P : EP) (σ : State) : Prop where
  ok : P.lay.Ok σ
  kv : Spec.Rsa.lenValid P.K
  el1 : 1 ≤ P.el
  elK : P.el ≤ P.K
  dl1 : 1 ≤ P.dl
  dlK : P.dl ≤ P.K
  pl1 : 1 ≤ P.pl
  plK : P.pl < P.K
  ql1 : 1 ≤ P.ql
  qlK : P.ql < P.K
  slK : Spec.Rsa.scratchWords P.K ≤ P.sl
  nB : Spec.Rsa.bytesAt σ.mem (State.addr P.n) P.K = P.nB
  eB : Spec.Rsa.bytesAt σ.mem (State.addr P.e) P.el = P.eB
  prl : P.pc → P.prl = Spec.Rsa.privatePrecomputedWords P.K P.pl P.ql
  pre : P.pc → Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt σ.mem (State.addr P.n) P.K)
    (Spec.Rsa.bytesAt σ.mem (State.addr P.p) P.pl) (Spec.Rsa.bytesAt σ.mem (State.addr P.q) P.ql) =
      some (Spec.Rsa.wordsAt σ.mem (State.addr P.pre) P.prl)
  preL : P.pc → Spec.Rsa.privatePrecomputedLeak σ.mem (State.addr P.pre) P.K = P.preL

/-- A state of the body. -/
abbrev S (P : EP) (σ s : State) : Prop := In P σ ∧ P.lay.St σ s

namespace In

variable {P : EP} {σ : State} (h : In P σ)
include h

theorem k64 : 64 ≤ P.K := h.kv.1
theorem k1024 : P.K ≤ 1024 := h.kv.2

end In

/-! ## The entry -/

/-- The stack the function uses: the push, the inner frame and the calls'. -/
abbrev stackBytes : Nat := 56 + frameBytes + 3488

/-- The shared contract, with that stack. -/
abbrev spec : Contract isa := Proof.RsaPkcs1Enc.decryptContract abi stackBytes

/-- The public parameters of an entry state (with `pc`, of
`vg_rsa_pkcs1_decrypt_precomputed_body`). -/
def ep (s : State) (pc : Bool := false) : EP where
  B := s.sp - BitVec.ofNat 32 56 - BitVec.ofNat 32 frameBytes
  out := s.gpr .r0
  ml := s.gpr .r2
  n := s.gpr .r3
  e := stackArg s 1
  d := stackArg s 3
  inp := stackArg s 5
  p := stackArg s 7
  q := stackArg s 9
  dp := stackArg s 11
  dq := stackArg s 13
  qinv := stackArg s 15
  scr := stackArg s 17
  K := (stackArg s 0).toNat
  el := (stackArg s 2).toNat
  dl := (stackArg s 4).toNat
  pl := (stackArg s 8).toNat
  ql := (stackArg s 10).toNat
  sl := (stackArg s 18).toNat
  nB := Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r3)) (stackArg s 0).toNat
  eB := Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 1)) (stackArg s 2).toNat
  pc := pc
  pre := if pc then stackArg s 19 else 0
  prl := if pc then (stackArg s 20).toNat else 0
  preL := if pc then Spec.Rsa.privatePrecomputedLeak s.mem (State.addr (stackArg s 19)) (stackArg s 0).toNat else []

end VG.Proof.RsaPkcs1Enc.Arm.Dec
