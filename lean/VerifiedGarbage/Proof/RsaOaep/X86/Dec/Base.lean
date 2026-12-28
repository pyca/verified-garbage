module

import VerifiedGarbage.Impl.RsaOaep.X86
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Entry
public import VerifiedGarbage.Spec.RsaOaep.Contract
public import VerifiedGarbage.Spec.RsaOaep.MdTables
public import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.RsaPss.X86.Base
import VerifiedGarbage.Proof.RsaPkcs1Sig.BytesAt
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.RsaPss.X86

/-!
# RSAES-OAEP decryption on x86: where everything is

As on ARMv7 (`Proof/RsaOaep/Arm/DecCall.lean`): `EP`, what two runs share
(the frame's base `B`, the pointers, the lengths and the public key's bytes
`nB` and `eB`), and its layout (`EP.lay`), with the 3448 bytes below the
frame that the call of `vg_rsa_private_checked` uses (the streaming
functions' frames use less). `In P σ`: the state `σ` the body starts from
(`in_of_pre`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86.Dec

open VG VG.Impl.RsaPss.X86 VG.Proof.RsaPkcs1Sig.X86 VG.Proof.RsaPss.X86
open VG.X86 hiding frameBytes

/-- What two runs share: the label's hash function's table (`tabL`) and
MGF1's (`tab`) among them, their hash functions' functions at `aiL`, `auL`,
`afL` and `ai`, `au`, `af`, and what each run's entry state holds of them
(`TL`, `T`). -/
structure EP where
  B : BitVec 32
  out : BitVec 32
  ml : BitVec 32
  n : BitVec 32
  e : BitVec 32
  p : BitVec 32
  q : BitVec 32
  dp : BitVec 32
  dq : BitVec 32
  qinv : BitVec 32
  lab : BitVec 32
  ct : BitVec 32
  scr : BitVec 32
  K : Nat
  el : Nat
  pl : Nat
  ql : Nat
  ll : Nat
  scl : Nat
  nB : List Byte
  eB : List Byte
  tab : BitVec 32
  ai : BitVec 32
  au : BitVec 32
  af : BitVec 32
  T : State → Prop
  tabL : BitVec 32
  aiL : BitVec 32
  auL : BitVec 32
  afL : BitVec 32
  TL : State → Prop

namespace EP

variable (P : EP)

abbrev OUT : Region := ⟨P.out.setWidth 64, P.K⟩
abbrev ML : Region := ⟨P.ml.setWidth 64, 8⟩
abbrev N : Region := ⟨P.n.setWidth 64, P.K⟩
abbrev E : Region := ⟨P.e.setWidth 64, P.el⟩
abbrev PP : Region := ⟨P.p.setWidth 64, P.pl⟩
abbrev QQ : Region := ⟨P.q.setWidth 64, P.ql⟩
abbrev DP : Region := ⟨P.dp.setWidth 64, P.pl⟩
abbrev DQ : Region := ⟨P.dq.setWidth 64, P.ql⟩
abbrev QI : Region := ⟨P.qinv.setWidth 64, P.pl⟩
abbrev LAB : Region := ⟨P.lab.setWidth 64, P.ll⟩
abbrev CT : Region := ⟨P.ct.setWidth 64, P.K⟩
abbrev SCR : Region := ⟨P.scr.setWidth 64, P.scl * 8⟩
abbrev TAB : Region := Sig.tableRegion 32 (P.tab.setWidth 64) 11
abbrev TABL : Region := Sig.tableRegion 32 (P.tabL.setWidth 64) 11

/-- The arguments, in order. -/
abbrev argv : List (BitVec 32) :=
  [P.out, BitVec.ofNat 32 P.K, P.ml, P.n, BitVec.ofNat 32 P.K, P.e, BitVec.ofNat 32 P.el, P.p, BitVec.ofNat 32 P.pl,
    P.q, BitVec.ofNat 32 P.ql, P.dp, BitVec.ofNat 32 P.pl, P.dq, BitVec.ofNat 32 P.ql, P.qinv,
    BitVec.ofNat 32 P.pl, P.lab, BitVec.ofNat 32 P.ll, P.ct, BitVec.ofNat 32 P.K, P.scr, BitVec.ofNat 32 P.scl,
    P.tabL, P.tab]

abbrev ro : List Region := [P.N, P.E, P.PP, P.QQ, P.DP, P.DQ, P.QI, P.LAB, P.CT, P.TABL, P.TAB]
abbrev rw : List Region := [P.OUT, P.ML, P.SCR]

abbrev lay : Lay where
  B := P.B
  F := frameBytes
  argv := P.argv
  ro := P.ro
  rw := P.rw
  C := 3448

end EP

/-- The state the body starts from. -/
structure In (P : EP) (σ : State) : Prop where
  ok : P.lay.Ok σ
  kv : Spec.Rsa.lenValid P.K
  el1 : 1 ≤ P.el
  elK : P.el ≤ P.K
  pl1 : 1 ≤ P.pl
  plK : P.pl < P.K
  ql1 : 1 ≤ P.ql
  qlK : P.ql < P.K
  slK : Spec.RsaPss.scratchWords P.K ≤ P.scl
  ll32 : P.ll < 2 ^ 32
  scl32 : P.scl < 2 ^ 32
  nB : Spec.Rsa.bytesAt σ.mem (P.n.setWidth 64) P.K = P.nB
  eB : Spec.Rsa.bytesAt σ.mem (P.e.setWidth 64) P.el = P.eB
  tabT : P.T σ
  tabTL : P.TL σ

namespace In

variable {P : EP} {σ : State} (h : In P σ)
include h

theorem k64 : 64 ≤ P.K := h.kv.1
theorem k1024 : P.K ≤ 1024 := h.kv.2

/-- Our part of `scratch`. -/
theorem geo : Geo P.lay 21 P.scr := by
  have hs := h.slK
  have hK := h.k1024
  have hf := h.ok.fits (P.SCR) (by simp)
  simp only [BitVec.toNat_setWidth] at hf
  rw [Nat.mod_eq_of_lt (by have := P.scr.isLt; omega_arith)] at hf
  unfold Spec.RsaPss.scratchWords Spec.Rsa.scratchWords at hs
  exact ⟨rfl, by simp, rfl, by unfold oRsa; omega_arith, ⟨P.scl * 8, by unfold oRsa; omega_arith, by simp⟩, ⟨σ, h.ok⟩,
    by show 48 ≤ 3448; decide⟩

end In

/-! ## The entry -/

/-- The stack the function uses: the push, the inner frame and the call's. -/
abbrev stackBytes : Nat := 16 + frameBytes + 3448

/-- The shared contract, with the label's hash function and MGF1's each one
of the tables `ts`, and that stack. -/
abbrev spec (ts : List FnTable) : Contract isa :=
  Spec.RsaOaep.decryptMdTablesContract (abi.withTables Spec.RsaOaep.decryptMdTablesSig [("hash", ts), ("mgf1", ts)])
    stackBytes

/-- Unfolds the contract's precondition at `h`. -/
macro "dec_pre" " at " h:ident : tactic => `(tactic| (
  sig_pre [Spec.RsaOaep.decryptMdTablesContract, Spec.RsaOaep.decryptMdTablesSig, Spec.RsaOaep.decryptSig,
      Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
      abi, argSlots, argVal, argBytes, stackBelow] at $h:ident
  sig_pre [Spec.RsaOaep.decryptMdTablesContract, Spec.RsaOaep.decryptMdTablesSig, Spec.RsaOaep.decryptSig,
      Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
      abi, argSlots, argVal, argBytes, stackBelow] at $h:ident
  simp only [Option.map_some, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq,
    exists_eq_left'] at $h:ident))

/-- The public parameters of an entry state, with MGF1's hash function's
functions at `ai`, `au` and `af`, the label's at `aiL`, `auL` and `afL`, and
`T` and `TL` of the entry. -/
def ep (s : State) (ai au af : BitVec 32) (T : State → Prop) (aiL auL afL : BitVec 32) (TL : State → Prop) : EP where
  B := s.gpr .esp - BitVec.ofNat 32 16 - BitVec.ofNat 32 frameBytes
  out := arg s 0
  ml := arg s 2
  n := arg s 3
  e := arg s 5
  p := arg s 7
  q := arg s 9
  dp := arg s 11
  dq := arg s 13
  qinv := arg s 15
  lab := arg s 17
  ct := arg s 19
  scr := arg s 21
  K := (arg s 4).toNat
  el := (arg s 6).toNat
  pl := (arg s 8).toNat
  ql := (arg s 10).toNat
  ll := (arg s 18).toNat
  scl := (arg s 22).toNat
  nB := Spec.Rsa.bytesAt s.mem ((arg s 3).setWidth 64) (arg s 4).toNat
  eB := Spec.Rsa.bytesAt s.mem ((arg s 5).setWidth 64) (arg s 6).toNat
  tab := arg s 24
  ai := ai
  au := au
  af := af
  T := T
  tabL := arg s 23
  aiL := aiL
  auL := auL
  afL := afL
  TL := TL

variable {ai au af : BitVec 32} {T : State → Prop} {aiL auL afL : BitVec 32} {TL : State → Prop}

theorem ep_lay (s : State) :
    (ep s ai au af T aiL auL afL TL).lay = layOf frameBytes (ep s ai au af T aiL auL afL TL).argv
      (ep s ai au af T aiL auL afL TL).ro (ep s ai au af T aiL auL afL TL).rw s 3448 :=
  rfl

end VG.Proof.RsaOaep.X86.Dec
