module

public import VerifiedGarbage.Proof.RsaPss.Arm.CtBase
public import VerifiedGarbage.Proof.RsaPss.Arm.TabCall
import VerifiedGarbage.Proof.MdHashTable.Arm
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.RsaOaep.Arm.Calls
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Aes.KeyExp
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Mem
public import VerifiedGarbage.Proof.RsaPss.Arm.Step
public import VerifiedGarbage.Proof.RsaPss.Arm.Params
import VerifiedGarbage.Proof.RsaPss.EncBytes
import VerifiedGarbage.Proof.Pbkdf2.Stream.Arm.Common
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Spec.RsaPss
import VerifiedGarbage.Proof.RsaPss.SignCases
import VerifiedGarbage.Proof.Bignum.Arm.MaskBuffer
import VerifiedGarbage.Proof.Bignum.Arm.MaskBytesCT
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Vp
import VerifiedGarbage.Proof.RsaPss.Params
meta import VerifiedGarbage.Proof.RsaPss.Arm.CtBase
meta import VerifiedGarbage.Proof.RsaPss.Arm.Params
meta import VerifiedGarbage.Proof.RsaPss.SignCases
meta import VerifiedGarbage.Proof.Bignum.Arm.MaskBuffer
meta import VerifiedGarbage.Proof.Bignum.Arm.MaskBytesCT
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.RsaOaep.Arm.Calls
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Vp
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Mem
meta import VerifiedGarbage.Proof.RsaPss.Params
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Aes.KeyExp
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Entry
public import VerifiedGarbage.Spec.RsaPss.Contract
public import VerifiedGarbage.Spec.RsaPss.MdTable
public import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Entry
meta import VerifiedGarbage.Spec.RsaPss
meta import VerifiedGarbage.Spec.RsaPss.Contract
meta import VerifiedGarbage.Spec.RsaPss.MdTable
meta import VerifiedGarbage.Proof.RsaPss.Arm.TabCall
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.RsaPss.Arm.Step

/-! ### `RsaPss.Arm.SgChk`, which this module and modules that import it used -/

section

/-! ### `RsaPss.Arm.SgBase`, which this module and modules that import it used -/

section

/-!
# RSASSA-PSS signing on ARMv7: where everything is

`EP`: what two runs share (the frame's base `B`, the pointers, the lengths,
the public key's bytes `nB` and `eB`, and the tables: the hash function's of
`MdHash`, `hd`, with what each run's entry state holds of it, `HT`, and
MGF1's of `MdHash`, `tab`, its functions at `ai`, `au` and `af`, and `T`), and
its layout (`EP.lay`), with the 3488 bytes below the frame that the call of
`vg_rsa_private_checked` uses. `In P σ`: the state `σ` the body starts
from, and `ep s …` the parameters of the entry state `s`.
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm.Sg

open VG VG.Arm VG.Impl.RsaPss.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm

/-- What two runs share. -/
structure EP where
  B : BitVec 32
  out : BitVec 32
  n : BitVec 32
  e : BitVec 32
  p : BitVec 32
  q : BitVec 32
  dp : BitVec 32
  dq : BitVec 32
  qinv : BitVec 32
  dig : BitVec 32
  salt : BitVec 32
  scr : BitVec 32
  K : Nat
  el : Nat
  pl : Nat
  ql : Nat
  sl : Nat
  scl : Nat
  nB : List Byte
  eB : List Byte
  hd : BitVec 32
  hi : BitVec 32
  hc : BitVec 32
  hdg : BitVec 32
  HT : State → Prop
  tab : BitVec 32
  ai : BitVec 32
  au : BitVec 32
  af : BitVec 32
  T : State → Prop
  /-- Given the key's precomputed values: `pre` among the buffers read, the
  bytes of our stack arguments, and our arguments after `mgf1`. -/
  X : List Region := []
  A : Nat := 80
  xargs : List (BitVec 32) := []
  /-- The key's precomputed values, their length in words, and what of them
  the function may leak (the modulus' values). -/
  pre : BitVec 32 := 0
  prl : Nat := 0
  preL : List Nat := []
  /-- What the entry state holds of them. -/
  PX : State → Prop := fun _ => True

namespace EP

variable (D : Nat) (P : EP)

abbrev OUT : Region := ⟨State.addr P.out, P.K⟩
abbrev N : Region := ⟨State.addr P.n, P.K⟩
abbrev E : Region := ⟨State.addr P.e, P.el⟩
abbrev PP : Region := ⟨State.addr P.p, P.pl⟩
abbrev QQ : Region := ⟨State.addr P.q, P.ql⟩
abbrev DP : Region := ⟨State.addr P.dp, P.pl⟩
abbrev DQ : Region := ⟨State.addr P.dq, P.ql⟩
abbrev QI : Region := ⟨State.addr P.qinv, P.pl⟩
abbrev DIG : Region := ⟨State.addr P.dig, D⟩
abbrev SALT : Region := ⟨State.addr P.salt, P.sl⟩
abbrev SCR : Region := ⟨State.addr P.scr, P.scl * 8⟩
abbrev HTAB : Region := Sig.tableRegion 32 (State.addr P.hd) 11
abbrev TAB : Region := Sig.tableRegion 32 (State.addr P.tab) 11

/-- The arguments, in order. -/
abbrev argv : List (BitVec 32) :=
  [P.out, BitVec.ofNat 32 P.K, P.n, BitVec.ofNat 32 P.K, P.e, BitVec.ofNat 32 P.el, P.p, BitVec.ofNat 32 P.pl,
    P.q, BitVec.ofNat 32 P.ql, P.dp, BitVec.ofNat 32 P.pl, P.dq, BitVec.ofNat 32 P.ql, P.qinv,
    BitVec.ofNat 32 P.pl, P.dig, BitVec.ofNat 32 D, P.salt, BitVec.ofNat 32 P.sl, P.scr, BitVec.ofNat 32 P.scl,
    P.hd, P.tab]

abbrev lay : Lay where
  B := P.B
  F := frameBytes
  A := P.A
  argv := P.argv D ++ P.xargs
  ro := [P.N, P.E, P.PP, P.QQ, P.DP, P.DQ, P.QI, P.DIG D, P.SALT] ++ P.X ++ [P.HTAB, P.TAB]
  rw := [P.OUT, P.SCR]
  C := 3488

end EP

/-- The state the body starts from. -/
structure In (D : Nat) (P : EP) (σ : State) : Prop where
  ok : (P.lay D).Ok σ
  kv : Spec.Rsa.lenValid P.K
  el1 : 1 ≤ P.el
  elK : P.el ≤ P.K
  pl1 : 1 ≤ P.pl
  plK : P.pl < P.K
  ql1 : 1 ≤ P.ql
  qlK : P.ql < P.K
  slK : Spec.RsaPss.scratchWords P.K ≤ P.scl
  sl32 : P.sl < 2 ^ 32
  scl32 : P.scl < 2 ^ 32
  nB : Spec.Rsa.bytesAt σ.mem (State.addr P.n) P.K = P.nB
  eB : Spec.Rsa.bytesAt σ.mem (State.addr P.e) P.el = P.eB
  htabT : P.HT σ
  tabT : P.T σ
  A80 : 80 ≤ P.A
  pxT : P.PX σ

namespace In

variable {D : Nat} {P : EP} {σ : State} (h : In D P σ)
include h

theorem k64 : 64 ≤ P.K := h.kv.1
theorem k1024 : P.K ≤ 1024 := h.kv.2

/-- Our part of `scratch`. -/
theorem geo : Geo (P.lay D) P.scr := by
  have hs := h.slK
  have hK := h.k1024
  have hf := h.ok.fits (P.SCR) (by simp)
  simp only [Proof.X25519.Arm.addr_toNat] at hf
  unfold Spec.RsaPss.scratchWords Spec.Rsa.scratchWords at hs
  exact ⟨rfl, by unfold oRsa; omega_arith, ⟨P.scl * 8, by unfold oRsa; omega_arith, by simp⟩, ⟨σ, h.ok⟩, by show 16 ≤ 3488; decide⟩

/-- The table of `MdHash`, in a buffer only read. -/
theorem htbl : ∃ R ∈ (P.lay D).ro, ∀ o, o + 4 ≤ 44 → R.Contains (RsaOaep.Arm.tA P.hd o) 4 := by
  have hf := h.ok.fits P.HTAB (by simp)
  simp only [Sig.tableRegion, Proof.X25519.Arm.addr_toNat] at hf
  refine ⟨P.HTAB, by simp, fun o ho => ?_⟩
  show (⟨State.addr P.hd, 11 * (32 / 8)⟩ : Region).Contains (State.addr (P.hd + BitVec.ofNat 32 o)) 4
  rw [VG.Arm.addr_add (by omega_arith)]
  exact Offset.contains_base _ (by omega_arith) (by omega_arith)

/-- The table of `MdHash`, in a buffer only read. -/
theorem tbl : ∃ R ∈ (P.lay D).ro, ∀ o, o + 4 ≤ 44 → R.Contains (RsaOaep.Arm.tA P.tab o) 4 := by
  have hf := h.ok.fits P.TAB (by simp)
  simp only [Sig.tableRegion, Proof.X25519.Arm.addr_toNat] at hf
  refine ⟨P.TAB, by simp, fun o ho => ?_⟩
  show (⟨State.addr P.tab, 11 * (32 / 8)⟩ : Region).Contains (State.addr (P.tab + BitVec.ofNat 32 o)) 4
  rw [VG.Arm.addr_add (by omega_arith)]
  exact Offset.contains_base _ (by omega_arith) (by omega_arith)

end In

/-! ## The entry -/

/-- The stack the function uses: the push, the inner frame and the call's. -/
abbrev stackBytes : Nat := 56 + frameBytes + 3488

/-- The public parameters of an entry state, with what `HT` and `T` say of
the tables. -/
def ep (s : State) (hi hc hdg : BitVec 32) (HT : State → Prop) (ai au af : BitVec 32) (T : State → Prop) : EP where
  B := s.sp - BitVec.ofNat 32 56 - BitVec.ofNat 32 frameBytes
  out := s.gpr .r0
  n := s.gpr .r2
  e := stackArg s 0
  p := stackArg s 2
  q := stackArg s 4
  dp := stackArg s 6
  dq := stackArg s 8
  qinv := stackArg s 10
  dig := stackArg s 12
  salt := stackArg s 14
  scr := stackArg s 16
  K := (s.gpr .r3).toNat
  el := (stackArg s 1).toNat
  pl := (stackArg s 3).toNat
  ql := (stackArg s 5).toNat
  sl := (stackArg s 15).toNat
  scl := (stackArg s 17).toNat
  nB := Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat
  eB := Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 0)) (stackArg s 1).toNat
  hd := stackArg s 18
  hi := hi
  hc := hc
  hdg := hdg
  HT := HT
  tab := stackArg s 19
  ai := ai
  au := au
  af := af
  T := T

/-- What the proofs need of the tables, for the hash function `h`, whose
digest is named `dn`, and MGF1's `g`: an indirect call of `f`'s and `fg`'s
functions (not empty) through the table reaches theirs, in every run. -/
structure TF (h : PssHash) (g : RsaOaep.Arm.OHash) (f : MdFns) (fg : Impl.RsaOaep.Arm.Fns) (dn : String) (P : EP) :
    Prop where
  ht : ∀ σ, P.HT σ → HTab h dn f P.hd P.hi P.hc P.hdg σ
  t : ∀ σ, P.T σ → RsaOaep.Arm.TabFacts g.H fg P.tab P.ai P.au P.af σ
  fne : f.init ≠ [] ∧ f.comp ≠ [] ∧ f.dig ≠ []
  gne : fg.init ≠ [] ∧ fg.upd ≠ [] ∧ fg.fin ≠ []

end VG.Proof.RsaPss.Arm.Sg

end

end

/-!
# RSASSA-PSS signing on ARMv7: the checks

`scratch` to its slot and the arguments of `params` (`chk_vp`); the
encoding's parameters and whether everything fits (`par_vp`): the modulus'
first byte not zero, and `lo + hLen + 2 + sLen ≤ k`; if not, zeros to
`out` and 0 returned (`fail_vp`), the result the specification gives
(`sign_invalid`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm.Sg

open VG VG.Arm VG.Impl.RsaPss.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.X25519.Arm (dpVal)

variable (h : PssHash)

/-- A state of the body. -/
abbrev S (P : EP) (σ s : State) : Prop := In h.D P σ ∧ (P.lay h.D).St σ s

/-- The modulus' first byte, `lo` and whether everything fits. -/
abbrev n0 (P : EP) : Byte := P.nB.getD 0 0
abbrev lo (P : EP) : Nat := if (n0 P).toNat ≤ 1 then 1 else 0
abbrev fits (P : EP) : Prop := (n0 P).toNat ≠ 0 ∧ lo P + h.D + 2 + P.sl ≤ P.K

/-- The buffers the body only reads, in the run from `σ`. -/
abbrev pB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.p) P.pl
abbrev qB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.q) P.ql
abbrev dpB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.dp) P.pl
abbrev dqB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.dq) P.ql
abbrev qiB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.qinv) P.pl
abbrev digB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.dig) h.D
abbrev saltB (P : EP) (σ : State) : List Byte := Spec.Rsa.bytesAt σ.mem (State.addr P.salt) P.sl

/-- The result, with MGF1's hash function `G`. -/
abbrev Res (G : Spec.Mgf1.Hash) (P : EP) (σ : State) (m : Mem) (r : BitVec 32) : Prop :=
  Spec.Rsa.writtenOutcome m (State.addr P.out) P.K r
    (Spec.RsaPss.sign h.G G P.nB P.eB (pB P σ) (qB P σ) (dpB P σ) (dqB P σ) (qiB P σ) (digB h P σ) (saltB P σ))

/-- The end of the body. -/
abbrev Fin (G : Spec.Mgf1.Hash) (P : EP) (σ s : State) : Prop := S h P σ s ∧ Res h G P σ s.mem (s.gpr .r0)

/-- The arguments' places are immediates. -/
theorem arg_lt {j : Nat} (hj : j < 24) : arg j < 4096 := by
  unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes; split <;> omega_arith

/-- An argument: its place, readable, and its value. -/
theorem argAt {D : Nat} {P : EP} {σ s : State} (hi : In D P σ) (hs : (P.lay D).St σ s) {j : Nat} (hj : j < 24) :
    State.addr (P.B + BitVec.ofNat 32 (arg j)) = (P.lay D).fr (arg j) ∧
    InRegions (s.rd ++ s.wr) ((P.lay D).fr (arg j)) 4 ∧
    s.mem.readW ((P.lay D).fr (arg j)) 32 = (P.argv D).getD j 0 := by
  have hl : j < (P.lay D).argv.length := by
    simp only [EP.argv, List.length_append, List.length_cons, List.length_nil]; omega_arith
  have hA := hi.A80
  exact ⟨hi.ok.addrB (by
      show arg j < frameBytes + 56 + P.A; unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes; split <;> omega_arith),
    by rw [hs.rd, hs.wr]; exact hi.ok.arg_read hl,
    (hs.arg hl).trans (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp only [EP.argv, List.length_cons, List.length_nil]; omega_using [hj]), ← List.getD_eq_getElem?_getD])⟩

/-- A slot, written with `r12 = sp`. -/
theorem slotAt {D : Nat} {P : EP} {σ : State} (hi : In D P σ) {d : Nat} (hd : d + 4 ≤ frameBytes) :
    State.addr (P.B + BitVec.ofNat 32 d) = (P.lay D).fr d :=
  hi.ok.addrB (by have := hi.A80; show d < frameBytes + 56 + P.A; unfold frameBytes at hd ⊢; omega_arith)

/-- The table `hash`'s word at `o` (`v` in every run) to `r`, which holds the
table's address, by `ldr r, [r, #o]`; then `rest`, which the taint analysis
checks with `r` and `r12` public. -/
theorem tabW_vp {P : EP} {F G : State → State → Prop} {r : Reg} {rest : List Instr} {o : Nat} {v : BitVec 32}
    (ho : o + 4 ≤ 44)
    (cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [r, .r12]) (.block (.ldr r r o :: rest)) hc).isSome = true)
    (hF : ∀ σ s, F σ s → (P.lay h.D).St σ s ∧ In h.D P σ ∧ s.gpr r = P.hd ∧ s.gpr .r12 = P.B)
    (hv : ∀ σ s, F σ s → σ.mem.readW (RsaOaep.Arm.tA P.hd o) 32 = v)
    (wp : ∀ σ s, F σ s → WP isa (.block rest) (s.setReg r v) (G σ)) :
    VP F (.block (.ldr r r o :: rest)) G := by
  refine VP.taint [r, .r12] cert (fun σ₁ σ₂ s₁ s₂ h₁ h₂ q hq => ?_) fun σ s hs => ?_
  · obtain ⟨-, -, a₁, b₁⟩ := hF _ _ h₁
    obtain ⟨-, -, a₂, b₂⟩ := hF _ _ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [a₁, a₂]
    · rw [b₁, b₂]
  · obtain ⟨hs', hi, hr, -⟩ := hF σ s hs
    obtain ⟨R, hR, hC⟩ := hi.htbl
    show WP isa (.block ([.ldr r r o] ++ rest)) s (G σ)
    exact WP.block_append (WP.mono (RsaOaep.Arm.wp_ldrT (by omega_using [ho]) hr
      (RsaOaep.Arm.St_roR hs' hR (hC o ho)) ((RsaOaep.Arm.St_roW hs' hR (hC o ho)).trans (hv σ s hs)))
      fun t e => by subst e; exact wp σ s hs)

/-- The table `hash`'s digest length (its word 6) to `r`, which holds the
table's address, by `ldr r, [r, #24]`; then `rest`, which the taint analysis
checks with `r` and `r12` public. -/
theorem tabD_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} {P : EP}
    (Q : TF h g f fg dn P) {F G : State → State → Prop} {r : Reg} {rest : List Instr}
    (cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [r, .r12]) (.block (.ldr r r 24 :: rest)) hc).isSome = true)
    (hF : ∀ σ s, F σ s → (P.lay h.D).St σ s ∧ In h.D P σ ∧ s.gpr r = P.hd ∧ s.gpr .r12 = P.B)
    (wp : ∀ σ s, F σ s → WP isa (.block rest) (s.setReg r (BitVec.ofNat 32 h.D)) (G σ)) :
    VP F (.block (.ldr r r 24 :: rest)) G :=
  tabW_vp h (by decide) cert hF (fun σ s hs => (Q.ht σ (hF σ s hs).2.1.htabT).m6) wp

/-- After `signChk`, before the digest length's load. -/
abbrev C0h (P : EP) (σ s : State) : Prop :=
  Ctx (P.lay h.D) P.scr σ s ∧ In h.D P σ ∧ s.gpr .r0 = P.n ∧ s.gpr .r1 = BitVec.ofNat 32 P.K ∧
    s.gpr .r2 = BitVec.ofNat 32 P.sl ∧ s.gpr .r11 = P.hd ∧ s.gpr .r12 = P.B

/-- After `signChk` and `verifyChkD`. -/
abbrev C0 (P : EP) (σ s : State) : Prop :=
  Ctx (P.lay h.D) P.scr σ s ∧ In h.D P σ ∧ s.gpr .r0 = P.n ∧ s.gpr .r1 = BitVec.ofNat 32 P.K ∧
    s.gpr .r2 = BitVec.ofNat 32 P.sl ∧ s.gpr .r11 = BitVec.ofNat 32 (h.D + 1) ∧ s.gpr .r12 = P.B

theorem chk0_vp (P : EP) : VP (S h P) (.block signChk) (C0h h P) := by
  refine VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.2.sp.trans h₂.2.sp.symm) fun σ s ⟨hi, hs⟩ => ?_
  obtain ⟨a20, r20, v20⟩ := argAt hi hs (j := 20) (by decide)
  obtain ⟨a2, r2, v2⟩ := argAt hi hs (j := 2) (by decide)
  obtain ⟨a3, r3, v3⟩ := argAt hi hs (j := 3) (by decide)
  obtain ⟨a19, r19, v19⟩ := argAt hi hs (j := 19) (by decide)
  obtain ⟨a22, r22, v22⟩ := argAt hi hs (j := 22) (by decide)
  have k : ∀ (j : Nat) (v : BitVec 32), j < 24 → 4 ≤ arg j →
      (s.mem.writeW ((P.lay h.D).fr sS) v).readW ((P.lay h.D).fr (arg j)) 32 = s.mem.readW ((P.lay h.D).fr (arg j)) 32 :=
    fun j v hj hj' => Lay.readW_fr_other _ _ _ (by
      unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes sS; split <;> omega_arith) (by
      unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes; split <;> omega_arith) (by decide)
  have hw : WP isa (.block signChk) s fun t => t.mem = s.mem.writeW ((P.lay h.D).fr sS) P.scr ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r0 = P.n ∧ t.gpr .r1 = BitVec.ofNat 32 P.K ∧
      t.gpr .r2 = BitVec.ofNat 32 P.sl ∧ t.gpr .r11 = P.hd ∧ t.gpr .r12 = P.B := by
    prun [signChk, sp0, ld, st, hs.sp, a20, r20, v20, a2, r2, v2, a3, r3, v3, a19, r19, v19, a22, r22, v22,
      k 2 _ (by decide) (by decide), k 3 _ (by decide) (by decide), k 19 _ (by decide) (by decide),
      k 22 _ (by decide) (by decide),
      slotAt hi (d := sS) (by decide), hs.inFr (d := sS) (n := 4) (by show sS + 4 ≤ frameBytes; decide), arg_lt]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine WP.mono hw fun t ⟨m, rd, wr, sp, t0, t1, t2, t11, t12⟩ => ⟨⟨?_, ?_⟩, hi, t0, t1, t2, t11, t12⟩
  · exact hs.frameW (d := sS) (n := 4) (by show sS + 4 ≤ frameBytes; decide) (by
      rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) rd wr sp
  · rw [m, Mem.readW_writeW_self32]

theorem chk_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) : VP (S h P) (.seq (.block signChk) (.block verifyChkD)) (C0 h P) := by
  refine (chk0_vp h P).seq (tabD_vp h Q ⟨_, by taint_decide⟩
    (fun σ s ⟨hc, hi, _, _, _, r11, r12⟩ => ⟨hc.st, hi, r11, r12⟩) fun σ s ⟨hc, hi, t0, t1, t2, _, t12⟩ => ?_)
  have hw : WP isa (.block [.dp .add .r11 .r11 (.imm 1)]) (s.setReg .r11 (BitVec.ofNat 32 h.D)) fun t =>
      t = (s.setReg .r11 (BitVec.ofNat 32 h.D)).setReg .r11 (BitVec.ofNat 32 h.D + 1) := by
    prun [dpVal]
  refine WP.mono hw fun t e => ?_
  subst e
  refine ⟨Ctx.setReg_iff.mpr (Ctx.setReg_iff.mpr hc), hi, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte, t0, t1, t2, t12]
  rw [BitVec.ofNat_add]; rfl

/-! ## The parameters, and whether everything fits -/

/-- After the checks. -/
abbrev C1 (P : EP) (σ s : State) : Prop :=
  Ctx (P.lay h.D) P.scr σ s ∧ In h.D P σ ∧ s.mem.readW ((P.lay h.D).fr sC) 32 = cW ((n0 P).setWidth 32) ∧
    s.mem.readW ((P.lay h.D).fr sLo) 32 = BitVec.ofNat 32 (lo P) ∧
    s.mem.readW ((P.lay h.D).fr sDb) 32 = dbW P.K h.D ((n0 P).setWidth 32) ∧ s.z = decide (fits h P)

theorem par_cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r0, .r1, .r2, .r11, .r12])
    (.block (params ++ saltFits)) hc).isSome = true := ⟨_, by taint_decide⟩

/-- The modulus' first byte, in a state of the body. -/
theorem n0_at {D : Nat} {P : EP} {σ s : State} (hi : In D P σ) (hs : (P.lay D).St σ s) :
    s.mem (State.addr P.n) = n0 P ∧ InRegions (s.rd ++ s.wr) (State.addr P.n) 1 := by
  have hK := hi.k64
  refine ⟨?_, ⟨P.N, by rw [hs.rd, hi.ok.rd]; simp, by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith⟩⟩
  have e : Spec.Rsa.bytesAt s.mem (State.addr P.n) P.K = P.nB := (hs.ro (R := P.N) (by simp)).trans hi.nB
  show s.mem (State.addr P.n) = P.nB.getD 0 0
  rw [← e, RsaPkcs1Sig.Arm.bytesAt_getD (by omega_arith), BitVec.add_zero]

theorem par_vp (P : EP) : VP (C0 h P) (.block (params ++ saltFits)) (C1 h P) := by
  refine VP.taint _ par_cert (fun _ _ _ _ h₁ h₂ r hr => ?_) fun σ s ⟨hc, hi, r0, r1, r2, r11, r12⟩ => ?_
  · obtain ⟨-, -, a0, a1, a2, a11, a12⟩ := h₁
    obtain ⟨-, -, b0, b1, b2, b11, b12⟩ := h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [a0, b0]
    · rw [a1, b1]
    · rw [a2, b2]
    · rw [a11, b11]
    · rw [a12, b12]
  have hg := hi.geo
  have hK := hi.k1024
  have hD : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  obtain ⟨nb, hn⟩ := n0_at hi hc.st
  refine WP.block_append (WP.mono (params_wp hg hc (K := P.K) (D := h.D) r0 hn r1 r11 r12)
    fun t ⟨m, rd, wr, sp, t8, t9, t2, _, _⟩ => ?_)
  refine WP.mono (saltFits_wp t) fun u ⟨mu, rdu, wru, spu, z⟩ => ?_
  rw [nb] at m t8 t9
  have fr : Frame [slotR (P.lay h.D) sC, slotR (P.lay h.D) sLo, slotR (P.lay h.D) sDb] s.mem u.mem := by
    rw [mu, m]
    exact (((slot_frame _ _ _ _).mono (by simp)).trans ((slot_frame _ _ _ _).mono (by simp))).trans
      ((slot_frame _ _ _ _).mono (by simp))
  refine ⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) (rdu.trans rd) (wru.trans wr) (spu.trans sp), hi, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact slotW hg (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact slotSep (by decide) (by decide) (by decide)
  · rw [mu, m, slot_ww _ _ (by decide) (by decide) (by decide), slot_ww _ _ (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]
  · rw [mu, m, slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32, loW_byte]
  · rw [mu, m, Mem.readW_writeW_self32]
  · rw [z, t8, t9, t2, r2, dbW_byte, setWidth_byte]
    exact fits_z (n0 P).isLt hK hD hi.sl32 (by split <;> omega_arith)

/-! ## When something does not fit -/

theorem nB_length {D : Nat} {P : EP} {σ : State} (hi : In D P σ) : P.nB.length = P.K := by
  rw [← hi.nB, RsaPkcs1Sig.Arm.bytesAt_length]

/-- `sign` refuses a salt that does not fit, with MGF1's hash function `G`
another. -/
theorem sign_long₂ (H G : Spec.Mgf1.Hash) {nB : List Byte} (eB pB qB dPB dQB qInvB mHash salt : List Byte)
    (h : Spec.RsaPss.emLength (Spec.RsaPss.bitLength (Spec.Rsa.os2ip nB) - 1) < H.len + salt.length + 2) :
    Spec.RsaPss.sign H G nB eB pB qB dPB dQB qInvB mHash salt = .invalid := by
  simp only [Spec.RsaPss.sign, Spec.RsaPss.encodeK, Spec.RsaPss.encode]
  rw [ite_eq_left (Or.inr h)]
  rfl

/-- The specification refuses what does not fit. -/
theorem sign_invalid (G : Spec.Mgf1.Hash) {P : EP} {σ : State} (hi : In h.D P σ) (hf : ¬ fits h P) :
    Spec.RsaPss.sign h.G G P.nB P.eB (pB P σ) (qB P σ) (dpB P σ) (dqB P σ) (qiB P σ) (digB h P σ)
      (saltB P σ) = .invalid := by
  have hl := nB_length hi
  have hK := hi.k64
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, P.nB = b :: rest := by
    cases e : P.nB with
    | nil => rw [e] at hl; simp at hl; omega_arith
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hn0 : n0 P = b := by simp [n0, hbr]
  unfold fits lo at hf
  rw [hn0] at hf
  rw [hbr]
  by_cases hb : b.toNat = 0
  · have : b = 0 := BitVec.eq_of_toNat_eq hb
    subst this
    exact RsaPss.sign_zero₂ G h.G ..
  · have hb0 : b ≠ 0 := fun e => hb (by rw [e]; rfl)
    refine sign_long₂ h.G G _ _ _ _ _ _ _ _ ?_
    have e1 := lo_eq hb0 rest
    have e2 := RsaPss.emLength_eq rest hb0
    have gl : h.G.len = h.D := h.glen
    rw [gl, RsaPkcs1Sig.Arm.bytesAt_length]
    rw [hbr, List.length_cons] at hl
    rw [List.length_cons] at e1
    split at e2 <;> split at e1 <;> split at hf <;> omega_arith

/-- `out` zeros and 0, the specification's result. -/
abbrev F1 (P : EP) (σ s : State) : Prop :=
  S h P σ s ∧ ¬ fits h P ∧ s.gpr .r0 = P.out ∧ s.gpr .lr = BitVec.ofNat 32 P.K ∧ s.gpr .r2 = 0

abbrev F2 (P : EP) (σ s : State) : Prop :=
  S h P σ s ∧ ¬ fits h P ∧ Spec.Rsa.bytesAt s.mem (State.addr P.out) P.K = List.replicate P.K 0

theorem ret0_cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [])
    (.block [mw .r0 0]) hc).isSome = true := ⟨_, by taint_decide⟩

theorem fail_vp (G : Spec.Mgf1.Hash) (P : EP) :
    VP (fun σ s => C1 h P σ s ∧ isa.eval .ne s = some true) (signFail) (Fin h G P) := by
  show VP _ (.seq (.block [sp0, ld .r0 (arg 0), ld .lr (arg 3), mw .r2 0]) (.seq Impl.Bignum.Arm.maskBytes
    (.block [mw .r0 0]))) _
  refine VP.seq (G := F1 h P) (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm)
    fun σ s ⟨⟨hc, hi, _, _, _, z⟩, e⟩ => ?_) (VP.seq (G := F2 h P) ?_ ?_)
  · have hf : ¬ fits h P := fun hfits => by
      rw [VG.Proof.X25519.Arm.eval_ne, z, decide_eq_true hfits] at e
      exact absurd e (by decide)
    obtain ⟨a0, r0, v0⟩ := argAt hi hc.st (j := 0) (by decide)
    obtain ⟨a3, r3, v3⟩ := argAt hi hc.st (j := 3) (by decide)
    have hw : WP isa (.block [sp0, ld .r0 (arg 0), ld .lr (arg 3), mw .r2 0]) s fun t => t.mem = s.mem ∧
        t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r0 = P.out ∧ t.gpr .lr = BitVec.ofNat 32 P.K ∧
        t.gpr .r2 = 0 := by
      prun [sp0, ld, mw, hc.st.sp, a0, r0, v0, a3, r3, v3, arg_lt]
      exact ⟨rfl, rfl⟩
    exact WP.mono hw fun t ⟨m, rd, wr, sp, t0, tl, t2⟩ => ⟨⟨hi, hc.st.regs rd wr sp m⟩, hf, t0, tl, t2⟩
  · refine VP.ct Bignum.Arm.maskBytes_ct (fun _ _ _ _ h₁ h₂ => ⟨by rw [h₁.2.2.1, h₂.2.2.1],
      by rw [h₁.2.2.2.1, h₂.2.2.2.1]⟩) fun σ s ⟨hs, hf, r0, lr, r2⟩ => ?_
    have ok := hs.1.ok
    have hfo := ok.fits P.OUT (by simp)
    simp only [Proof.X25519.Arm.addr_toNat] at hfo
    have hK := hs.1.k1024
    refine WP.mono (Bignum.Arm.maskBuffer_ok s (dst := P.out) (n := P.K) (by have := hs.1.k64; omega_arith) (by omega_arith)
      hfo ⟨P.OUT, by rw [hs.2.wr, ok.wr]; simp, Region.contains_self _ _⟩ r0 lr) fun t ⟨hb, fr, rst⟩ => ?_
    have st : (P.lay h.D).St σ t := hs.2.write fr (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨P.OUT, by simp, fun _ h => h⟩) rst.rd rst.wr rst.sp
    refine ⟨⟨hs.1, st⟩, hf, ?_⟩
    rw [hb, r2]
    apply List.ext_getElem (by simp [RsaPkcs1Sig.Arm.bytesAt_length])
    intro i h₁ h₂
    simp
  · refine VP.taint [] ret0_cert (fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil) fun σ s ⟨hs, hf, hz⟩ => ?_
    have hw : WP isa (.block [mw .r0 0]) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = 0 := by
      prun [mw]
    refine WP.mono hw fun t ⟨m, rd, wr, sp, t0⟩ => ⟨⟨hs.1, hs.2.regs rd wr sp m⟩, ?_⟩
    rw [Res, sign_invalid h G hs.1 hf, t0, m]
    exact ⟨rfl, hz⟩

end VG.Proof.RsaPss.Arm.Sg

end

end

/-! ### `RsaPss.Arm.Cls`, which this module and modules that import it used -/

section

/-!
# RSASSA-PSS on ARMv7: the class of the hash function

`clsOf`: the class of a hash function, by its index in `Spec.Mgf1.hashes`,
as `byClass` chooses it; `ofIdx_cls`: a class's code is its members' when it
depends only on what they share. And `YZ`: `Y`'s bytes after its first `o`,
zero, as both signing and verification begin
`M' = 0x00 ×8 ‖ mHash ‖ salt`.
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm

open VG VG.Arm VG.Impl.RsaPss.Arm

/-- `Y`'s bytes after its first `o`, zero. -/
abbrev YZ (scr : BitVec 32) (o : Nat) (m : Mem) : Prop := ∀ i < 2048 - o, m (sa scr (oY + o + i)) = 0

/-- The class of the hash function of index `i`, as `byClass` chooses it:
the index of its class's representative in `ofIdx`. -/
def clsOf (i : Nat) : Nat := if i = 0 then 0 else if i = 1 then 1 else if i < 4 then 3 else 5

/-- A class's code is its members' when it depends only on what they share. -/
theorem ofIdx_cls {β : Type} (b : Sh → β) (h2 : b (ofIdx 3) = b (ofIdx 2)) (h4 : b (ofIdx 5) = b (ofIdx 4))
    (h6 : b (ofIdx 5) = b (ofIdx 6)) (h7 : b (ofIdx 5) = b (ofIdx 7)) {i : Nat} (hi : i < 8) :
    b (ofIdx (clsOf i)) = b (ofIdx i) :=
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => h2
  | 3, _ => rfl
  | 4, _ => h4
  | 5, _ => rfl
  | 6, _ => h6
  | 7, _ => h7

/-- `a; ((b; c); d)` is constant time as `a; (b; (c; d))`. -/
theorem relCT_assoc_r {P Q : State → State → Prop} {a b c d : Prog isa}
    (h : RelCT isa P (.seq a (.seq (.seq b c) d)) Q) : RelCT isa P (.seq a (.seq b (.seq c d))) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq a₁ e₁ =>
    cases e₁ with
    | seq b₁ e₁ =>
      cases e₁ with
      | seq c₁ d₁ =>
        cases e₂ with
        | seq a₂ e₂ =>
          cases e₂ with
          | seq b₂ e₂ =>
            cases e₂ with
            | seq c₂ d₂ =>
              obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq a₁ (.seq (.seq b₁ c₁) d₁)) (.seq a₂ (.seq (.seq b₂ c₂) d₂))
              simp only [List.append_assoc] at ht
              exact ⟨ht, hq⟩

open VG.Proof.Rsa.Arm.Recover (VP) in
/-- A piece of three, then `d`. -/
theorem VP.seq3 {F G H : State → State → Prop} {a b c d : Prog isa} (h : VP F (.seq a (.seq b c)) G)
    (k : VP G d H) : VP F (.seq a (.seq b (.seq c d))) H :=
  have h' := VP.assoc (h.seq k)
  ⟨fun σ s hs => WP.seq (WP.mono (WP.seq_iff.mp (h'.wp σ s hs)) fun _ q => VG.WP.assoc q), relCT_assoc_r h'.ct⟩

end VG.Proof.RsaPss.Arm

end

end

/-! ### `RsaPss.Arm.CtHash`, which only this module used -/

section

/-! ### `RsaPss.Arm.CtInit`, which only this module used -/

section

/-!
# RSASSA-PSS on ARMv7: hashing, the hash value and the length field

`init_vp`: the table of `MdHash` that is our argument `j` to the slot
`sTab`, and its streaming `init`, called through the table, sets the hash
value at `oSt` to the initial one.
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm

open VG VG.Arm VG.Impl.RsaPss.Arm VG.Proof.RsaPkcs1Sig.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.RsaOaep.Arm (tA tabA_wp)
open VG.Impl.RsaOaep.Arm (sTab)

variable {L : Lay} {scr : BitVec 32} (h : PssHash)

/-- The slot `sTab`, apart from our part of `scratch` and from the slots
`ctHash` writes. -/
theorem sTab_sep (hg : Geo L scr) {o n : Nat} (h : o + n ≤ oRsa) : (slotR L sTab).Disjoint (sR scr o n) := by
  obtain ⟨σ', ok⟩ := hg.ok
  exact hg.slot ok h (by rw [hg.F]; decide)

/-- The table that is our argument `j` to `sTab`, and the streaming `init`,
through the table, on the hash value at `oSt`. -/
theorem init_vp (hg : Geo L scr) {f : MdFns} {dn : String} {j : Nat} {ai ac ad : BitVec 32}
    (hj : j < L.argv.length) (hoff : arg j < 4096)
    (hR : ∃ R ∈ L.ro, ∀ o, o + 4 ≤ 44 → R.Contains (tA (L.argv.getD j 0) o) 4) (hne : f.init ≠ [])
    {Inv : State → Mem → Prop}
    (hI : ∀ σ m m', Inv σ m → Frame [sR scr oSt (h.N + h.B), L.LOW, slotR L sTab] m m' → Inv σ m')
    (htab : ∀ σ m, Inv σ m → HTab h dn f (L.argv.getD j 0) ai ac ad σ) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem) ∧ s.syms = σ.syms)
      (initPart f j)
      (fun σ s => (Ctx L scr σ s ∧ (Inv σ s.mem ∧ s.mem.readW (L.fr sTab) 32 = L.argv.getD j 0) ∧
        h.md.stateAt s.mem (sa scr oSt) = h.ok.iv) ∧ s.syms = σ.syms) := by
  have hN := h.N_le
  have hBl := h.B_le
  have fit := hg.fit
  have hS := h.S_eq
  obtain ⟨σ', ok⟩ := hg.ok
  let p := L.argv.getD j 0
  let F₀ : State → State → Prop := fun σ s => (Ctx L scr σ s ∧ (Inv σ s.mem ∧ s.mem.readW (L.fr sTab) 32 = p)) ∧
    s.syms = σ.syms
  let F₁ : State → State → Prop := fun σ s => (Ctx L scr σ s ∧ (Inv σ s.mem ∧ s.mem.readW (L.fr sTab) 32 = p) ∧
    s.gpr .r0 = scr + BitVec.ofNat 32 oSt) ∧ s.syms = σ.syms
  obtain dT : (slotR L sTab).Disjoint (slotR L sS) := Lay.fr_sep (by decide) (by decide) (by decide)
  refine VP.seq (G := F₀)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm) fun σ s ⟨⟨hc, hi⟩, sy⟩ => ?_)
    (VP.seq (G := F₁)
      (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm) fun σ s ⟨⟨hc, hi, ht⟩, sy⟩ => ?_)
      ?_)
  · refine WP.mono (tabA_wp hg hc hj hoff) fun t ⟨m, rd, wr, sp, _, _, ty⟩ => ?_
    obtain fr : Frame [slotR L sTab] s.mem t.mem := by rw [m]; exact slot_frame L _ _ _
    obtain hc' : Ctx L scr σ t := hc.write fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨L.FR, List.mem_cons_self, Offset.sub_base _ (by rw [hg.F]; decide)⟩)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dT.symm) rd wr sp
    exact ⟨⟨hc', hI σ _ _ hi (fr.mono fun r hr => by simp at hr; simp [hr]), by rw [m, Mem.readW_writeW_self32]⟩,
      ty.trans sy⟩
  · prun [initArgs, atS, sp0, ld, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.slotS, Ctx.setReg_iff, hc, hi, ht,
      movw_val (show oSt < 2 ^ 16 by decide), VG.Arm.RegUpd.syms_setReg, sy, F₁]
  obtain fitS : (scr + BitVec.ofNat 32 oSt).toNat + h.H.md.st.S ≤ 2 ^ 32 := by
    rw [hg.scr_lt (by decide), hS]; unfold oSt oRsa at *; omega_using [hN, hBl, fit]
  obtain cov : ∀ σ s, Ctx L scr σ s → Covers [⟨State.addr (scr + BitVec.ofNat 32 oSt), h.H.md.st.S⟩] s.wr :=
    fun σ s hc => by
      rw [hg.addr (by decide)]; refine Covers.one ?_
      rw [hS]; exact hg.wr hc.st (by unfold oSt oRsa; omega_using [hN, hBl])
  refine htcall_vp hg (F := F₁) (fun σ s hs => ⟨hs.1.1, hs.2, hs.1.2.1.2⟩)
    (fun σ s v ⟨⟨hc, hi, r0⟩, sy⟩ => ⟨⟨Ctx.setReg_iff.mpr hc, hi, by
      simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte]; exact r0⟩, sy⟩) hR (k := 0) (by decide) hne
    (fun σ s hs => let T := htab σ _ hs.1.2.1.1; ⟨T.m0, T.i⟩) ?_
  refine VP.of_ct (fun _ _ => Pbkdf2.Stream.Arm.init_rel h.ok.stream (st := scr + BitVec.ofNat 32 oSt)
    fun a b hab => ⟨hab.1.1.2.2, hab.2.1.2.2, fitS, cov _ _ hab.1.1.1, cov _ _ hab.2.1.1⟩) ?_
  rintro σ s ⟨⟨hc, ⟨hi, ht⟩, r0⟩, sy⟩
  refine WP.mono_syms (Pbkdf2.Stream.Arm.init_call h.ok.stream r0 fitS (cov _ _ hc) fun s' af rp => ?_)
    fun s' hq sy' => ⟨hq, sy'.trans sy⟩
  obtain fr : Frame [sR scr oSt (h.N + h.B), L.LOW] s.mem s'.mem := by
    refine af.frame.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, by rw [hg.addr (by decide), hS]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below_low hg hc⟩
  refine ⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) af.rd af.wr af.sp,
    ⟨hI σ _ _ hi (fr.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp), slot_keep fr (fun r hr => ?_) ht⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hg.inW (by unfold oSt oRsa; omega_using [hN, hBl])
    · exact ⟨L.LOW, by simp [Lay.W], fun _ h => h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hg.slot ok (by unfold oSt oRsa; omega_using [hN, hBl]) (by rw [hg.F]; decide)
    · exact Lay.fr_low (by decide) (by have := hc.st.ok.B56; have := L.B.isLt; omega_arith)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact sTab_sep hg (by unfold oSt oRsa; omega_using [hN, hBl])
    · exact Lay.fr_low (by decide) (by have := hc.st.ok.B56; have := L.B.isLt; omega_arith)
  · obtain ⟨e, -⟩ := h.ok.repr _ _ _ (by rw [hg.addr (by decide)] at rp; exact rp)
    rw [e, List.length_nil, Nat.zero_div, MdStream.Md.compressList_zero]

end VG.Proof.RsaPss.Arm

end

end


/-!
# RSASSA-PSS on ARMv7: hashing a message of secret length

`ctHash_vp`: from a state whose `Y` holds the message `msg σ` followed by
zeros up to `nbm` blocks, with its length and `nbm` in their slots, `ctHash`
leaves the digest of the message at `oDig`, keeping any fact about memory
that its writes (`ctW`) do not reach.
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm

open VG VG.Arm VG.Impl.RsaPss.Arm VG.Proof.RsaPkcs1Sig.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.MdStream (Md)
open VG.Proof.RsaOaep.Arm (tA)
open VG.Impl.RsaOaep.Arm (sTab)

variable {L : Lay} {scr : BitVec 32} (h : PssHash)

/-- What `ctHash` writes. -/
abbrev ctW (L : Lay) (scr : BitVec 32) (T : Nat) : List Region :=
  [sR scr oSt (h.N + h.B), L.LOW, sR scr oLen h.B, sR scr oY T, sR scr oSt h.N, sR scr oCW h.H.md.so,
    sR scr oSel h.N, slotR L sBi, sR scr oDig h.N, slotR L sTab]

/-- The digest of `x` at `oDig`. -/
abbrev Dg (scr : BitVec 32) (x : List Byte) (m : Mem) : Prop :=
  ∀ i < h.D, m (sa scr (oDig + i)) = (h.ok.SH.H.hash x).getD i 0

/-- What `ctHash` writes misses the other slots. -/
theorem ctW_slot (hg : Geo L scr) {T : Nat} (hT : T ≤ 2048) {d : Nat} (hd : d + 4 ≤ frameBytes)
    (hb : (d + 4 ≤ sBi ∨ sBi + 4 ≤ d) ∧ (d + 4 ≤ sTab ∨ sTab + 4 ≤ d)) :
    ∀ r ∈ ctW h L scr T, (slotR L d).Disjoint r := by
  have hN := h.N_le
  have hB := h.B_le
  have hso := h.so_le
  obtain ⟨σ', ok⟩ := hg.ok
  obtain hF : d + 4 ≤ L.F + 56 := by rw [hg.F]; unfold frameBytes at hd ⊢; omega_using [hd]
  obtain hC : L.C ≤ 2 ^ 32 := by have := ok.B56; have := L.B.isLt; omega_arith
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hg.slot ok (by pomega) hF
  · exact Lay.fr_low (by unfold frameBytes at hd; omega_using [hd]) hC
  · exact hg.slot ok (by pomega) hF
  · exact hg.slot ok (by pomega) hF
  · exact hg.slot ok (by pomega) hF
  · exact hg.slot ok (by pomega) hF
  · exact hg.slot ok (by pomega) hF
  · exact slotSep hd (by decide) hb.1
  · exact hg.slot ok (by pomega) hF
  · exact slotSep hd (by decide) hb.2

/-- And `EM`'s place. -/
theorem ctW_em (hg : Geo L scr) {T : Nat} (hT : T ≤ 2048) {o n : Nat} (h₂ : o + n ≤ oY) :
    ∀ r ∈ ctW h L scr T, (sR scr o n).Disjoint r := by
  have hN := h.N_le
  have hB := h.B_le
  have hso := h.so_le
  obtain ⟨σ', ok⟩ := hg.ok
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact hg.low ok (by pomega)
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact (hg.slot ok (by pomega) (by rw [hg.F]; decide)).symm
  · exact Geo.sep (by pomega) (by pomega) (by pomega)
  · exact (sTab_sep hg (by pomega)).symm

/-- The digest of the hash value at `oSel`, to `oDig`, by the digest of the
table at `p` in the slot `sTab`. -/
theorem out_vp (hg : Geo L scr) {f : MdFns} {dn : String} {p ai ac ad : BitVec 32}
    (hR : ∃ R ∈ L.ro, ∀ o, o + 4 ≤ 44 → R.Contains (tA p o) 4) (hne : f.dig ≠ []) {X : State → Mem → Prop}
    (hX : ∀ σ m, X σ m → m.readW (L.fr sTab) 32 = p ∧ HTab h dn f p ai ac ad σ) :
    VP (fun σ s => (Ctx L scr σ s ∧ X σ s.mem) ∧ s.syms = σ.syms) (outPart f)
      (fun σ s => (Ctx L scr σ s ∧ ∃ m₀, X σ m₀ ∧ Frame [sR scr oDig h.N] m₀ s.mem ∧
        s.mem = VG.WriteBytes.writeBytes m₀ (sa scr oDig) (h.md.digest (h.md.stateAt m₀ (sa scr oSel)))) ∧
        s.syms = σ.syms) := by
  have hN := h.N_le
  have fit := hg.fit
  obtain ⟨σ', ok⟩ := hg.ok
  obtain aSel : State.addr (scr + BitVec.ofNat 32 oSel) = sa scr oSel := hg.addr (by decide)
  obtain aDig : State.addr (scr + BitVec.ofNat 32 oDig) = sa scr oDig := hg.addr (by decide)
  obtain fSel : (scr + BitVec.ofNat 32 oSel).toNat + h.N ≤ 2 ^ 32 := by rw [hg.scr_lt (by decide)]; pomega
  obtain fDig : (scr + BitVec.ofNat 32 oDig).toNat + h.N ≤ 2 ^ 32 := by rw [hg.scr_lt (by decide)]; pomega
  obtain dSD : (sR scr oSel h.N).Disjoint (sR scr oDig h.N) := Geo.sep (by pomega) (by pomega) (by pomega)
  obtain rSel : ∀ σ s, Ctx L scr σ s → InRegions (s.rd ++ s.wr) (sa scr oSel) h.N := fun σ s hc => hg.rd hc.st (by pomega)
  obtain rDigR : ∀ σ s, Ctx L scr σ s → InRegions (s.rd ++ s.wr) (sa scr oDig) h.N := fun σ s hc => hg.rd hc.st (by pomega)
  obtain rDig : ∀ σ s, Ctx L scr σ s → InRegions s.wr (sa scr oDig) h.N := fun σ s hc => hg.wr hc.st (by pomega)
  obtain wDig : ∃ R ∈ L.W, Region.Sub (sR scr oDig h.N) R := hg.inW (by pomega)
  obtain tDig : Region.Disjoint ⟨L.fr sS, 4⟩ (sR scr oDig h.N) := hg.slot ok (by pomega) (by rw [hg.F]; decide)
  let F₁ : State → State → Prop := fun σ s => (Ctx L scr σ s ∧ X σ s.mem ∧ s.gpr .r0 = scr + BitVec.ofNat 32 oSel ∧
    s.gpr .r1 = scr + BitVec.ofNat 32 oDig) ∧ s.syms = σ.syms
  refine VP.seq (G := F₁)
    (VP.syms (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.st.sp.trans h₂.1.st.sp.symm) fun σ s ⟨hc, hx⟩ => ?_)) ?_
  · have hw : WP isa (.block outSet) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = scr + BitVec.ofNat 32 oSel ∧ t.gpr .r1 = scr + BitVec.ofNat 32 oDig := by
      prun [outSet, atS, sp0, ld, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.slotS,
        movw_val (show oSel < 2 ^ 16 by decide), movw_val (show oDig < 2 ^ 16 by decide)]
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0, r1⟩ => ⟨hc.regs rd wr sp m, m ▸ hx, r0, r1⟩
  refine htcall_vp hg (F := F₁) (fun σ s hs => ⟨hs.1.1, hs.2, (hX σ _ hs.1.2.1).1⟩)
    (fun σ s v ⟨⟨hc, hx, r0, r1⟩, sy⟩ => ⟨⟨Ctx.setReg_iff.mpr hc, hx, by
      simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte]; exact r0, by
      simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte]; exact r1⟩, sy⟩) hR (k := 4) (by decide) hne
    (fun σ s hs => let T := (hX σ _ hs.1.2.1).2; ⟨T.m4, T.d⟩) ?_
  -- The call of the digest, by its contract.
  let rd : List Region := [⟨State.addr (scr + BitVec.ofNat 32 oSel), h.N⟩]
  let wr : List Region := [⟨State.addr (scr + BitVec.ofNat 32 oDig), h.N⟩]
  obtain c0 : ∀ s : State, s.gpr .r0 = scr + BitVec.ofNat 32 oSel → s.callEntry.gpr .r0 = scr + BitVec.ofNat 32 oSel :=
    fun s r0 => (State.callEntry_gpr _ (by decide)).trans r0
  obtain c1 : ∀ s : State, s.gpr .r1 = scr + BitVec.ofNat 32 oDig → s.callEntry.gpr .r1 = scr + BitVec.ofNat 32 oDig :=
    fun s r1 => (State.callEntry_gpr _ (by decide)).trans r1
  obtain pre : ∀ σ s, F₁ σ s → (MdHashTable.Arm.digestK h.md).pre (s.callEntry.withRegions rd wr) := by
    rintro σ s ⟨⟨_, _, r0, r1⟩, _⟩
    simp only [MdHashTable.Arm.digestK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      c0 s r0, c1 s r1, rd, wr]
    exact ⟨trivial, trivial, fSel, fDig, by rw [aSel, aDig]; exact dSD⟩
  obtain cov : ∀ σ s, F₁ σ s → Covers (rd ++ wr) (s.rd ++ s.wr) ∧ Covers wr s.wr := by
    rintro σ s ⟨⟨hc, _⟩, _⟩
    refine ⟨?_, ?_⟩
    · simp only [rd, wr, List.cons_append, List.nil_append]; rw [aSel, aDig]
      exact Covers.cons (Covers.one (rSel σ s hc)) (Covers.cons (Covers.one (rDigR σ s hc)) Covers.nil)
    · simp only [wr]; rw [aDig]; exact Covers.one (rDig σ s hc)
  refine VP.of_ct (fun _ _ => RelCT.call (k := MdHashTable.Arm.digestK h.md) (fun _ hp => MdHashTable.Arm.digest_ok h.ok.out hp)
    (MdHashTable.Arm.digest_ct h.outCk) rd wr fun s₁ s₂ ⟨h₁, h₂⟩ => ⟨pre _ _ h₁, pre _ _ h₂, ?_, (cov _ _ h₁).1,
      (cov _ _ h₁).2, (cov _ _ h₂).1, (cov _ _ h₂).2⟩) fun σ s hs => ?_
  · obtain ⟨⟨_, _, a0, a1⟩, _⟩ := h₁
    obtain ⟨⟨_, _, b0, b1⟩, _⟩ := h₂
    simp only [MdHashTable.Arm.digestK, State.withRegions_gpr, c0 _ a0, c1 _ a1, c0 _ b0, c1 _ b1]
    exact ⟨trivial, trivial⟩
  obtain ⟨⟨hc, hx, r0, r1⟩, sy⟩ := hs
  obtain hs : F₁ σ s := ⟨⟨hc, hx, r0, r1⟩, sy⟩
  refine WP.mono_syms (WP.callCalls (k := MdHashTable.Arm.digestK h.md) (fun _ hp => MdHashTable.Arm.digest_ok h.ok.out hp)
    (pre σ s hs) (cov σ s hs).1 (cov σ s hs).2 (fun s' rd' wr' sp' fr _ _ hpost => ?_) rfl) fun s' hq sy' => ⟨hq, sy'.trans sy⟩
  simp only [MdHashTable.Arm.digestK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0 s r0,
    c1 s r1, aSel, aDig] at hpost
  simp only [wr] at fr
  rw [aDig] at fr
  exact ⟨hc.write fr (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact wDig)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact tDig) rd' wr' sp', s.mem, hx, fr, hpost⟩

/-- A byte of our part of `scratch` after bytes are written there. -/
theorem sa_writeBytes (scr : BitVec 32) (m : Mem) {o i : Nat} {xs : List Byte} (hi : i < xs.length)
    (ho : o + i < 2 ^ 64) : VG.WriteBytes.writeBytes m (sa scr o) xs (sa scr (o + i)) = xs.getD i 0 := by
  simp only [VG.WriteBytes.writeBytes, sa, Offset.sub_toNat _ (Nat.le_add_right o i) ho, Nat.add_sub_cancel_left,
    hi, ↓reduceIte]

/-- `ctHash`: the digest of the message in `Y`, of a length in its slot,
padded in `nbm` blocks. -/
theorem ctHash_vp (hg : Geo L scr) {f : MdFns} {dn : String} {j : Nat} {ai ac ad : BitVec 32}
    (hj : j < L.argv.length) (hoff : arg j < 4096)
    (hR : ∃ R ∈ L.ro, ∀ o, o + 4 ≤ 44 → R.Contains (tA (L.argv.getD j 0) o) 4)
    (hne : f.init ≠ [] ∧ f.comp ≠ [] ∧ f.dig ≠ []) {nbm : Nat} (hnb : nbm * h.B ≤ 2048) (hnb0 : 0 < nbm)
    {msg : State → List Byte} (hfit : ∀ σ, (msg σ).length + 1 + h.L ≤ nbm * h.B) {Inv : State → Mem → Prop}
    (hI : ∀ σ m m', Inv σ m → Frame (ctW h L scr (nbm * h.B)) m m' → Inv σ m')
    (hsl : ∀ σ m, Inv σ m → m.readW (L.fr sL) 32 = BitVec.ofNat 32 (msg σ).length)
    (hsn : ∀ σ m, Inv σ m → m.readW (L.fr sNb) 32 = BitVec.ofNat 32 nbm)
    (htab : ∀ σ m, Inv σ m → HTab h dn f (L.argv.getD j 0) ai ac ad σ) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ ∀ i < nbm * h.B, s.mem (sa scr (oY + i)) = (msg σ).getD i 0) ∧
        s.syms = σ.syms)
      (ctHash f h.sh j)
      (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧
        ∀ i < h.D, s.mem (sa scr (oDig + i)) = (h.ok.SH.H.hash (msg σ)).getD i 0) ∧ s.syms = σ.syms) := by
  have hso := h.so_le
  have hN := h.N_le
  have hB := h.B_le
  have hB64 := h.B_ge
  have hL := h.L_le
  have hNL := h.NL
  have hDN := h.D_le
  have fit := hg.fit
  obtain hB0 : 0 < h.B := by omega_using [hB64]
  obtain hLB : h.L < h.B := by have := h.D_pos; omega_using [hB64, hL]
  obtain ⟨σ', ok⟩ := hg.ok
  obtain hIs : ∀ rs : List Region, (∀ r ∈ rs, r ∈ ctW h L scr (nbm * h.B)) →
      ∀ σ m m', Inv σ m → Frame rs m m' → Inv σ m' :=
    fun rs hs σ m m' hi hf => hI σ m m' hi (Frame.subset hf hs)
  obtain hq : ∀ σ, ((msg σ).length + h.L) / h.B < nbm := fun σ =>
    (Nat.div_lt_iff_lt_mul hB0).2 (by have := hfit σ; omega_using [this])
  obtain hℓ : ∀ σ, (msg σ).length < 2048 := fun σ => by have := hfit σ; omega_using [hnb, this]
  let p := L.argv.getD j 0
  obtain tS : ∀ o n, o + n ≤ oRsa → (slotR L sTab).Disjoint (sR scr o n) := fun o n h' => sTab_sep hg h'
  obtain tB : (slotR L sTab).Disjoint (slotR L sBi) := Lay.fr_sep (by decide) (by decide) (by decide)
  show VP _ (.seq (initPart f j) (.seq (lenPart h.sh) (.seq (padPart h.sh) (.seq (compLoop f h.sh) (outPart f))))) _
  -- the table to its slot, the hash value initialized
  refine VP.seq (init_vp h hg hj hoff hR hne.1
    (Inv := fun σ m => Inv σ m ∧ ∀ i < nbm * h.B, m (sa scr (oY + i)) = (msg σ).getD i 0)
    (fun σ m m' ⟨hi, hy⟩ hf => ⟨hIs _ (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp) σ m m' hi hf,
      sbytes_keep hf (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact Geo.sep (by pomega) (by pomega) (by pomega)
        · exact hg.low ok (by pomega)
        · exact (tS _ _ (by pomega)).symm) (by pomega) hy⟩)
    fun σ m hm => htab σ m hm.1) ?_
  -- the length field
  refine VP.seq ((VP.syms (lenBlk_vp h hg (ℓ := fun σ => (msg σ).length) (Inv := fun σ m =>
      ((Inv σ m ∧ ∀ i < nbm * h.B, m (sa scr (oY + i)) = (msg σ).getD i 0) ∧ m.readW (L.fr sTab) 32 = p) ∧
        h.md.stateAt m (sa scr oSt) = h.ok.iv)
    (fun σ m m' ⟨⟨⟨hi, hy⟩, ht⟩, he⟩ hf => ⟨⟨⟨hIs _ (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; simp) σ m m' hi hf,
      sbytes_keep hf (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)) (by pomega) hy⟩,
      slot_keep hf (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact tS _ _ (by pomega)) ht⟩,
      (stateAt_keep h hf fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)).trans he⟩)
    fun σ => by have := hℓ σ; omega_using [this])).mono
      (fun σ s ⟨⟨hc, ⟨hi, ht⟩, he⟩, sy⟩ => ⟨⟨hc, ⟨⟨hi, ht⟩, he⟩, hsl σ _ hi.1⟩, sy⟩) fun _ _ h => h) ?_
  -- the padding
  refine VP.seq ((VP.syms (pad_vp h hg hnb hnb0 hfit (Inv := fun σ m => (Inv σ m ∧ m.readW (L.fr sTab) 32 = p) ∧
      h.md.stateAt m (sa scr oSt) = h.ok.iv)
    (fun σ m m' ⟨⟨hi, ht⟩, he⟩ hf => ⟨⟨hIs _ (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; simp) σ m m' hi hf, slot_keep hf (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr; exact tS _ _ (by pomega)) ht⟩,
      (stateAt_keep h hf fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)).trans he⟩)
    (fun σ m hi => hsl σ m hi.1.1) (fun σ m hi => hsn σ m hi.1.1))).mono
      (fun σ s ⟨⟨hc, ⟨⟨⟨hi, hy⟩, ht⟩, he⟩, hlb⟩, sy⟩ => ⟨⟨hc, ⟨⟨hi, ht⟩, he⟩, hlb, hy⟩, sy⟩) fun _ _ h => h) ?_
  -- every block compressed
  refine VP.seq ((compLoop_vp h hg hR hne.2.1 (dn := dn) (ai := ai) (ad := ad) hnb hnb0 (ℓ := fun σ => (msg σ).length)
    (yv := fun σ i => padY h.B h.L (msg σ) (h.md.lenBytes (msg σ).length) i) hq hℓ
    (Inv := fun σ m => Inv σ m ∧ m.readW (L.fr sTab) 32 = p)
    (fun σ m m' ⟨hi, ht⟩ hf => ⟨hIs _ (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp) σ m m' hi hf, slot_keep hf (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact tS _ _ (by pomega)
          · exact tS _ _ (by pomega)
          · exact tS _ _ (by pomega)
          · exact tB) ht⟩)
    (fun σ m hi => hsl σ m hi.1) (fun σ m hi => hsn σ m hi.1) (fun σ m hi => ⟨hi.2, htab σ m hi.1⟩)).mono
      (fun σ s ⟨⟨hc, ⟨hi, he⟩, hy⟩, sy⟩ => ⟨⟨hc, hi, hy, he⟩, sy⟩) fun _ _ h => h) ?_
  -- the digest
  refine (out_vp h hg hR hne.2.2 (X := fun σ m => (Inv σ m ∧ m.readW (L.fr sTab) 32 = p) ∧ h.md.stateAt m (sa scr oSel) =
      h.md.compressList h.ok.iv (ylist (fun i => padY h.B h.L (msg σ) (h.md.lenBytes (msg σ).length) i) (nbm * h.B))
        (((msg σ).length + h.L) / h.B + 1)) fun σ m hm => ⟨hm.1.2, htab σ m hm.1.1⟩).mono (fun _ _ h => h)
      fun σ s ⟨⟨hc, m₀, ⟨⟨hi, _⟩, he⟩, hf, hm⟩, sy⟩ => ?_
  refine ⟨⟨hc, hIs _ (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; simp) σ _ _ hi hf, fun i hi => ?_⟩, sy⟩
  obtain hl := h.md.digest_length (h.md.stateAt m₀ (sa scr oSel))
  rw [hm, sa_writeBytes scr m₀ (by omega_using [hDN, hi, hl]) (by pomega), he, h.ok.hash]
  obtain hq1 : ((msg σ).length + h.L) / h.B + 1 ≤ nbm := hq σ
  obtain key : h.md.compressList h.ok.iv
      (ylist (fun i => padY h.B h.L (msg σ) (h.md.lenBytes (msg σ).length) i) (nbm * h.B))
        (((msg σ).length + h.L) / h.B + 1) =
      h.md.compressList h.ok.iv (h.md.pad (msg σ)) ((h.md.pad (msg σ)).length / h.B) := by
    rw [RsaPss.pad_length h.md _ hB0 hLB, Nat.mul_div_cancel_left _ hB0]
    refine h.md.compressList_congr fun j hj => ?_
    obtain hT : j < nbm * h.B := by
      have := Nat.mul_le_mul_left h.B hq1
      rw [Nat.mul_comm h.B nbm] at this
      omega_using [hj, this]
    rw [ylist_getD hT, padY_eq hB0 hLB _ _ hj, RsaPss.pad_getD h.md _ hB0 hLB hj]
  rw [key, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rfl

end VG.Proof.RsaPss.Arm

end

end


/-!
# RSASSA-PSS signing on ARMv7: `H = Hash(M')`

When everything fits (`E0`): `M' = 0x00 ×8 ‖ mHash ‖ salt` in `Y`
(`yDig_vp`, `salt_vp`), its length and blocks to their slots (`lenSet_vp`),
and its hash `H` at `oDig` (`hash_vp`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm.Sg

open VG VG.Arm VG.Impl.RsaPss.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.X25519.Arm (dpVal)

variable (h : PssHash)

/-- The modulus' first byte, as a word; `dbLen`. -/
abbrev xB (P : EP) : BitVec 32 := (n0 P).setWidth 32
abbrev dbN (P : EP) : Nat := P.K - lo P - h.D - 1

/-- The slots of the encoding's parameters. -/
abbrev Bm (P : EP) (m : Mem) : Prop :=
  m.readW ((P.lay h.D).fr sC) 32 = cW (xB P) ∧ m.readW ((P.lay h.D).fr sLo) 32 = BitVec.ofNat 32 (lo P) ∧
    m.readW ((P.lay h.D).fr sDb) 32 = BitVec.ofNat 32 (dbN h P)

/-- What the encoding keeps. -/
abbrev Kp (P : EP) (σ : State) (m : Mem) : Prop := In h.D P σ ∧ fits h P ∧ Bm h P m

/-- When everything fits. -/
abbrev E0 (P : EP) (σ s : State) : Prop := Ctx (P.lay h.D) P.scr σ s ∧ Kp h P σ s.mem

/-- What misses the slots of the parameters. -/
abbrev Away3 (L : Lay) (r : Region) : Prop :=
  (slotR L sC).Disjoint r ∧ (slotR L sLo).Disjoint r ∧ (slotR L sDb).Disjoint r

theorem Kp.keep {P : EP} {σ : State} {m m' : Mem} {rs : List Region} (hk : Kp h P σ m) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Away3 (P.lay h.D) r) : Kp h P σ m' :=
  ⟨hk.1, hk.2.1, slot_keep hf (fun r hr => (hd r hr).1) hk.2.2.1, slot_keep hf (fun r hr => (hd r hr).2.1) hk.2.2.2.1,
    slot_keep hf (fun r hr => (hd r hr).2.2) hk.2.2.2.2⟩

theorem away3_scr {L : Lay} {scr : BitVec 32} (hg : Geo L scr) {o n : Nat} (ho : o + n ≤ oRsa) :
    Away3 L (sR scr o n) := by
  obtain ⟨σ', ok⟩ := hg.ok
  exact ⟨hg.slot ok ho (by rw [hg.F]; decide), hg.slot ok ho (by rw [hg.F]; decide),
    hg.slot ok ho (by rw [hg.F]; decide)⟩

theorem away3_slot {L : Lay} {d : Nat} (hd : d + 4 ≤ frameBytes)
    (h₁ : (d + 4 ≤ sLo ∨ sDb + 4 ≤ d) ∧ (d + 4 ≤ sC ∨ sC + 4 ≤ d)) : Away3 L (slotR L d) := by
  have e1 : sLo = 84 := rfl
  have e2 : sC = 108 := rfl
  have e3 : sDb = 88 := rfl
  exact ⟨slotSep (by decide) hd (by omega_using [h₁]), slotSep (by decide) hd (by omega_using [h₁, e1, e3]), slotSep (by decide) hd (by omega_using [h₁, e1, e3])⟩

theorem away3_ctW {L : Lay} {scr : BitVec 32} (hg : Geo L scr) {T : Nat} (hT : T ≤ 2048) :
    ∀ r ∈ ctW h L scr T, Away3 L r := fun r hr =>
  ⟨ctW_slot h hg hT (by decide) (by decide) r hr, ctW_slot h hg hT (by decide) (by decide) r hr,
    ctW_slot h hg hT (by decide) (by decide) r hr⟩

/-- Everything fits, and the parameters are in their slots. -/
theorem e0_of {P : EP} {σ s : State} (hc : C1 h P σ s) (e : isa.eval .ne s = some false) : E0 h P σ s := by
  obtain ⟨hc, hi, sc, sl, sd, z⟩ := hc
  obtain hz : s.z = true := by
    rw [VG.Proof.X25519.Arm.eval_ne] at e
    simpa using e
  obtain hf : fits h P := of_decide_eq_true (z ▸ hz)
  refine ⟨hc, hi, hf, sc, sl, ?_⟩
  rw [sd, dbW_byte]
  have : lo P ≤ 1 := by unfold lo; split <;> omega_using []
  rw [Offset.ofNat_sub_ofNat (show lo P ≤ P.K by omega), Offset.ofNat_sub_ofNat (by omega)]
  congr 1

/-- The digest, a buffer the body only reads. -/
theorem dig_buf {P : EP} (hP : ∃ σ, In h.D P σ) : RBuf (P.lay h.D) P.dig h.D := by
  obtain ⟨σ, hi⟩ := hP
  obtain hf := hi.ok.fits (P.DIG h.D) (by simp)
  simp only [Proof.X25519.Arm.addr_toNat] at hf
  obtain hD : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  exact ⟨hf, by omega_using [hD], ⟨P.DIG h.D, by simp, Region.contains_self _ _⟩⟩

/-- `M'`. -/
abbrev Mp (P : EP) (σ : State) : List Byte := Spec.RsaPss.zeros 8 ++ digB h P σ ++ saltB P σ

/-- `Y` before and after the salt. -/
abbrev Y1 (P : EP) (σ : State) (m : Mem) : Prop :=
  ∀ i < 2048, m (sa P.scr (oY + i)) = (Spec.RsaPss.zeros 8 ++ digB h P σ).getD i 0
abbrev Y2 (P : EP) (σ : State) (m : Mem) : Prop := ∀ i < 2048, m (sa P.scr (oY + i)) = (Mp h P σ).getD i 0

/-- `Y` cleared, and the digest after 8 zeros, its length from the table
`hash`. -/
theorem yDig_sg {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) (hP : ∃ σ, In h.D P σ) :
    VP (E0 h P) (yDigV 16 22) (fun σ s => E0 h P σ s ∧ Y1 h P σ s.mem) := by
  obtain ⟨σ₀, hi₀⟩ := hP
  have hg := hi₀.geo
  obtain ⟨σ', ok⟩ := hg.ok
  have hDl : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  have hD0 := h.D_pos
  have fit := hg.fit
  have hD := dig_buf h ⟨σ₀, hi₀⟩
  have hsepD : ∀ o n, o + n ≤ oRsa → Region.Disjoint ⟨State.addr P.dig, h.D⟩ (sR P.scr o n) :=
    fun o n hon => (hg.ro ok hon (R := P.DIG h.D) (by simp)).symm
  have hro : ∀ σ s, Ctx (P.lay h.D) P.scr σ s → ∀ i < h.D, s.mem (byteAt P.dig i) = (digB h P σ).getD i 0 :=
    fun σ s hc i hi => by
      have e : Spec.Rsa.bytesAt s.mem (State.addr P.dig) h.D = Spec.Rsa.bytesAt σ.mem (State.addr P.dig) h.D :=
        hc.st.ro (R := P.DIG h.D) (by simp)
      show s.mem (State.addr P.dig + BitVec.ofNat 64 i) = (Spec.Rsa.bytesAt σ.mem (State.addr P.dig) h.D).getD i 0
      rw [← e, RsaPkcs1Sig.Arm.bytesAt_getD hi]
  have hX : ∀ σ m m', Kp h P σ m → Frame [sR P.scr oY 2048] m m' → Kp h P σ m' := fun σ m m' hk hf =>
    hk.keep h hf fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact away3_scr hg (by decide)
  have hX' : ∀ σ m m' o n, Kp h P σ m → oY ≤ o → o + n ≤ oY + 2048 → Frame [sR P.scr o n] m m' → Kp h P σ m' :=
    fun σ m m' o n hx h₁ h₂ hf => hX σ m m' hx (Frame.sub hf fun r hr => ⟨sR P.scr oY 2048, by simp, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ h₁ h₂⟩)
  show VP _ (.seq (.block clrY) (.seq Impl.Bignum.Arm.maskBytes (.seq (.block (cpDigV 16 22))
    (.seq (.block cpDigVD) Impl.Bignum.Arm.copyBytes)))) _
  refine VP.seq (G := fun σ s => Ctx (P.lay h.D) P.scr σ s ∧ Kp h P σ s.mem ∧ s.gpr .r0 = P.scr + BitVec.ofNat 32 oY ∧
      s.gpr .r2 = 0 ∧ s.gpr .lr = BitVec.ofNat 32 2048)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.st.sp.trans h₂.1.st.sp.symm) fun σ s ⟨hc, hx⟩ => ?_)
    (VP.seq (G := fun σ s => Ctx (P.lay h.D) P.scr σ s ∧ Kp h P σ s.mem ∧
        ∀ i < 2048, s.mem (byteAt (P.scr + BitVec.ofNat 32 oY) i) = 0)
      (zero_vp (hg.wbuf (o := oY) (n := 2048) (by decide) (by decide)) (by decide)
        fun σ m m' hx hf => hX σ m m' hx (by rwa [hg.addr (by decide)] at hf))
    (VP.seq (G := fun σ s => (Ctx (P.lay h.D) P.scr σ s ∧ (Kp h P σ s.mem ∧ (∀ i < 8, s.mem (sa P.scr (oY + i)) = 0) ∧
        YZ P.scr (8 + h.D) s.mem) ∧ s.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8) ∧ s.gpr .r1 = P.dig ∧
        s.gpr .lr = P.hd ∧ ∀ i < h.D, s.mem (byteAt P.dig i) = (digB h P σ).getD i 0) ∧ s.gpr .r12 = P.B)
      (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.st.sp.trans h₂.1.st.sp.symm) fun σ s ⟨hc, hx, hz⟩ => ?_)
    (VP.seq (G := fun σ s => Ctx (P.lay h.D) P.scr σ s ∧ (Kp h P σ s.mem ∧ (∀ i < 8, s.mem (sa P.scr (oY + i)) = 0) ∧
        YZ P.scr (8 + h.D) s.mem) ∧ s.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8) ∧ s.gpr .r1 = P.dig ∧
        s.gpr .lr = BitVec.ofNat 32 h.D ∧ ∀ i < h.D, s.mem (byteAt P.dig i) = (digB h P σ).getD i 0)
      (tabD_vp h Q (rest := []) ⟨_, by taint_decide⟩
        (fun σ s ⟨⟨hc, ⟨hk, _⟩, _, _, lr, _⟩, r12⟩ => ⟨hc.st, hk.1, lr, r12⟩)
        fun σ s ⟨⟨hc, hx, r0, r1, _, hd⟩, _⟩ => WP.block_nil ⟨Ctx.setReg_iff.mpr hc, hx,
          by simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte, r0],
          by simp only [VG.Arm.RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte, r1],
          by simp only [VG.Arm.RegUpd.gpr_setReg, ↓reduceIte], hd⟩)
      ((copy_vp (hg.wbuf (o := oY + 8) (n := h.D) (by pomega) hD0) hD
        (by rw [hg.addr (by pomega)]; exact hsepD _ _ (by pomega)) hD0 (f := fun σ i => (digB h P σ).getD i 0)
        (Inv := fun σ m => Kp h P σ m ∧ (∀ i < 8, m (sa P.scr (oY + i)) = 0) ∧ YZ P.scr (8 + h.D) m)
        fun σ m m' ⟨hx, h8, hz⟩ hf => ?_).mono (fun _ _ h => h) fun σ s ⟨hc, ⟨hx, h8, hz⟩, hy⟩ =>
          ⟨⟨hc, hx⟩, fun i hi => ?_⟩))))
  · have hw : WP isa (.block clrY) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = P.scr + BitVec.ofNat 32 oY ∧ t.gpr .r2 = 0 ∧ t.gpr .lr = BitVec.ofNat 32 2048 := by
      prun [clrY, atS, sp0, ld, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.slotS,
        movw_val (show oY < 2 ^ 16 by decide), movw_val (show 2048 < 2 ^ 16 by decide)]
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0, r2, lr⟩ => ⟨hc.regs rd wr sp m, m ▸ hx, r0, r2, lr⟩
  · obtain ⟨a16, r16, v16⟩ := argAt hx.1 hc.st (j := 16) (by decide)
    replace v16 : s.mem.readW ((P.lay h.D).fr (arg 16)) 32 = P.dig := v16
    obtain ⟨a22, r22, v22⟩ := argAt hx.1 hc.st (j := 22) (by decide)
    replace v22 : s.mem.readW ((P.lay h.D).fr (arg 22)) 32 = P.hd := v22
    have hw : WP isa (.block (cpDigV 16 22)) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
        t.sp = s.sp ∧ t.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8) ∧ t.gpr .r1 = P.dig ∧
        t.gpr .lr = P.hd ∧ t.gpr .r12 = P.B := by
      prun [cpDigV, atS, sp0, ld, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.slotS, a16, r16, v16, a22, r22, v22, arg_lt,
        movw_val (show oY + 8 < 2 ^ 16 by decide)]
    refine WP.mono hw fun t ⟨m, rd, wr, sp, r0, r1, lr, r12⟩ =>
      ⟨⟨hc.regs rd wr sp m, ⟨m ▸ hx, fun i hi => ?_, fun i hi => ?_⟩, r0, r1, lr, fun i hi => m ▸ hro σ s hc i hi⟩, r12⟩
    · rw [m, ← hg.byteAt_scr (by pomega)]; exact hz i (by omega_arith)
    · rw [m, show oY + (8 + h.D) + i = oY + (8 + h.D + i) by omega_arith, ← hg.byteAt_scr (by pomega)]
      exact hz _ (by omega_arith)
  · rw [hg.addr (by pomega)] at hf
    refine ⟨hX' σ m m' _ _ hx (by pomega) (by pomega) hf, sbytes_keep hf (fun r hr => ?_) (by pomega) h8,
      sbytes_keep hf (fun r hr => ?_) (by pomega) hz⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)
    · simp only [List.mem_singleton] at hr; subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)
  · rw [RsaPss.getD_app]
    simp only [RsaPss.zeros_length]
    by_cases h1 : i < 8
    · rw [ite_eq_left h1, RsaPss.zeros_getD]; exact h8 i h1
    rw [ite_eq_right h1]
    by_cases h2 : i < 8 + h.D
    · rw [← hy (i - 8) (by omega_arith), hg.byteAt_scr (by pomega), show oY + 8 + (i - 8) = oY + i by omega_arith]
    · rw [getD_ge (by simp only [digB, RsaPkcs1Sig.Arm.bytesAt_length]; omega_arith),
        show oY + i = oY + (8 + h.D) + (i - (8 + h.D)) by omega_arith]
      exact hz _ (by omega_arith)

theorem salt_buf {P : EP} (hP : ∃ σ, In h.D P σ) : RBuf (P.lay h.D) P.salt P.sl := by
  obtain ⟨σ, hi⟩ := hP
  obtain hf := hi.ok.fits P.SALT (by simp)
  simp only [Proof.X25519.Arm.addr_toNat] at hf
  exact ⟨hf, hi.sl32, ⟨P.SALT, by simp, Region.contains_self _ _⟩⟩

theorem salt_at {P : EP} {σ s : State} (hc : Ctx (P.lay h.D) P.scr σ s) {i : Nat} (hi : i < P.sl) :
    s.mem (byteAt P.salt i) = (saltB P σ).getD i 0 := by
  obtain e : Spec.Rsa.bytesAt s.mem (State.addr P.salt) P.sl = Spec.Rsa.bytesAt σ.mem (State.addr P.salt) P.sl :=
    hc.st.ro (R := P.SALT) (by simp)
  show s.mem (State.addr P.salt + BitVec.ofNat 64 i) = (Spec.Rsa.bytesAt σ.mem (State.addr P.salt) P.sl).getD i 0
  rw [← e, RsaPkcs1Sig.Arm.bytesAt_getD hi]

/-- The salt after the digest. -/
theorem salt_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) (hP : ∃ σ, In h.D P σ) :
    VP (fun σ s => E0 h P σ s ∧ Y1 h P σ s.mem)
      (.seq (.block cpSalt) (.seq (.block fxSaltD) (.ite .eq (.block []) Impl.Bignum.Arm.copyBytes)))
      (fun σ s => E0 h P σ s ∧ Y2 h P σ s.mem) := by
  obtain ⟨σ₀, hi₀⟩ := hP
  have hg := hi₀.geo
  obtain ⟨σ', ok⟩ := hg.ok
  obtain hD : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  have hK := hi₀.k1024
  by_cases hf : fits h P
  swap
  · exact VP.empty fun σ s h' => hf h'.1.2.2.1
  obtain hsl : P.sl + h.D + 2 ≤ P.K := by have := hf.2; omega_arith
  refine VP.seq (G := fun σ s => ((E0 h P σ s ∧ Y1 h P σ s.mem) ∧ s.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8) ∧
      s.gpr .r1 = P.salt ∧ s.gpr .lr = BitVec.ofNat 32 P.sl) ∧ s.gpr .r2 = P.hd ∧ s.gpr .r12 = P.B)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm) fun σ s ⟨⟨hc, hk⟩, hy⟩ => ?_)
    (VP.seq (G := fun σ s => (E0 h P σ s ∧ Y1 h P σ s.mem) ∧ s.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8 + h.D) ∧
      s.gpr .r1 = P.salt ∧ s.gpr .lr = BitVec.ofNat 32 P.sl ∧ s.z = decide (P.sl = 0))
    (tabD_vp h Q ⟨_, by taint_decide⟩ (fun σ s ⟨⟨⟨⟨hc, hk⟩, _⟩, _⟩, r2, r12⟩ => ⟨hc.st, hk.1, r2, r12⟩)
      fun σ s ⟨⟨⟨⟨hc, hk⟩, hy⟩, r0, r1, lr⟩, _, _⟩ => ?_)
    (VP.ite (fun _ _ _ _ h₁ h₂ => by rw [VG.Proof.X25519.Arm.eval_eq, VG.Proof.X25519.Arm.eval_eq, h₁.2.2.2.2,
      h₂.2.2.2.2]) (VP.block_nil fun σ s ⟨⟨⟨⟨hc, hk⟩, hy⟩, _, _, _, z⟩, e⟩ => ⟨⟨hc, hk⟩, fun i hi => ?_⟩) ?_))
  · obtain ⟨a17, r17, v17⟩ := argAt hk.1 hc.st (j := 18) (by decide)
    obtain ⟨a18, r18, v18⟩ := argAt hk.1 hc.st (j := 19) (by decide)
    obtain ⟨a22, r22, v22⟩ := argAt hk.1 hc.st (j := 22) (by decide)
    replace v22 : s.mem.readW ((P.lay h.D).fr (arg 22)) 32 = P.hd := v22
    obtain hw : WP isa (.block cpSalt) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8) ∧ t.gpr .r1 = P.salt ∧
        t.gpr .lr = BitVec.ofNat 32 P.sl ∧ t.gpr .r2 = P.hd ∧ t.gpr .r12 = P.B := by
      prun [cpSalt, atS, sp0, ld, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.slotS, a17, r17, v17, a18, r18, v18,
        a22, r22, v22, arg_lt, movw_val (show oY + 8 < 2 ^ 16 by decide)]
      exact ⟨rfl, rfl⟩
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0, r1, lr, r2, r12⟩ =>
      ⟨⟨⟨⟨hc.regs rd wr sp m, m ▸ hk⟩, m ▸ hy⟩, r0, r1, lr⟩, r2, r12⟩
  · obtain hz0 : ∀ y : BitVec 32, y - 0 = y := fun y => BitVec.sub_zero y
    obtain hw : WP isa (.block [.dp .add .r0 .r0 (.reg .r2), .cmp .lr (.imm 0)]) (s.setReg .r2 (BitVec.ofNat 32 h.D))
        fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = P.scr + BitVec.ofNat 32 (oY + 8 + h.D) ∧ t.gpr .r1 = P.salt ∧
        t.gpr .lr = BitVec.ofNat 32 P.sl ∧ t.z = decide (P.sl = 0) := by
      prun [r0, r1, lr, hz0, BitVec.add_assoc, BitVec.ofNat_add_ofNat, VG.Proof.X25519.Arm.ofNat_beq_zero hk.1.sl32]
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0, r1, lr, z⟩ => ⟨⟨⟨hc.regs rd wr sp m, m ▸ hk⟩, m ▸ hy⟩, r0, r1, lr, z⟩
  · have h0 : P.sl = 0 := by
      rw [VG.Proof.X25519.Arm.eval_eq, z] at e; simpa using e
    rw [hy i hi]
    simp [Mp, saltB, h0, Spec.Rsa.bytesAt]
  · by_cases h0 : P.sl = 0
    · exact VP.empty fun σ s ⟨⟨_, _, _, _, z⟩, e⟩ => by
        rw [VG.Proof.X25519.Arm.eval_eq, z, decide_eq_true h0] at e; exact absurd e (by decide)
    refine (copy_vp (hg.wbuf (o := oY + 8 + h.D) (n := P.sl) (by pomega) (by omega_arith))
      (salt_buf h ⟨σ₀, hi₀⟩) (by rw [hg.addr (by pomega)]; exact (hg.ro ok (by pomega) (R := P.SALT)
        (by simp)).symm) (by omega_arith) (f := fun σ i => (saltB P σ).getD i 0)
      (Inv := fun σ m => Kp h P σ m ∧ (∀ i < 8 + h.D, m (sa P.scr (oY + i)) = (Spec.RsaPss.zeros 8 ++ digB h P σ).getD i 0) ∧
        YZ P.scr (8 + h.D + P.sl) m) fun σ m m' ⟨hk, h1, h2⟩ hf => ?_).mono
      (fun σ s ⟨⟨⟨⟨hc, hk⟩, hy⟩, r0, r1, lr, _⟩, _⟩ => ⟨hc, ⟨hk, fun i hi => hy i (by omega_arith), fun i hi => ?_⟩, ?_, r1, lr,
        fun i hi => salt_at h hc hi⟩) fun σ s ⟨hc, ⟨hk, h1, h2⟩, hs⟩ => ⟨⟨hc, hk⟩, fun i hi => ?_⟩
    · rw [hg.addr (by pomega)] at hf
      refine ⟨hk.keep h hf fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact away3_scr hg (by pomega),
        sbytes_keep hf (fun r hr => ?_) (by pomega) h1, sbytes_keep hf (fun r hr => ?_) (by pomega) h2⟩
      · simp only [List.mem_singleton] at hr; subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)
      · simp only [List.mem_singleton] at hr; subst hr; exact Geo.sep (by pomega) (by pomega) (by pomega)
    · rw [show oY + (8 + h.D + P.sl) + i = oY + (8 + h.D + P.sl + i) by omega_arith, hy _ (by omega_arith),
        getD_ge (by simp only [List.length_append, RsaPss.zeros_length, digB, RsaPkcs1Sig.Arm.bytesAt_length]; omega_arith)]
    · rw [r0]
    · have hl : (Spec.RsaPss.zeros 8 ++ digB h P σ).length = 8 + h.D := by
        simp only [List.length_append, RsaPss.zeros_length, digB, RsaPkcs1Sig.Arm.bytesAt_length]
      rw [RsaPss.getD_app, hl]
      by_cases e1 : i < 8 + h.D
      · rw [ite_eq_left e1]; exact h1 i e1
      rw [ite_eq_right e1]
      by_cases e2 : i < 8 + h.D + P.sl
      · rw [← hs (i - (8 + h.D)) (by omega_arith), hg.byteAt_scr (by pomega),
          show oY + 8 + h.D + (i - (8 + h.D)) = oY + i by omega_arith]
      · rw [getD_ge (l := saltB P σ) (by rw [RsaPkcs1Sig.Arm.bytesAt_length]; omega_arith),
          show oY + i = oY + (8 + h.D + P.sl) + (i - (8 + h.D + P.sl)) by omega_arith]
        exact h2 _ (by omega_arith)

/-- `M'`'s blocks. -/
abbrev nbS (P : EP) : Nat := (P.sl + (8 + h.D) + h.L) / h.B + 1

/-- What `ctHash` keeps, with `M'`'s length and blocks in their slots. -/
abbrev Kh (P : EP) (σ : State) (m : Mem) : Prop :=
  Kp h P σ m ∧ m.readW ((P.lay h.D).fr sL) 32 = BitVec.ofNat 32 (Mp h P σ).length ∧
    m.readW ((P.lay h.D).fr sNb) 32 = BitVec.ofNat 32 (nbS h P)

theorem Mp_length (P : EP) (σ : State) : (Mp h P σ).length = P.sl + (8 + h.D) := by
  simp only [Mp, List.length_append, RsaPss.zeros_length, digB, saltB, RsaPkcs1Sig.Arm.bytesAt_length]; omega_using []

/-- `M'`'s length and blocks, `hLen` from the table `hash`. -/
theorem lenSet_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) :
    VP (fun σ s => E0 h P σ s ∧ Y2 h P σ s.mem)
      (.seq (.block (lenSetV 19 22)) (.seq (.block lenSetVD) (.block (lenSetVE h.sh))))
      (fun σ s => Ctx (P.lay h.D) P.scr σ s ∧ Kh h P σ s.mem ∧ Y2 h P σ s.mem) := by
  refine VP.seq (G := fun σ s => (E0 h P σ s ∧ Y2 h P σ s.mem) ∧
      s.gpr .r0 = BitVec.ofNat 32 P.sl ∧ s.gpr .r1 = P.hd ∧ s.gpr .r12 = P.B)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm) fun σ s ⟨⟨hc, hk⟩, hy⟩ => ?_)
    (VP.seq (G := fun σ s => (E0 h P σ s ∧ Y2 h P σ s.mem) ∧ s.gpr .r0 = BitVec.ofNat 32 (P.sl + h.D + 8))
    (tabD_vp h Q ⟨_, by taint_decide⟩ (fun σ s ⟨⟨⟨hc, hk⟩, _⟩, _, r1, r12⟩ => ⟨hc.st, hk.1, r1, r12⟩)
      fun σ s ⟨⟨⟨hc, hk⟩, hy⟩, r0, _, _⟩ => ?_)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.1.st.sp.trans h₂.1.1.1.st.sp.symm)
      fun σ s ⟨⟨⟨hc, hk⟩, hy⟩, r0⟩ => ?_))
  · obtain ⟨a19, r19, v19⟩ := argAt hk.1 hc.st (j := 19) (by decide)
    replace v19 : s.mem.readW ((P.lay h.D).fr (arg 19)) 32 = BitVec.ofNat 32 P.sl := v19
    obtain ⟨a22, r22, v22⟩ := argAt hk.1 hc.st (j := 22) (by decide)
    replace v22 : s.mem.readW ((P.lay h.D).fr (arg 22)) 32 = P.hd := v22
    obtain hw : WP isa (.block (lenSetV 19 22)) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = BitVec.ofNat 32 P.sl ∧ t.gpr .r1 = P.hd ∧ t.gpr .r12 = P.B := by
      prun [lenSetV, sp0, ld, hc.st.sp, a19, r19, v19, a22, r22, v22, arg_lt]
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0, r1, r12⟩ =>
      ⟨⟨⟨hc.regs rd wr sp m, m ▸ hk⟩, m ▸ hy⟩, r0, r1, r12⟩
  · obtain hw : WP isa (.block [.dp .add .r0 .r0 (.reg .r1), .dp .add .r0 .r0 (.imm 8)])
        (s.setReg .r1 (BitVec.ofNat 32 h.D)) fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        t.gpr .r0 = BitVec.ofNat 32 (P.sl + h.D + 8) := by
      prun [r0, BitVec.ofNat_add_ofNat, dpVal]
      rw [show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, BitVec.ofNat_add_ofNat]
    exact WP.mono hw fun t ⟨m, rd, wr, sp, r0⟩ => ⟨⟨⟨hc.regs rd wr sp m, m ▸ hk⟩, m ▸ hy⟩, r0⟩
  have hg := hk.1.geo
  obtain hD : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  have hL := h.L_le
  have hB := h.B_ge
  have hsl := hk.1.sl32
  obtain hsl2 : P.sl + h.D + 2 ≤ P.K := by have := hk.2.1.2; omega_using [this]
  have hK := hk.1.k1024
  obtain e1 : BitVec.ofNat 32 (P.sl + h.D + 8 + h.L) >>> lgB h.sh =
      BitVec.ofNat 32 ((P.sl + (8 + h.D) + h.L) / h.B) := by
    rw [show P.sl + h.D + 8 + h.L = P.sl + (8 + h.D) + h.L by omega_arith,
      VG.Proof.MdStream.Arm.ofNat_shr (by omega_using [hL, hsl2, hK]), h.pow_lg]
  obtain hw : WP isa (.block (lenSetVE h.sh)) s fun t =>
      t.mem = (s.mem.writeW ((P.lay h.D).fr sL) (BitVec.ofNat 32 (P.sl + h.D + 8))).writeW ((P.lay h.D).fr sNb)
        (BitVec.ofNat 32 (nbS h P)) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
    prun [lenSetVE, sp0, st, mw, hc.st.sp, r0, slotAt hk.1 (d := sL) (by decide),
      slotAt hk.1 (d := sNb) (by decide), hc.st.inFr (d := sL) (n := 4) (by show sL + 4 ≤ frameBytes; decide),
      hc.st.inFr (d := sNb) (n := 4) (by show sNb + 4 ≤ frameBytes; decide),
      movw_val (show lenL h.sh < 2 ^ 16 by show h.L < 2 ^ 16; omega_using [hL]), BitVec.ofNat_add_ofNat, e1, h.lg_range,
      VG.Proof.Pbkdf2.Stream.Arm.ofNat_succ32, dpVal]
  refine WP.mono hw fun t ⟨m, rd, wr, sp⟩ => ?_
  obtain fr : Frame [slotR (P.lay h.D) sL, slotR (P.lay h.D) sNb] s.mem t.mem := by
    rw [m]
    exact (slot_frame _ _ _ _).mono (by simp) |>.trans ((slot_frame _ _ _ _).mono (by simp))
  obtain ⟨σ', ok⟩ := hg.ok
  refine ⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) rd wr sp, ⟨hk.keep h fr fun r hr => ?_, ?_, ?_⟩,
    sbytes_keep fr (fun r hr => ?_) (by pomega) hy⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact slotW hg (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact slotSep (by decide) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact away3_slot (by decide) (by decide)
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32, Mp_length]
    congr 1; omega_arith
  · rw [m, Mem.readW_writeW_self32]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hg.slot ok (by pomega) (by rw [hg.F]; decide)).symm
    · exact (hg.slot ok (by pomega) (by rw [hg.F]; decide)).symm

/-- `H = Hash(M')`, at `oDig`. -/
theorem hash_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) (hP : ∃ σ, In h.D P σ) :
    VP (fun σ s => (Ctx (P.lay h.D) P.scr σ s ∧ Kh h P σ s.mem ∧ Y2 h P σ s.mem) ∧ s.syms = σ.syms) (ctHash f h.sh 22)
      (fun σ s => (E0 h P σ s ∧ Dg h P.scr (Mp h P σ) s.mem) ∧ s.syms = σ.syms) := by
  obtain ⟨σ₀, hi₀⟩ := hP
  have hg := hi₀.geo
  by_cases hf : fits h P
  swap
  · exact VP.empty fun σ s h' => hf h'.1.2.1.1.2.1
  obtain hD : h.D ≤ 64 := by have := h.D_le; have := h.N_le; omega_arith
  have hL := h.L_le
  have hB := h.B_le
  obtain hB0 : 0 < h.B := by have := h.B_ge; omega_using [this]
  obtain hsl2 : P.sl + h.D + 2 ≤ P.K := by have := hf.2; omega_using [this]
  have hK := hi₀.k1024
  obtain q1 := Nat.lt_mul_div_succ (P.sl + (8 + h.D) + h.L) hB0
  obtain q2 := Nat.mul_div_le (P.sl + (8 + h.D) + h.L) h.B
  obtain hT : nbS h P * h.B ≤ 2048 := by
    show ((P.sl + (8 + h.D) + h.L) / h.B + 1) * h.B ≤ 2048
    rw [Nat.succ_mul, Nat.mul_comm]; omega_using [hL, hB, hsl2, hK, q2]
  refine (ctHash_vp h hg (j := 22) (by simp) (arg_lt (by decide)) hi₀.htbl Q.fne (nbm := nbS h P) hT
    (Nat.succ_pos _) (msg := Mp h P) (fun σ => by
      rw [Mp_length]; show _ ≤ ((P.sl + (8 + h.D) + h.L) / h.B + 1) * h.B; rw [Nat.mul_comm]; omega_using [q1])
    (Inv := Kh h P) (fun σ m m' hk hf' => ⟨hk.1.keep h hf' (away3_ctW h hg hT), slot_keep hf'
      (ctW_slot h hg hT (by decide) (by decide)) hk.2.1, slot_keep hf' (ctW_slot h hg hT (by decide) (by decide)) hk.2.2⟩)
    (fun σ m hk => hk.2.1) (fun σ m hk => hk.2.2) (fun σ m hk => Q.ht σ hk.1.1.htabT)).mono
    (fun σ s ⟨⟨hc, hk, hy⟩, sy⟩ => ⟨⟨hc, hk, fun i hi => hy i (by omega_using [hT, hi])⟩, sy⟩)
    fun σ s ⟨⟨hc, hk, hd⟩, sy⟩ => ⟨⟨⟨hc, hk.1⟩, hd⟩, sy⟩

/-- `byClass` over the table `hash` (our argument 22): the code of the class
of `h`'s hash function, from the table's index. The stage before it must not
depend on the registers or flags. -/
theorem byClass_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} {P : EP}
    (Q : TF h g f fg dn P) {F G : State → State → Prop} {b : Sh → Prog isa}
    (hidx : Spec.HashTable.index h.G < 8)
    (hF : ∀ σ s, F σ s → Ctx (P.lay h.D) P.scr σ s ∧ In h.D P σ)
    (hX : ∀ σ s t, F σ s → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr → t.sp = s.sp → t.syms = s.syms → F σ t)
    (hb : VP F (b (ofIdx (clsOf (Spec.HashTable.index h.G)))) G) :
    VP F (byClass b 22) G := by
  have z0 : ∀ i < 8, (BitVec.ofNat 32 i - 0 == 0) = decide (i = 0) := by decide
  have z1 : ∀ i < 8, (BitVec.ofNat 32 i - 1 == 0) = decide (i = 1) := by decide
  have z2 : ∀ i < 8, 2 ≤ i → ((BitVec.ofNat 32 i - 2) >>> 1 - 0 == 0) = decide (i - 2 < 2) := by decide
  generalize hi : Spec.HashTable.index h.G = i at hidx hb
  let F1 : State → State → Prop := fun σ s => F σ s ∧ s.gpr .r1 = BitVec.ofNat 32 i
  have ev : ∀ {A : State → State → Prop} {p : Prop} [Decidable p], ∀ σ₁ σ₂ s₁ s₂,
      (A σ₁ s₁ ∧ s₁.z = decide p) → (A σ₂ s₂ ∧ s₂.z = decide p) → isa.eval .eq s₁ = isa.eval .eq s₂ :=
    fun _ _ _ _ h₁ h₂ => by rw [VG.Proof.X25519.Arm.eval_eq, VG.Proof.X25519.Arm.eval_eq, h₁.2, h₂.2]
  have no : ∀ {A : State → State → Prop} {p : Prop} [Decidable p] {c : Prog isa} (b' : Bool), decide p ≠ b' →
      VP (fun σ s => (A σ s ∧ s.z = decide p) ∧ isa.eval .eq s = some b') c G :=
    fun b' hne => VP.empty fun σ s ⟨⟨_, z⟩, e⟩ => by
      rw [VG.Proof.X25519.Arm.eval_eq, z] at e; exact hne (Option.some.inj e)
  unfold byClass
  refine VP.seq (G := fun σ s => F σ s ∧ s.gpr .r1 = P.hd ∧ s.gpr .r12 = P.B)
    (VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => (hF _ _ h₁).1.st.sp.trans (hF _ _ h₂).1.st.sp.symm)
      fun σ s hs => ?_)
    (VP.seq (G := fun σ s => F1 σ s ∧ s.z = decide (i = 0))
      (tabW_vp h (o := 20) (v := BitVec.ofNat 32 i) (by decide) ⟨_, by taint_decide⟩
        (fun σ s ⟨hs, r1, r12⟩ => ⟨(hF σ s hs).1.st, (hF σ s hs).2, r1, r12⟩)
        (fun σ s ⟨hs, _⟩ => by rw [← hi]; exact (Q.ht σ (hF σ s hs).2.htabT).ix) fun σ s ⟨hs, _, _⟩ => ?_)
      (VP.ite (ev (A := F1)) ?_ (VP.seq (G := fun σ s => (F1 σ s ∧ i ≠ 0) ∧ s.z = decide (i = 1))
        (VP.taint [] ⟨_, by taint_decide⟩ (fun _ _ _ _ _ _ r hr => by simp at hr)
          fun σ s ⟨⟨⟨hs, r1⟩, z0'⟩, e0⟩ => ?_)
        (VP.ite (ev (A := fun σ s => F1 σ s ∧ i ≠ 0)) ?_
          (VP.seq (G := fun σ s => (F1 σ s ∧ 2 ≤ i) ∧ s.z = decide (i - 2 < 2))
            (VP.taint [] ⟨_, by taint_decide⟩ (fun _ _ _ _ _ _ r hr => by simp at hr)
              fun σ s ⟨⟨⟨⟨hs, r1⟩, n0⟩, z1'⟩, e1⟩ => ?_)
            (VP.ite (ev (A := fun σ s => F1 σ s ∧ 2 ≤ i)) ?_ ?_))))))
  · obtain ⟨hc, hin⟩ := hF σ s hs
    obtain ⟨a22, r22, v22⟩ := argAt hin hc.st (j := 22) (by decide)
    replace v22 : s.mem.readW ((P.lay h.D).fr (arg 22)) 32 = P.hd := v22
    have hw : WP isa (.block [sp0, ld .r1 (arg 22)]) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
        t.sp = s.sp ∧ t.gpr .r1 = P.hd ∧ t.gpr .r12 = P.B := by
      prun [sp0, ld, hc.st.sp, a22, r22, v22, arg_lt]
    exact WP.mono_syms hw fun t ⟨m, rd, wr, sp, r1, r12⟩ sy => ⟨hX σ s t hs m rd wr sp sy, r1, r12⟩
  · have hw : WP isa (.block [.cmp .r1 (.imm 0)]) (s.setReg .r1 (BitVec.ofNat 32 i)) fun t =>
        t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r1 = BitVec.ofNat 32 i ∧
        t.z = decide (i = 0) := by
      prun [z0 i hidx]
    exact WP.mono_syms hw fun t ⟨m, rd, wr, sp, r1, z⟩ sy => ⟨⟨hX σ s t hs m rd wr sp sy, r1⟩, z⟩
  · by_cases h0 : i = 0
    · subst h0; exact hb.mono (fun σ s ⟨⟨⟨hs, _⟩, _⟩, _⟩ => hs) fun _ _ h' => h'
    · exact no true (by simp [h0])
  · have hw : WP isa (.block [.cmp .r1 (.imm 1)]) s fun t =>
        t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r1 = BitVec.ofNat 32 i ∧
        t.z = decide (i = 1) := by
      prun [r1, z1 i hidx]
    refine WP.mono_syms hw fun t ⟨m, rd, wr, sp, r1', z⟩ sy => ⟨⟨⟨hX σ s t hs m rd wr sp sy, r1'⟩, fun h' => ?_⟩, z⟩
    rw [VG.Proof.X25519.Arm.eval_eq, z0', decide_eq_true h'] at e0; exact absurd e0 (by decide)
  · by_cases h1 : i = 1
    · subst h1; exact hb.mono (fun σ s ⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, _⟩ => hs) fun _ _ h' => h'
    · exact no true (by simp [h1])
  · have n1 : i ≠ 1 := fun h' => by
      rw [VG.Proof.X25519.Arm.eval_eq, z1', decide_eq_true h'] at e1; exact absurd e1 (by decide)
    have hw : WP isa (.block [.dp .sub .r2 .r1 (.imm 2), .mov .r2 (.shifted .r2 .lsr 1), .cmp .r2 (.imm 0)]) s
        fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r1 = BitVec.ofNat 32 i ∧
        t.z = decide (i - 2 < 2) := by
      prun [r1, z2 i hidx (by omega_arith), dpVal]
    exact WP.mono_syms hw fun t ⟨m, rd, wr, sp, r1', z⟩ sy =>
      ⟨⟨⟨hX σ s t hs m rd wr sp sy, r1'⟩, by omega_arith⟩, z⟩
  · by_cases h3 : i - 2 < 2
    · refine VP.of_imp (p := 2 ≤ i) (fun σ s ⟨⟨⟨_, h2⟩, _⟩, _⟩ => h2) fun h2 => ?_
      have e : clsOf i = 3 := by
        unfold clsOf; rw [ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_left (by omega_arith)]
      rw [e] at hb
      exact hb.mono (fun σ s ⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, _⟩ => hs) fun _ _ h' => h'
    · exact no true (by simp [h3])
  · by_cases h3 : i - 2 < 2
    · exact no false (by simp [h3])
    · refine VP.of_imp (p := 2 ≤ i) (fun σ s ⟨⟨⟨_, h2⟩, _⟩, _⟩ => h2) fun h2 => ?_
      have e : clsOf i = 5 := by
        unfold clsOf; rw [ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_right (by omega_arith)]
      rw [e] at hb
      exact hb.mono (fun σ s ⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, _⟩ => hs) fun _ _ h' => h'

/-- `M'`'s length and blocks, and `H = Hash(M')` at `oDig`, by the class of
`h`'s hash function. -/
theorem hashC_vp {g : RsaOaep.Arm.OHash} {f : MdFns} {fg : Impl.RsaOaep.Arm.Fns} {dn : String} (P : EP)
    (Q : TF h g f fg dn P) (hP : ∃ σ, In h.D P σ) (hidx : Spec.HashTable.index h.G < 8)
    (hsh : h.sh = ofIdx (Spec.HashTable.index h.G)) :
    VP (fun σ s => (E0 h P σ s ∧ Y2 h P σ s.mem) ∧ s.syms = σ.syms)
      (byClass (fun H => seqs [.block (lenSetV 19 22), .block lenSetVD, .block (lenSetVE H), ctHash f H 22]) 22)
      (fun σ s => (E0 h P σ s ∧ Dg h P.scr (Mp h P σ) s.mem) ∧ s.syms = σ.syms) := by
  have hb : VP (fun σ s => (E0 h P σ s ∧ Y2 h P σ s.mem) ∧ s.syms = σ.syms)
      (seqs [.block (lenSetV 19 22), .block lenSetVD, .block (lenSetVE (ofIdx (clsOf (Spec.HashTable.index h.G)))),
        ctHash f (ofIdx (clsOf (Spec.HashTable.index h.G))) 22])
      (fun σ s => (E0 h P σ s ∧ Dg h P.scr (Mp h P σ) s.mem) ∧ s.syms = σ.syms) := by
    rw [show seqs [.block (lenSetV 19 22), .block lenSetVD,
          .block (lenSetVE (ofIdx (clsOf (Spec.HashTable.index h.G)))),
          ctHash f (ofIdx (clsOf (Spec.HashTable.index h.G))) 22] =
        seqs [.block (lenSetV 19 22), .block lenSetVD, .block (lenSetVE (ofIdx (Spec.HashTable.index h.G))),
          ctHash f (ofIdx (Spec.HashTable.index h.G)) 22] from
      ofIdx_cls (fun H => seqs [.block (lenSetV 19 22), .block lenSetVD, .block (lenSetVE H), ctHash f H 22])
        rfl rfl rfl rfl hidx, ← hsh]
    exact VP.seq3 (VP.syms (lenSet_vp h P Q)) (hash_vp h P Q hP)
  exact byClass_vp h Q hidx (fun σ s ⟨⟨⟨hc, hk⟩, _⟩, _⟩ => ⟨hc, hk.1⟩)
    (fun σ s t ⟨⟨⟨hc, hk⟩, hy⟩, sy⟩ m rd wr sp sy' => ⟨⟨⟨hc.regs rd wr sp m, m ▸ hk⟩, m ▸ hy⟩, sy'.trans sy⟩) hb

end VG.Proof.RsaPss.Arm.Sg
