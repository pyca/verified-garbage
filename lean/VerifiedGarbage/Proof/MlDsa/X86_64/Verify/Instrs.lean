module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr

/-!
# ML-DSA verification on x86-64: properties of every instruction

A property `q` of every instruction of `verify P p` (`Code.allInstrs q`) holds
if it holds of every instruction of the primitives `P` and of `verify P0 p`,
the same code with the primitives empty (`verify_q`), which the kernel
evaluates. So it never writes the stack pointer (`verify_spSafe`) if the
primitives do not. Likewise for `ctlC` (`verify_c`): it loads MXCSR only to
restore it (`verify_ctl`) if the primitives do (`ctlOk`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Spec.MlDsa

/-- The primitives, each empty. -/
def P0 : Prims := ⟨.block [], .block [], .block [], .block [], .block [], .block [], .block [], .block [],
  .block [], .block [], .block [], .block [], .block [], .block [], "", "", "", false, .block [], .block [], .block [], ""⟩

theorem P0_dot (c : Nat) : P0.dot c = .block [] := by
  unfold Prims.dot; (repeat' split) <;> rfl

/-- `q` holds of every instruction of the primitives `P`. -/
structure PrimsQ (q : Instr → Bool) (P : Prims) : Prop where
  ntt : P.ntt.allInstrs q = true
  invNtt : P.invNtt.allInstrs q = true
  dot : ∀ c, (P.dot c).allInstrs q = true
  sub : P.sub.allInstrs q = true
  ball : P.ball.allInstrs q = true
  useHintPack : P.useHintPack.allInstrs q = true
  bitUnpack : P.bitUnpack.allInstrs q = true
  unpackT1 : P.unpackT1.allInstrs q = true
  hintUnpack : P.hintUnpack.allInstrs q = true
  normLt : P.normLt.allInstrs q = true
  rej8 : P.rej8.allInstrs q = true
  rej7 : P.rej7.allInstrs q = true
  absorb : P.absorb.allInstrs q = true
  pad : P.pad.allInstrs q = true
  squeeze : P.squeeze.allInstrs q = true

/-- `q` holds of every instruction of `c` exactly when it does of `c'`. -/
def SameQ (q : Instr → Bool) (c c' : Prog isa) : Prop := c.allInstrs q = c'.allInstrs q

section
variable {q : Instr → Bool}

theorem SameQ.seq {a a' b b' : Prog isa} (ha : SameQ q a a') (hb : SameQ q b b') :
    SameQ q (.seq a b) (.seq a' b') := by
  show (a.allInstrs q && b.allInstrs q) = (a'.allInstrs q && b'.allInstrs q)
  rw [show a.allInstrs q = a'.allInstrs q from ha, show b.allInstrs q = b'.allInstrs q from hb]

theorem SameQ.call {c : Prog isa} (hc : c.allInstrs q = true) {n n' : String} (as : List (Reg × Arg)) :
    SameQ q (callAt n c as) (callAt n' (.block []) as) := by
  show (_ && c.allInstrs q) = (_ && true)
  rw [hc]

theorem SameQ.seqR {f g : Nat → Prog isa} (h : ∀ k, SameQ q (f k) (g k)) :
    ∀ a n, SameQ q (seqR f a n) (seqR g a n)
  | _, 0 => rfl
  | a, n + 1 => (h a).seq (SameQ.seqR h (a + 1) n)

theorem SameQ.ifOk {c c' : Prog isa} (h : SameQ q c c') : SameQ q (ifOk c) (ifOk c') := by
  refine SameQ.seq rfl ?_
  show (c.allInstrs q && _) = (c'.allInstrs q && _)
  rw [show c.allInstrs q = c'.allInstrs q from h]

theorem SameQ.ite {t t' e e' : Prog isa} {c : isa.Cond} (ht : SameQ q t t') (he : SameQ q e e') :
    SameQ q (.ite c t e) (.ite c t' e') := by
  show (t.allInstrs q && e.allInstrs q) = (t'.allInstrs q && e'.allInstrs q)
  rw [show t.allInstrs q = t'.allInstrs q from ht, show e.allInstrs q = e'.allInstrs q from he]

theorem SameQ.sampled {c c' : Prog isa} (h : SameQ q c c') (a : Ptr) : SameQ q (sampled c a) (sampled c' a) :=
  h.seq rfl

theorem SameQ.sampled8 {c c' : Prog isa} (h : SameQ q c c') (a : Ptr) : SameQ q (sampled8 c a) (sampled8 c' a) :=
  h.seq rfl

variable {P : Prims} (hP : PrimsQ q P) (p : Params)
include hP

theorem hint_q : SameQ q (hint P p) (hint P0 p) := (SameQ.call hP.hintUnpack _).seq rfl

theorem zOne_q (i : Nat) : SameQ q (zOne P p i) (zOne P0 p i) :=
  (SameQ.call hP.bitUnpack _).seq ((SameQ.call hP.normLt _).seq rfl)

theorem aOct_q (e : Nat) : SameQ q (aOct P p e) (aOct P0 p e) :=
  SameQ.seq rfl (SameQ.sampled8 (SameQ.call hP.rej8 _) _)

theorem aGrp_q (g : Nat) : SameQ q (aGrp P p g) (aGrp P0 p g) := aOct_q hP p _

theorem samples_q : SameQ q (samples P p) (samples P0 p) :=
  (SameQ.seq rfl (SameQ.ite rfl (SameQ.seq rfl (SameQ.seqR (aGrp_q hP p) _ _)))).seq (SameQ.sampled (SameQ.call hP.ball _) _)

omit p in
theorem dotAt_q (l : Nat) (out f g : Ptr) : SameQ q (dotAt P l out f g) (dotAt P0 l out f g) := by
  unfold dotAt; rw [P0_dot]; exact SameQ.call (hP.dot _) _

theorem row_q (r : Nat) : SameQ q (row P p r) (row P0 p r) :=
  (SameQ.seq rfl (SameQ.ite (dotAt_q hP _ _ _ _) (((SameQ.call hP.unpackT1 _).seq (SameQ.call hP.ntt _)).seq
    (dotAt_q hP _ _ _ _)))).seq ((SameQ.call hP.invNtt _).seq (SameQ.call hP.useHintPack _))

theorem batch_q (e d m : Nat) : SameQ q (batch P p e d m) (batch P0 p e d m) :=
  SameQ.seq rfl (SameQ.ite rfl (SameQ.seq rfl ((SameQ.call hP.rej7 _).seq rfl)))

theorem finish_q (d : Nat) : SameQ q (finish P p d) (finish P0 p d) := by
  have h : ∀ d', SameQ q (absorbFrom P p d') (absorbFrom P0 p d') := fun _ => SameQ.call hP.absorb _
  refine SameQ.seq ?_ ((SameQ.call hP.pad _).seq ((SameQ.call hP.squeeze _).seq rfl))
  unfold absorbRest
  split
  · exact h 0
  · exact SameQ.seq rfl (SameQ.ite (h 0) (h d))

theorem rest_q : ∀ bs r d, SameQ q (rest P p direct bs r d) (rest P0 p direct bs r d)
  | [], _, d => finish_q hP p d
  | b :: bs, _, _ => (batch_q hP p b.e _ b.m).seq ((SameQ.seqR (row_q hP p) _ _).seq (rest_q bs _ _))

theorem compute_q : SameQ q (compute P p) (compute P0 p) :=
  (SameQ.seqR (fun _ => SameQ.call hP.ntt _) _ _).seq
    ((SameQ.seq rfl ((SameQ.call hP.sub _).seq (SameQ.call hP.ntt _))).seq (SameQ.seq rfl
      ((SameQ.seqR (row_q hP p) _ _).seq (rest_q hP p _ _ _))))

theorem verify_q : SameQ q (verify P p) (verify P0 p) :=
  SameQ.seq rfl (((hint_q hP p).seq (SameQ.ifOk ((SameQ.seqR (zOne_q hP p) _ _).seq
    (SameQ.ifOk ((samples_q hP p).seq (compute_q hP p)))))).seq rfl)

end

theorem verify0_sp : ∀ p ∈ params, (verify P0 p).allInstrs (fun i => !isa.writesSp i) = true := by
  decide +kernel

/-! ## MXCSR -/

/-- Every primitive of `P` loads MXCSR only to restore it. -/
structure PrimsC (P : Prims) : Prop where
  ntt : ctlOk P.ntt = true
  invNtt : ctlOk P.invNtt = true
  dot : ∀ c, ctlOk (P.dot c) = true
  sub : ctlOk P.sub = true
  ball : ctlOk P.ball = true
  useHintPack : ctlOk P.useHintPack = true
  bitUnpack : ctlOk P.bitUnpack = true
  unpackT1 : ctlOk P.unpackT1 = true
  hintUnpack : ctlOk P.hintUnpack = true
  normLt : ctlOk P.normLt = true
  rej8 : ctlOk P.rej8 = true
  rej7 : ctlOk P.rej7 = true
  absorb : ctlOk P.absorb = true
  pad : ctlOk P.pad = true
  squeeze : ctlOk P.squeeze = true

/-- `ctlC` holds of `c` exactly when it does of `c'`. -/
def SameC (c c' : Prog isa) : Prop := ctlC c = ctlC c'

theorem SameC.seq {a a' b b' : Prog isa} (ha : SameC a a') (hb : SameC b b') : SameC (.seq a b) (.seq a' b') := by
  show (ctlC a && ctlC b) = (ctlC a' && ctlC b')
  rw [show ctlC a = ctlC a' from ha, show ctlC b = ctlC b' from hb]

theorem SameC.call {c : Prog isa} (hc : ctlOk c = true) {n n' : String} (as : List (Reg × Arg)) :
    SameC (callAt n c as) (callAt n' (.block []) as) := by
  show (_ && ctlOk c) = (_ && true)
  rw [hc]

theorem SameC.seqR {f g : Nat → Prog isa} (h : ∀ k, SameC (f k) (g k)) : ∀ a n, SameC (seqR f a n) (seqR g a n)
  | _, 0 => rfl
  | a, n + 1 => (h a).seq (SameC.seqR h (a + 1) n)

theorem SameC.ifOk {c c' : Prog isa} (h : SameC c c') : SameC (ifOk c) (ifOk c') := by
  refine SameC.seq rfl ?_
  show (ctlC c && _) = (ctlC c' && _)
  rw [show ctlC c = ctlC c' from h]

theorem SameC.ite {t t' e e' : Prog isa} {c : isa.Cond} (ht : SameC t t') (he : SameC e e') :
    SameC (.ite c t e) (.ite c t' e') := by
  show (ctlC t && ctlC e) = (ctlC t' && ctlC e')
  rw [show ctlC t = ctlC t' from ht, show ctlC e = ctlC e' from he]

theorem SameC.sampled {c c' : Prog isa} (h : SameC c c') (a : Ptr) : SameC (sampled c a) (sampled c' a) :=
  h.seq rfl

theorem SameC.sampled8 {c c' : Prog isa} (h : SameC c c') (a : Ptr) : SameC (sampled8 c a) (sampled8 c' a) :=
  h.seq rfl

section
variable {P : Prims} (hP : PrimsC P) (p : Params)
include hP

theorem verify_c : SameC (verify P p) (verify P0 p) := by
  have dot : ∀ l out f g, SameC (dotAt P l out f g) (dotAt P0 l out f g) := fun l out f g => by
    unfold dotAt; rw [P0_dot]; exact SameC.call (hP.dot _) _
  have row : ∀ r, SameC (row P p r) (row P0 p r) := fun r =>
    (SameC.seq rfl (SameC.ite (dot _ _ _ _) (((SameC.call hP.unpackT1 _).seq (SameC.call hP.ntt _)).seq
      (dot _ _ _ _)))).seq ((SameC.call hP.invNtt _).seq (SameC.call hP.useHintPack _))
  have aOct : ∀ e, SameC (aOct P p e) (aOct P0 p e) := fun e =>
    SameC.seq rfl (SameC.sampled8 (SameC.call hP.rej8 _) _)
  have samples : SameC (samples P p) (samples P0 p) :=
    (SameC.seq rfl (SameC.ite rfl (SameC.seq rfl (SameC.seqR (fun g => aOct (8 * g)) _ _)))).seq (SameC.sampled (SameC.call hP.ball _) _)
  have finish : ∀ d, SameC (finish P p d) (finish P0 p d) := fun d => by
    have h : ∀ d', SameC (absorbFrom P p d') (absorbFrom P0 p d') := fun _ => SameC.call hP.absorb _
    refine SameC.seq ?_ ((SameC.call hP.pad _).seq ((SameC.call hP.squeeze _).seq rfl))
    unfold absorbRest
    split
    · exact h 0
    · exact SameC.seq rfl (SameC.ite (h 0) (h d))
  have rest : ∀ bs r d, SameC (rest P p direct bs r d) (rest P0 p direct bs r d) := fun bs => by
    induction bs with
    | nil => exact fun _ d => finish d
    | cons b bs ih => exact fun _ _ => (SameC.seq rfl (SameC.ite rfl (SameC.seq rfl
        ((SameC.call hP.rej7 _).seq rfl)))).seq ((SameC.seqR row _ _).seq (ih _ _))
  have compute : SameC (compute P p) (compute P0 p) :=
    (SameC.seqR (fun _ => SameC.call hP.ntt _) _ _).seq
      ((SameC.seq rfl ((SameC.call hP.sub _).seq (SameC.call hP.ntt _))).seq (SameC.seq rfl
        ((SameC.seqR row _ _).seq (rest _ _ _))))
  have zOne : ∀ i, SameC (zOne P p i) (zOne P0 p i) := fun _ =>
    (SameC.call hP.bitUnpack _).seq ((SameC.call hP.normLt _).seq rfl)
  exact SameC.seq rfl ((((SameC.call hP.hintUnpack _).seq rfl).seq (SameC.ifOk ((SameC.seqR zOne _ _).seq
    (SameC.ifOk (samples.seq compute))))).seq rfl)

end

theorem verify0_ctlC : ∀ p ∈ params, ctlC (verify P0 p) = true := by
  decide +kernel

/-! ## The sponge's functions -/

section
open Impl.Sha3.X86_64.Stream Proof.Sha3.X86_64

theorem keccak_ctl {P : Prims} (hK : KeccakOk P) :
    ctlOk P.absorb = true ∧ ctlOk P.pad = true ∧ ctlOk P.squeeze = true :=
  ⟨ctlOk_of_noLoad hK.noMx.1, ctlOk_of_noLoad hK.noMx.2.1, ctlOk_of_noLoad hK.noMx.2.2⟩

theorem keccak_sp {P : Prims} (hK : KeccakOk P) :
    P.absorb.all (fun i => !isa.writesSp i) = true ∧ P.pad.all (fun i => !isa.writesSp i) = true ∧
      P.squeeze.all (fun i => !isa.writesSp i) = true :=
  hK.spSafe
end

variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params)
include C hp

theorem verify_ctl : ctlOk (verify P p) = true :=
  ctlOk_of_ctlC ((verify_c ⟨C.ntt.ctl, C.invNtt.ctl, dot_any (q := fun c => ctlOk c = true) fun c hc => (C.dot c hc).ctl, C.sub.ctl, C.ball.ctl,
    C.useHintPack.ctl, C.bitUnpack.ctl, C.unpackT1.ctl, C.hintUnpack.ctl,
    C.normLt.ctl, C.rej8.ctl, C.rej7.ctl, (keccak_ctl C.keccak).1, (keccak_ctl C.keccak).2.1,
    (keccak_ctl C.keccak).2.2⟩ p).trans (verify0_ctlC p hp))

theorem verify_spSafe : (verify P p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs ((verify_q ⟨Code.allInstrs_of_all C.ntt.spSafe, Code.allInstrs_of_all C.invNtt.spSafe,
    dot_any (q := fun c => c.allInstrs _ = true) fun c hc => Code.allInstrs_of_all (C.dot c hc).spSafe, Code.allInstrs_of_all C.sub.spSafe,
    Code.allInstrs_of_all C.ball.spSafe,
    Code.allInstrs_of_all C.useHintPack.spSafe,
    Code.allInstrs_of_all C.bitUnpack.spSafe, Code.allInstrs_of_all C.unpackT1.spSafe,
    Code.allInstrs_of_all C.hintUnpack.spSafe, Code.allInstrs_of_all C.normLt.spSafe,
    Code.allInstrs_of_all C.rej8.spSafe, Code.allInstrs_of_all C.rej7.sp, Code.allInstrs_of_all (keccak_sp C.keccak).1,
    Code.allInstrs_of_all (keccak_sp C.keccak).2.1, Code.allInstrs_of_all (keccak_sp C.keccak).2.2⟩ p).trans (verify0_sp p hp))

end VG.Proof.MlDsa.X86_64.Verify
