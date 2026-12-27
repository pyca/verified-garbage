module

public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Base
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.MlKem.X86.TopSeq
import VerifiedGarbage.Proof.MlKem.X86.TopCall
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Base
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.MlKem.X86.TopSeq
meta import VerifiedGarbage.Proof.MlKem.X86.TopCall
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ML-DSA signing on x86 (32-bit): copies and hashes

A copy of words (`copy_piece`), and SHAKE256 of two buffers (`hash2_piece'`),
as ML-KEM's `copyW_piece` and `hash2_piece`, but with the moves of their
arguments proven constant time by `esOk` rather than the taint analysis, so
that their buffers may be at offsets that depend on the parameter set.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sign

open VG VG.X86
open VG.Impl.MlKem.X86 (Buf ptrTo at_ callWith callRet copyW zeroTop absorbC padC squeezeC hash2)
open VG.Impl.MlDsa.X86.Sign
open VG.Proof.MlKem
open VG.Proof.MlKem.X86
open VG.Proof.MlKem.X86.Top
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (Repr bytesAt stateAt squeezeFrom absorb pad rates)

variable {p : Params} {A B : State → State → Prop}

theorem ptrTo_esOk {r : Reg} (h₁ : r ≠ .esp) (h₂ : r ≠ .esi) (b : Buf) : (ptrTo SC r b).all esOk = true :=
  Arg.mov_esOk h₁ h₂ (.buf b)

/-- A block that moves arguments into registers, from `Ctx`. -/
theorem setup_es {is : List Instr} (P : State → State → Prop)
    (hw : ∀ s₀ s, TPre (Y p) s₀ → Ctx (Y p) s₀ s → WP isa (.block is) s fun s₁ => Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem ∧ P s₀ s₁)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s) (h : is.all esOk = true) :
    SP p A (fun s₀ s₁ => ∃ s, A s₀ s ∧ Ctx (Y p) s₀ s₁ ∧ s₁.mem = s.mem ∧ P s₀ s₁) (.block is) :=
  blk_piece hA (fun s₀ s hp ha => (hw s₀ s hp (hA s₀ s hp ha)).mono fun _ h₁ => ⟨s, ha, h₁⟩) h

/-- A move of an immediate into `esi`. -/
def isMovEsiImm : Instr → Bool
  | .mov .esi (.imm _) => true
  | _ => false

theorem isMovEsiImm_eq {i : Instr} (h : isMovEsiImm i = true) : ∃ v, i = .mov .esi (.imm v) := by
  unfold isMovEsiImm at h
  split at h <;> first | exact ⟨_, rfl⟩ | simp at h

/-- `esOk`, or a move of an immediate into `esi`, which leaves `esi` the same in two runs. -/
def esOkI (i : Instr) : Bool := esOk i || isMovEsiImm i

theorem esOkI_block : ∀ {is : List Instr}, is.all esOkI = true →
    RelCT isa (fun s s' => s.gpr .esp = s'.gpr .esp ∧ s.gpr .esi = s'.gpr .esi) (.block is) fun _ _ => True := by
  intro is h s₁ s₂ t₁ t₂ s₁' s₂' ⟨e₁, e₂⟩ x₁ x₂
  rw [Exec.block_iff] at x₁ x₂
  refine ⟨?_, trivial⟩
  induction is generalizing s₁ s₂ t₁ t₂ with
  | nil => simp [execBlock] at x₁ x₂; rw [x₁.2, x₂.2]
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hu₁ : exec i s₁ with
    | none => simp only [execBlock, hu₁] at x₁; cases x₁
    | some u₁ =>
    cases hu₂ : exec i s₂ with
    | none => simp only [execBlock, hu₂] at x₂; cases x₂
    | some u₂ =>
    simp only [execBlock, hu₁, hu₂] at x₁ x₂
    obtain ⟨⟨v₁, w₁⟩, y₁, z₁⟩ := Option.map_eq_some_iff.mp x₁
    obtain ⟨⟨v₂, w₂⟩, y₂, z₂⟩ := Option.map_eq_some_iff.mp x₂
    simp only [Prod.mk.injEq] at z₁ z₂
    rw [← z₁.2, ← z₂.2]
    obtain ⟨ha, g₁, g₂⟩ : addrs i s₁ = addrs i s₂ ∧ u₁.gpr .esp = u₂.gpr .esp ∧ u₁.gpr .esi = u₂.gpr .esi := by
      have hi := h.1
      simp only [esOkI, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · simp only [esOk, Bool.and_eq_true, Bool.not_eq_true'] at hi
        exact ⟨esAddr_addrs hi.2 e₁ e₂, by rw [exec_gpr hi.1.1 hu₁, exec_gpr hi.1.1 hu₂, e₁],
          by rw [exec_gpr hi.1.2 hu₁, exec_gpr hi.1.2 hu₂, e₂]⟩
      · obtain ⟨v, rfl⟩ := isMovEsiImm_eq hi
        simp only [exec, readSrc, Option.map_some, Option.some.injEq] at hu₁ hu₂
        subst hu₁ hu₂
        exact ⟨rfl, by simp [State.setReg, e₁], by simp [State.setReg]⟩
    rw [ha, ih h.2 u₁ u₂ w₁ w₂ g₁ g₂ (z₁.1 ▸ y₁) (z₂.1 ▸ y₂)]

/-- A block that moves arguments into registers, the last a length into `esi`, from `Ctx`. -/
theorem setupN_es {is : List Instr} (P : State → State → Prop)
    (hw : ∀ s₀ s, TPre (Y p) s₀ → Ctx (Y p) s₀ s → WP isa (.block is) s fun s₁ => CtxN (Y p) s₀ s₁ ∧ s₁.mem = s.mem ∧ P s₀ s₁)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s) (h : is.all esOkI = true) :
    SP p A (fun s₀ s₁ => ∃ s, A s₀ s ∧ CtxN (Y p) s₀ s₁ ∧ s₁.mem = s.mem ∧ P s₀ s₁) (.block is) where
  wp s₀ s hp ha := (hw s₀ s hp (hA s₀ s hp ha)).mono fun _ h₁ => ⟨s, ha, h₁⟩
  ct s₀ s₀' hp hp' hq := (esOkI_block h).mono (fun s s' ⟨a, a'⟩ => by
    have c := hA _ _ hp a
    have c' := hA _ _ hp' a'
    exact ⟨by rw [c.esp, c'.esp, hq.t.E1], by rw [c.esi, c'.esi, hq.t.sc hp]⟩) fun _ _ h => h

theorem ptrTo_esOkI {r : Reg} (h₁ : r ≠ .esp) (h₂ : r ≠ .esi) (b : Buf) : (ptrTo SC r b).all esOkI = true := by
  have h := ptrTo_esOk h₁ h₂ b
  simp only [List.all_eq_true] at h ⊢
  exact fun i hi => by simp [esOkI, h i hi]

theorem copy_piece (sa so da dO n : Nat) (hn : 0 < n) (hn' : n < 2 ^ 30)
    (hc : ((Y p).ok ⟨sa, so, 4 * n⟩ && (Y p).okW ⟨da, dO, 4 * n⟩ && (Y p).sep ⟨sa, so, 4 * n⟩ ⟨da, dO, 4 * n⟩) = true)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s)
    (hQ : ∀ s₀ s s', TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s' →
      Frame [Buf.rgn s₀ ⟨da, dO, 4 * n⟩] s.mem s'.mem →
      bytesAt s'.mem (Buf.addr s₀ ⟨da, dO, 4 * n⟩) (4 * n) = bytesAt s.mem (Buf.addr s₀ ⟨sa, so, 4 * n⟩) (4 * n) →
      B s₀ s') :
    SP p A B (copyW SC ⟨sa, so, 4 * n⟩ ⟨da, dO, 4 * n⟩ n) := by
  have hc' := hc
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨hS, hD⟩, dSD⟩ := hc'
  obtain hD₁ := (Lay.okW_iff.mp hD).1
  let S : Buf := ⟨sa, so, 4 * n⟩
  let D : Buf := ⟨da, dO, 4 * n⟩
  refine Piece.seq (setup_es (fun s₀ s₁ => s₁.gpr .edi = S.ptr s₀ ∧ s₁.gpr .edx = D.ptr s₀ ∧
      s₁.gpr .ecx = BitVec.ofNat 32 n) (fun s₀ s hp h => ?_) hA
      (by simp only [List.all_append, ptrTo_esOk (r := .edi) (by decide) (by decide),
        ptrTo_esOk (r := .edx) (by decide) (by decide)]; rfl)) ?_
  · simp only [List.append_assoc]
    refine ptrTo_ok hp h hS fun s₁ o₁ v₁ => ?_
    obtain c₁ := h.only o₁ (by decide) (by decide)
    refine ptrTo_ok hp c₁ hD₁ fun s₂ o₂ v₂ => ?_
    obtain c₂ := c₁.only o₂ (by decide) (by decide)
    refine wp_movi fun s₃ o₃ v₃ => WP.block_nil_iff.mpr ?_
    exact ⟨c₂.only o₃ (by decide) (by decide), o₃.mem.trans (o₂.mem.trans o₁.mem),
      by rw [o₃.gpr _ (by decide), o₂.gpr _ (by decide), v₁], by rw [o₃.gpr _ (by decide), v₂], v₃⟩
  refine Piece.taint [.edi, .edx, .ecx] (fun s₀ s₁ hp ⟨s, ha, h₁, m₁, e₁, e₂, e₃⟩ => ?_)
    (fun s₀ s₀' s s' hp hp' hq ⟨_, _, _, _, e₁, e₂, e₃⟩ ⟨_, _, _, _, e₁', e₂', e₃'⟩ r hr => ?_) (by native_taint_decide)
  · have fS : (S.ptr s₀).toNat + 4 * n ≤ 2 ^ 32 := Buf.fit hp hS
    obtain fD : (D.ptr s₀).toNat + 4 * n ≤ 2 ^ 32 := Buf.fit hp hD₁
    obtain dd := Buf.disj hp hS hD₁ dSD
    let I : Nat → State → Prop := fun k u => Ctx (Y p) s₀ u ∧ u.gpr .edi = S.ptr s₀ + BitVec.ofNat 32 (4 * k) ∧
      u.gpr .edx = D.ptr s₀ + BitVec.ofNat 32 (4 * k) ∧ u.gpr .ecx = BitVec.ofNat 32 (n - k) ∧
      Frame [D.rgn s₀] s.mem u.mem ∧ ∀ j < 4 * k, u.mem (D.addr s₀ + BitVec.ofNat 64 j) = s.mem (S.addr s₀ + BitVec.ofNat 64 j)
    obtain i0 : I 0 s₁ := ⟨h₁, by rw [e₁]; simp, by rw [e₂]; simp, e₃, by rw [m₁]; exact Frame.refl _ _,
      fun j hj => absurd hj (by omega_arith)⟩
    refine (wp_count hn I i0 fun k hk u ⟨cu, du, bu, xu, fu, cpu⟩ => ?_).mono fun u ⟨cu, _, _, _, fu, cpu⟩ => ?_
    · have eS : u.ea (at_ .edi 0) = S.addr s₀ + BitVec.ofNat 64 (4 * k) := by
        simp only [State.ea, at_, du]; rw [ea_add (by omega_arith)]; rfl
      obtain eD : u.ea (at_ .edx 0) = D.addr s₀ + BitVec.ofNat 64 (4 * k) := by
        simp only [State.ea, at_, bu]; rw [ea_add (by omega_arith)]; rfl
      obtain hinS : InRegions (u.rd ++ u.wr) (S.addr s₀ + BitVec.ofNat 64 (4 * k)) 4 :=
        Buf.inRegR hp hS cu.rd cu.wr (show 4 * k + 4 ≤ 4 * n by omega_arith)
      refine wp_movm' (by rw [eS]; exact hinS) fun u₁ o₁ v₁ => ?_
      obtain c₁ := cu.only o₁ (by decide) (by decide)
      obtain eD₁ : u₁.ea (at_ .edx 0) = D.addr s₀ + BitVec.ofNat 64 (4 * k) := by
        rw [← eD]; simp only [State.ea, at_, o₁.gpr _ (by decide : Reg.edx ∉ [Reg.eax])]
      obtain hinD : InRegions u₁.wr (D.addr s₀ + BitVec.ofNat 64 (4 * k)) 4 :=
        Buf.inRegW hp hD₁ (Lay.okW_iff.mp hD).2 c₁.wr (show 4 * k + 4 ≤ 4 * n by omega_arith)
      refine wp_store' (by rw [eD₁]; exact hinD) fun u₂ g₂ r₂ w₂ m₂ => ?_
      obtain ⟨r, hr, hcr⟩ := Buf.contains hp hD₁ (Lay.okW_iff.mp hD).2 (o := 4 * k) (n := 4)
        (show 4 * k + 4 ≤ 4 * n by omega_arith)
      obtain c₂ : Ctx (Y p) s₀ u₂ := ⟨by rw [g₂]; exact c₁.esp, by rw [r₂]; exact c₁.rd, by rw [w₂]; exact c₁.wr,
        by rw [g₂]; exact c₁.esi, by rw [m₂, eD₁]; exact c₁.frame.writeW hr _ hcr⟩
      refine wp_addi fun u₃ o₃ v₃ => wp_addi fun u₄ o₄ v₄ => wp_subi_last fun u₅ o₅ v₅ z₅ => ?_
      obtain c₅ := ((c₂.only o₃ (by decide) (by decide)).only o₄ (by decide) (by decide)).only o₅ (by decide)
        (by decide)
      obtain m₅ : u₅.mem = u₁.mem.writeW (D.addr s₀ + BitVec.ofNat 64 (4 * k)) (u.mem.readW (S.addr s₀ +
          BitVec.ofNat 64 (4 * k)) 32) := by
        rw [o₅.mem, o₄.mem, o₃.mem, m₂, eD₁, v₁, eS]
      obtain ex : u₄.gpr .ecx = BitVec.ofNat 32 (n - k) := by
        rw [o₄.gpr _ (by decide), o₃.gpr _ (by decide), g₂, o₁.gpr _ (by decide), xu]
      refine ⟨⟨c₅, ?_, ?_, by rw [v₅, ex]; exact cnt_next hk, ?_, ?_⟩, ?_⟩
      · rw [o₅.gpr _ (by decide), o₄.gpr _ (by decide), v₃, g₂, o₁.gpr _ (by decide), du]
        show _ + BitVec.ofNat 32 (4 * k) + BitVec.ofNat 32 4 = _
        rw [add_ofNat_add, show 4 * (k + 1) = 4 * k + 4 by omega_arith]
      · rw [o₅.gpr _ (by decide), v₄, o₃.gpr _ (by decide), g₂, o₁.gpr _ (by decide), bu]
        show _ + BitVec.ofNat 32 (4 * k) + BitVec.ofNat 32 4 = _
        rw [add_ofNat_add, show 4 * (k + 1) = 4 * k + 4 by omega_arith]
      · rw [m₅, o₁.mem]
        exact fu.writeW (List.mem_singleton_self _) _ (by
          show (⟨D.addr s₀, 4 * n⟩ : Region).Contains _ 4
          simp only [Region.Contains]; rw [Mem.sub_ofNat_toNat _ (by omega_arith)]; omega_arith)
      · intro j hj
        rw [m₅, o₁.mem, wordw_bytes (by omega_arith) hj]
        split
        · rename_i e
          rw [← Mem.readW_byte _ _ (by omega_arith), BitVec.add_assoc, ← BitVec.ofNat_add,
            show 4 * k + (j - 4 * k) = j by omega_arith]
          exact fu.bytes (R := S.rgn s₀) (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr; exact dd) (by show 4 * n ≤ 2 ^ 64; omega_arith)
            (show j < 4 * n by omega_arith)
        · exact cpu j (by omega_arith)
      · show u₅.zf.map (!·) = _
        rw [z₅, ex]; exact cnt_ne hk (by omega_arith)
    · refine hQ s₀ s u hp ha cu fu ?_
      exact List.map_congr_left fun j hj => cpu j (List.mem_range.mp hj)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [e₁, e₁', hq.t.ptr hS]
    · rw [e₂, e₂', hq.t.ptr hD₁]
    · rw [e₃, e₃']


theorem absorbC_piece' (st wk rate pos : Nat) (b : Buf) (hr : rate ∈ rates) (hpos : pos < rate)
    (hc : ((Y p).okW ⟨SC, st, 200⟩ && (Y p).okW ⟨SC, wk, 640⟩ && (Y p).ok b && (Y p).sep ⟨SC, st, 200⟩ ⟨SC, wk, 640⟩ &&
      (Y p).sep b ⟨SC, st, 200⟩ && (Y p).sep b ⟨SC, wk, 640⟩) = true)  (hlen : b.len < 2 ^ 32)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s)
    (hQ : ∀ s₀ s s', TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s' →
      Frame ([⟨SC, st, 200⟩, ⟨SC, wk, 640⟩].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem →
      (∀ msg, Repr s.mem (Buf.addr s₀ ⟨SC, st, 200⟩) rate msg → pos = msg.length % rate →
        Repr s'.mem (Buf.addr s₀ ⟨SC, st, 200⟩) rate (msg ++ bytesAt s.mem (b.addr s₀) b.len)) → B s₀ s') :
    SP p A B (absorbC SC st wk rate pos b) := by
  have hc' := hc
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, -⟩, -⟩ := hc'
  refine Piece.seq (setupN_es (fun s₀ s₁ => AbsArgs s₁ (Buf.ptr s₀ ⟨SC, st, 200⟩) (b.ptr s₀)
      (Buf.ptr s₀ ⟨SC, wk, 640⟩) rate pos b.len) (fun s₀ s hp h => ?_) hA (by simp only [List.all_append, ptrTo_esOkI (r := .eax) (by decide) (by decide), ptrTo_esOkI (r := .ebx) (by decide) (by decide), ptrTo_esOkI (r := .edi) (by decide) (by decide)]; rfl))
    (Piece.seq (B := fun s₀ s' => ∃ s, A s₀ s ∧ CtxN (Y p) s₀ s' ∧
        Frame ([⟨SC, st, 200⟩, ⟨SC, wk, 640⟩].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem ∧
        (∀ msg, Repr s.mem (Buf.addr s₀ ⟨SC, st, 200⟩) rate msg → pos = msg.length % rate →
          Repr s'.mem (Buf.addr s₀ ⟨SC, st, 200⟩) rate (msg ++ bytesAt s.mem (b.addr s₀) b.len)))
      (lift (absorb_call (Y := Y p) SC st SC wk b rate pos hr hpos hc (show 56 ≤ 96 by decide) hlen
        (fun s₀ s₁ hp ⟨_, _, h₁, _, a₁⟩ => ⟨h₁, a₁⟩)
        fun s₀ s₁ s' hp ⟨s, ha, _, m₁, _⟩ h' _ fr post => ⟨s, ha, h', by rw [← m₁]; exact fr, by rw [← m₁]; exact post⟩))
      (lift (ldscN_piece (Y := Y p) (fun _ _ _ ⟨_, _, h, _⟩ => h) fun s₀ _ s' hp ⟨s, ha, _, fr, post⟩ h' m =>
        hQ s₀ s s' hp ha h' (by rw [m]; exact fr) (by rw [m]; exact post))))
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ptrTo_ok hp h (Lay.okW_iff.mp h0).1 fun s₁ o₁ v₁ => ?_
  obtain c₁ := h.only o₁ (by decide) (by decide)
  refine wp_movi fun s₂ o₂ v₂ => wp_movi fun s₃ o₃ v₃ => ?_
  obtain c₃ := (c₁.only o₂ (by decide) (by decide)).only o₃ (by decide) (by decide)
  refine ptrTo_ok hp c₃ h2 fun s₄ o₄ v₄ => ?_
  obtain c₄ := c₃.only o₄ (by decide) (by decide)
  refine ptrTo_ok hp c₄ (Lay.okW_iff.mp h1).1 fun s₅ o₅ v₅ => ?_
  obtain c₅ := c₄.only o₅ (by decide) (by decide)
  refine wp_movi fun s₆ o₆ v₆ => WP.block_nil_iff.mpr ?_
  refine ⟨c₅.toN.only o₆ (by decide),
    o₆.mem.trans (o₅.mem.trans (o₄.mem.trans (o₃.mem.trans (o₂.mem.trans o₁.mem)))), ⟨?_, ?_, ?_, ?_, v₆, ?_⟩⟩
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide),
      o₂.gpr _ (by decide), v₁]
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide), v₂]
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), v₃]
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), v₄]
  · rw [o₆.gpr _ (by decide), v₅]

theorem padC_piece' (st wk rate pos sfx : Nat) (hr : rate ∈ rates) (hpos : pos < rate)
    (hc : ((Y p).okW ⟨SC, st, 200⟩ && (Y p).okW ⟨SC, wk, 640⟩ && (Y p).sep ⟨SC, st, 200⟩ ⟨SC, wk, 640⟩) = true)

    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s)
    (hQ : ∀ s₀ s s', TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s' →
      Frame ([⟨SC, st, 200⟩, ⟨SC, wk, 640⟩].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem →
      (∀ msg, Repr s.mem (Buf.addr s₀ ⟨SC, st, 200⟩) rate msg → pos = msg.length % rate →
        stateAt s'.mem (Buf.addr s₀ ⟨SC, st, 200⟩) =
          absorb rate (pad rate ((BitVec.ofNat 32 sfx).setWidth 8) msg)) → B s₀ s') :
    SP p A B (padC SC st wk rate pos sfx) := by
  have hc' := hc
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨h0, h1⟩, -⟩ := hc'
  refine Piece.seq (setup_es (fun s₀ s₁ => PadArgs s₁ (Buf.ptr s₀ ⟨SC, st, 200⟩)
      (Buf.ptr s₀ ⟨SC, wk, 640⟩) rate pos sfx) (fun s₀ s hp h => ?_) hA (by simp only [List.all_append, ptrTo_esOk (r := .eax) (by decide) (by decide), ptrTo_esOk (r := .edi) (by decide) (by decide)]; rfl))
    (lift (pad_call (Y := Y p) SC st SC wk rate pos sfx hr hpos hc (show 56 ≤ 96 by decide) (fun s₀ s₁ hp ⟨_, _, h₁, _, a₁⟩ => ⟨h₁, a₁⟩)
      fun s₀ s₁ s' hp ⟨s, ha, _, m₁, _⟩ h' _ fr post => ?_))
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ptrTo_ok hp h (Lay.okW_iff.mp h0).1 fun s₁ o₁ v₁ => ?_
    obtain c₁ := h.only o₁ (by decide) (by decide)
    refine wp_movi fun s₂ o₂ v₂ => wp_movi fun s₃ o₃ v₃ => wp_movi fun s₄ o₄ v₄ => ?_
    obtain c₄ := ((c₁.only o₂ (by decide) (by decide)).only o₃ (by decide) (by decide)).only o₄ (by decide)
      (by decide)
    rw [← List.append_nil (ptrTo SC .edi _)]
    refine ptrTo_ok hp c₄ (Lay.okW_iff.mp h1).1 fun s₅ o₅ v₅ => WP.block_nil_iff.mpr ?_
    refine ⟨c₄.only o₅ (by decide) (by decide),
      o₅.mem.trans (o₄.mem.trans (o₃.mem.trans (o₂.mem.trans o₁.mem))), ⟨?_, ?_, ?_, ?_, v₅⟩⟩
    · rw [o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide), o₂.gpr _ (by decide), v₁]
    · rw [o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide), v₂]
    · rw [o₅.gpr _ (by decide), o₄.gpr _ (by decide), v₃]
    · rw [o₅.gpr _ (by decide), v₄]
  · rw [m₁] at fr post
    exact hQ s₀ s s' hp ha h' fr post

theorem squeezeC_piece' (st wk rate : Nat) (o : Buf) (hr : rate ∈ rates)
    (hc : ((Y p).okW ⟨SC, st, 200⟩ && (Y p).okW ⟨SC, wk, 640⟩ && (Y p).okW o && (Y p).sep ⟨SC, st, 200⟩ ⟨SC, wk, 640⟩ &&
      (Y p).sep ⟨SC, st, 200⟩ o && (Y p).sep o ⟨SC, wk, 640⟩) = true)  (hlen : o.len < 2 ^ 32)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s)
    (hQ : ∀ s₀ s s', TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s' →
      Frame ([⟨SC, st, 200⟩, o, ⟨SC, wk, 640⟩].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem →
      bytesAt s'.mem (o.addr s₀) o.len =
        squeezeFrom rate (stateAt s.mem (Buf.addr s₀ ⟨SC, st, 200⟩)) 0 o.len → B s₀ s') :
    SP p A B (squeezeC SC st wk rate o) := by
  have hc' := hc
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, -⟩, -⟩ := hc'
  refine Piece.seq (setupN_es (fun s₀ s₁ => AbsArgs s₁ (Buf.ptr s₀ ⟨SC, st, 200⟩) (o.ptr s₀)
      (Buf.ptr s₀ ⟨SC, wk, 640⟩) rate 0 o.len) (fun s₀ s hp h => ?_) hA (by simp only [List.all_append, ptrTo_esOkI (r := .eax) (by decide) (by decide), ptrTo_esOkI (r := .ebx) (by decide) (by decide), ptrTo_esOkI (r := .edi) (by decide) (by decide)]; rfl))
    (Piece.seq (B := fun s₀ s' => ∃ s, A s₀ s ∧ CtxN (Y p) s₀ s' ∧
        Frame ([⟨SC, st, 200⟩, o, ⟨SC, wk, 640⟩].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem ∧
        bytesAt s'.mem (o.addr s₀) o.len = squeezeFrom rate (stateAt s.mem (Buf.addr s₀ ⟨SC, st, 200⟩)) 0 o.len)
      (lift (squeeze_call (Y := Y p) SC st SC wk o rate 0 hr (Nat.zero_le _) hc (show 56 ≤ 96 by decide) hlen
        (fun s₀ s₁ hp ⟨_, _, h₁, _, a₁⟩ => ⟨h₁, a₁⟩)
        fun s₀ s₁ s' hp ⟨s, ha, _, m₁, _⟩ h' _ fr r₁ _ => ⟨s, ha, h', by rw [← m₁]; exact fr, by rw [← m₁]; exact r₁⟩))
      (lift (ldscN_piece (Y := Y p) (fun _ _ _ ⟨_, _, h, _⟩ => h) fun s₀ _ s' hp ⟨s, ha, _, fr, r₁⟩ h' m =>
        hQ s₀ s s' hp ha h' (by rw [m]; exact fr) (by rw [m]; exact r₁))))
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ptrTo_ok hp h (Lay.okW_iff.mp h0).1 fun s₁ o₁ v₁ => ?_
  obtain c₁ := h.only o₁ (by decide) (by decide)
  refine wp_movi fun s₂ o₂ v₂ => wp_movi fun s₃ o₃ v₃ => ?_
  obtain c₃ := (c₁.only o₂ (by decide) (by decide)).only o₃ (by decide) (by decide)
  refine ptrTo_ok hp c₃ (Lay.okW_iff.mp h2).1 fun s₄ o₄ v₄ => ?_
  obtain c₄ := c₃.only o₄ (by decide) (by decide)
  refine ptrTo_ok hp c₄ (Lay.okW_iff.mp h1).1 fun s₅ o₅ v₅ => ?_
  obtain c₅ := c₄.only o₅ (by decide) (by decide)
  refine wp_movi fun s₆ o₆ v₆ => WP.block_nil_iff.mpr ?_
  refine ⟨c₅.toN.only o₆ (by decide),
    o₆.mem.trans (o₅.mem.trans (o₄.mem.trans (o₃.mem.trans (o₂.mem.trans o₁.mem)))), ⟨?_, ?_, ?_, ?_, v₆, ?_⟩⟩
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide),
      o₂.gpr _ (by decide), v₁]
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), o₃.gpr _ (by decide), v₂]
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), o₄.gpr _ (by decide), v₃]; rfl
  · rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), v₄]
  · rw [o₆.gpr _ (by decide), v₅]

/-- The SHA-3 or SHAKE function (`rate`, suffix `sfx`) of the bytes of `b₁` and `b₂`, into `o`. -/
theorem hash2_piece' (rate sfx : Nat) (b₁ b₂ o : Buf) (hr : rate ∈ rates)
    (hc : ((Y p).okW ⟨SC, oST, 200⟩ && (Y p).okW ⟨SC, oWK, 640⟩ && (Y p).ok b₁ && (Y p).ok b₂ && (Y p).okW o &&
      (Y p).sep ⟨SC, oST, 200⟩ ⟨SC, oWK, 640⟩ && (Y p).sep b₁ ⟨SC, oST, 200⟩ && (Y p).sep b₁ ⟨SC, oWK, 640⟩ &&
      (Y p).sep b₂ ⟨SC, oST, 200⟩ && (Y p).sep b₂ ⟨SC, oWK, 640⟩ && (Y p).sep ⟨SC, oST, 200⟩ o &&
      (Y p).sep o ⟨SC, oWK, 640⟩) = true)
    (hl₁ : b₁.len < 2 ^ 32) (hl₂ : b₂.len < 2 ^ 32) (hlo : o.len < 2 ^ 32)
    (hA : ∀ s₀ s, TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s)
    (hQ : ∀ s₀ s s', TPre (Y p) s₀ → A s₀ s → Ctx (Y p) s₀ s' →
      Frame ([⟨SC, oST, 200⟩, ⟨SC, oWK, 640⟩, o].map (Buf.rgn s₀) ++ [below (E1 s₀) 40]) s.mem s'.mem →
      bytesAt s'.mem (o.addr s₀) o.len = squeezeFrom rate (absorb rate (pad rate ((BitVec.ofNat 32 sfx).setWidth 8)
        (bytesAt s.mem (b₁.addr s₀) b₁.len ++ bytesAt s.mem (b₂.addr s₀) b₂.len))) 0 o.len → B s₀ s') :
    SP p A B (hash2 SC oST oWK rate sfx b₁ b₂ o) := by
  have hc' := hc
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hW⟩, hb₁⟩, hb₂⟩, hO⟩, dSW⟩, d₁S⟩, d₁W⟩, d₂S⟩, d₂W⟩, dSO⟩, dOW⟩ := hc'
  obtain hrate := (rate_lt hr)
  obtain hr0 : 0 < rate := by simp [rates] at hr; omega_arith
  -- after zeroing, absorbing `b₁`, absorbing `b₂`, padding
  let P : Nat → State → State → Prop := fun i s₀ u => ∃ s, A s₀ s ∧ Ctx (Y p) s₀ u ∧ Frame (kF oST oWK (Y p) s₀) s.mem u.mem ∧
    (i = 0 → stateAt u.mem (Buf.addr s₀ ⟨SC, oST, 200⟩) = Spec.Sha3.zero) ∧
    (i = 1 → Repr u.mem (Buf.addr s₀ ⟨SC, oST, 200⟩) rate (bytesAt s.mem (b₁.addr s₀) b₁.len)) ∧
    (i = 2 → Repr u.mem (Buf.addr s₀ ⟨SC, oST, 200⟩) rate
      (bytesAt s.mem (b₁.addr s₀) b₁.len ++ bytesAt s.mem (b₂.addr s₀) b₂.len)) ∧
    (i = 3 → stateAt u.mem (Buf.addr s₀ ⟨SC, oST, 200⟩) = absorb rate (pad rate ((BitVec.ofNat 32 sfx).setWidth 8)
      (bytesAt s.mem (b₁.addr s₀) b₁.len ++ bytesAt s.mem (b₂.addr s₀) b₂.len)))
  obtain cS : ((Y p).okW ⟨SC, oST, 200⟩ && (Y p).okW ⟨SC, oWK, 640⟩ && (Y p).sep ⟨SC, oST, 200⟩ ⟨SC, oWK, 640⟩) = true := by
    simp [hS, hW, dSW]
  refine Piece.seq (B := P 0) (lift (zeroTop_piece (Y := Y p) oST hS (by native_taint_decide) hA fun s₀ s s' hp ha h' fr z =>
    ⟨s, ha, h', kF_zero hp (show 56 ≤ 96 by decide) fr, fun _ => z, by simp, by simp, by simp⟩)) ?_
  refine Piece.seq (B := P 1) (absorbC_piece' oST oWK rate 0 b₁ hr hr0 (by simp [hS, hW, hb₁, dSW, d₁S, d₁W])
    hl₁ (fun s₀ u _ ⟨_, _, h, _⟩ => h) fun s₀ u u' hp ⟨s, ha, _, fu, z, _⟩ h' fr post => ?_) ?_
  · have r := post [] (repr_nil (z rfl)) (by simp)
    rw [List.nil_append, kF_bytes hp (show 56 ≤ 96 by decide) hb₁ (by simp [Y_sc, hS, hW, d₁S, d₁W]) fu] at r
    exact ⟨s, ha, h', fu.trans fr, by simp, fun _ => r, by simp, by simp⟩
  refine Piece.seq (B := P 2) (absorbC_piece' oST oWK rate (b₁.len % rate) b₂ hr (Nat.mod_lt _ hr0)
    (by simp [hS, hW, hb₂, dSW, d₂S, d₂W]) hl₂ (fun s₀ u _ ⟨_, _, h, _⟩ => h)
    fun s₀ u u' hp ⟨s, ha, _, fu, _, r, _⟩ h' fr post => ?_) ?_
  · have r' := post _ (r rfl) (by rw [bytesAt_length])
    rw [kF_bytes hp (show 56 ≤ 96 by decide) hb₂ (by simp [Y_sc, hS, hW, d₂S, d₂W]) fu] at r'
    exact ⟨s, ha, h', fu.trans fr, by simp, by simp, fun _ => r', by simp⟩
  refine Piece.seq (B := P 3) (padC_piece' oST oWK rate ((b₁.len + b₂.len) % rate) sfx hr (Nat.mod_lt _ hr0) cS
    (fun s₀ u _ ⟨_, _, h, _⟩ => h) fun s₀ u u' hp ⟨s, ha, _, fu, _, _, r, _⟩ h' fr post => ?_) ?_
  · exact ⟨s, ha, h', fu.trans fr, by simp, by simp, by simp,
      fun _ => post _ (r rfl) (by rw [List.length_append, bytesAt_length, bytesAt_length])⟩
  refine squeezeC_piece' oST oWK rate o hr (by simp [hS, hW, hO, dSW, dSO, dOW]) hlo
    (fun s₀ u _ ⟨_, _, h, _⟩ => h) fun s₀ u u' hp ⟨s, ha, _, fu, _, _, _, z⟩ h' fr r₁ => ?_
  rw [z rfl] at r₁
  refine hQ s₀ s u' hp ha h' ((fu.sub fun r hr => ?_).trans (fr.sub fun r hr => ?_)) r₁
  · simp only [kF, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp [Y_sc], fun _ h => h⟩
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩

end VG.Proof.MlDsa.X86.Sign
