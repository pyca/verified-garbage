module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
public import VerifiedGarbage.Proof.Ecdsa.X86.SComb
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.HComb
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.Instr

/-!
# ECDSA on x86 (32-bit): the constant time of the comb of `TCombCfg.combS`

`[k]G` by the comb of `TCombCfg.combS` (`Cfg.short`) leaks the same for any
two scalars (`gMulS_rel`), given the taint checks of its pieces (`CombSCT`):
the constant and the bits of `B` from the working space's address; the top
comb's row's address from the comb's taint (`combτAt`); and each round's top
comb, the counter's start, a comb, the doubling and the end, from the taint in
which the top comb's row's address at `Cfg.sPtr` is public too (`combSτAt`).
As for Hamburg's comb, the loops are not the taint checker's: their
invariants are the comb's own (`TCombS.SInv`, with no claim on the
accumulator), which keep both words and the counter in both runs.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass VG.Impl.Weierstrass.X86
open VG.Proof.Weierstrass.X86.TCombH VG.X86.Wp VG.Impl.Mont.X86

variable {c : Cfg} {d : CombData} {scratchSecond : Bool}

/-- The comb's taint with the word at `p` public too. -/
def combSτAt (scratchSecond : Bool) (p : Nat) (room : Nat := 20) : VG.X86.Taint.T :=
  { combτAt scratchSecond room with slots := [(combRegion scratchSecond, 60, 4), (combRegion scratchSecond, p, 4)] }

theorem slot_agree {s t : State} {r q k : Nat} (hk : k < q + 4 ∧ q ≤ k)
    (hq : s.mem.readW (VG.X86.Taint.byteAddr s r q) 32 = t.mem.readW (VG.X86.Taint.byteAddr t r q) 32) :
    s.mem (VG.X86.Taint.byteAddr s r k) = t.mem (VG.X86.Taint.byteAddr t r k) := by
  have e : ∀ u : State, VG.X86.Taint.byteAddr u r k =
      VG.X86.Taint.byteAddr u r q + BitVec.ofNat 64 (k - q) := by
    intro u
    unfold VG.X86.Taint.byteAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hk.2]
  rw [e s, e t, Mem.readW_byte s.mem _ (by omega_arith), Mem.readW_byte t.mem _ (by omega_arith), hq]

/-- Agreement in the comb's taint with the word at `p` public. -/
theorem combSAgree {rm : Nat} {p : Nat} (hp : p + 4 ≤ 8192) {s t : State} (hs : VG.X86.Taint.Wf (combτAt scratchSecond rm) s)
    (ht : VG.X86.Taint.Wf (combτAt scratchSecond rm) t)
    (hw : s.wr = t.wr) (hi : s.gpr .esi = t.gpr .esi) (hd : s.gpr .edi = t.gpr .edi)
    (hsp : s.gpr .esp = t.gpr .esp)
    (h60 : s.mem.readW (VG.X86.Taint.byteAddr s (combRegion scratchSecond) 60) 32 =
      t.mem.readW (VG.X86.Taint.byteAddr t (combRegion scratchSecond) 60) 32)
    (hpp : s.mem.readW (VG.X86.Taint.byteAddr s (combRegion scratchSecond) p) 32 =
      t.mem.readW (VG.X86.Taint.byteAddr t (combRegion scratchSecond) p) 32) :
    VG.X86.Taint.Agree (combSτAt scratchSecond p rm) s t := by
  refine ⟨⟨?_, fun h => by cases h⟩, fun _ => hw, ⟨hs.lens, hs.bases, hs.wbases, hs.args, hs.argBases, hs.stk,
    hs.frames, hs.room⟩, ⟨ht.lens, ht.bases, ht.wbases, ht.args, ht.argBases, ht.stk, ht.frames, ht.room⟩,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [combSτAt, combτAt, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hi
    · exact hd
    · exact hsp
  · refine VG.X86.Taint.slotsOk_of_list rfl fun sl hsl => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl
    · cases scratchSecond
      · show 60 + 4 ≤ 8192; decide
      · show 60 + 4 ≤ 8192; decide
    · cases scratchSecond
      · show p + 4 ≤ 8192; exact hp
      · show p + 4 ≤ 8192; exact hp
  · intro i k hk
    rw [show (combSτAt scratchSecond p rm).slots =
      VG.Slots.ofList [(combRegion scratchSecond, 60, 4), (combRegion scratchSecond, p, 4)] from rfl,
      VG.Slots.has_ofList] at hk
    obtain ⟨sl, hmem, rfl, hlo, hhi⟩ := hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact slot_agree ⟨hhi, hlo⟩ h60
    · exact slot_agree ⟨hhi, hlo⟩ hpp
  · intro h; cases h
  · intro k hlo hhi; have : k < 0 := hhi; omega_arith

/-- The words at `60` and `p` of the working space, as the comb's taint reads them. -/
theorem byteWord {rm : Nat} {s : State} {base : Addr} {dd : Nat} (hs : Scr s base size dd) (wf : VG.X86.Taint.Wf (combτAt scratchSecond rm) s)
    (q : Nat) : VG.X86.Taint.byteAddr s (combRegion scratchSecond) q = off base q := by
  have b := wf.bases (.edi, combRegion scratchSecond, 0) (List.mem_singleton_self _)
  change addr (s.gpr .edi) 0 = (VG.X86.Taint.region s (combRegion scratchSecond)).base at b
  simp only [addr, BitVec.add_zero] at b
  have b' : (VG.X86.Taint.region s (combRegion scratchSecond)).base = base := b.symm.trans hs.edi
  simp only [VG.X86.Taint.byteAddr, b']

/-- The taint checks of the comb of `TCombCfg.combS`'s pieces, and the stack it uses. -/
structure CombSCT (c : Cfg) (d : CombData) (J w' : Nat) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b)))) (fun _ _ => True)
  sprep : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (c.sPrep (Cfg.sN d.w J w')) (fun _ _ => True)
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) (.block ((c.scombCfg d J w').topPtr J c.sPtr))
    (fun _ _ => True)
  top1 : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) ((c.scombCfg d J w').topS J w' 1 c.sPtr true)
    (fun _ _ => True)
  top0 : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) ((c.scombCfg d J w').topS J w' 0 c.sPtr false)
    (fun _ _ => True)
  mov1 : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J 1)))]) (fun _ _ => True)
  mov0 : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J 0)))]) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) (c.scombCfg d J w').stepS (fun _ _ => True)
  dbl : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (fprog (c.scombCfg d J w').F (Impl.Weierstrass.dblZAIP (c.scombCfg d J w').S (c.scombCfg d J w').A
      (c.scombCfg d J w').D.x)) (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
      (.block (c.scombCfg d J w').outFix)) (fun _ _ => True)
  sp : SpOk ((c.scombCfg d J w').combS J w' c.sPtr) (20 + c.dep)
  short : c.short = some (J, w')
  /-- The comb of `TCombCfg.combS`, not the woven one. -/
  woven : c.woven = false
  /-- Nor the one with its rounds one loop. -/
  looped : c.looped = false
  /-- Nor the one of every comb of `w` teeth. -/
  folded : c.folded = false
  fix : ∀ e x y, c.fix = some (e, x, y) → RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (c.sFix (Cfg.sN d.w J w') e x y)) (fun _ _ => True)

/-! ## The rounds, in two runs -/

section
open VG.Proof.Weierstrass.X86.TCombS

variable {J w' : Nat} {base T : Addr} {s₁ t₁ : State} {B₁ B₂ : Nat} {P : Point c.C}

/-- What a run holds after the top comb's row's address is stored: `TCombS.afterPtr_ok`. -/
structure SAfter (c : Cfg) (d : CombData) (J w' : Nat) (base T : Addr) (B : Nat) (s : State) : Prop where
  scr : Scr s base size c.dep
  mod : ModOkW c.MP' size c.C.p s.mem base
  fix : TCombFixed (c.scombCfg d J w') c.C base size s (B % 2 ^ (c.scombCfg d J w').kbytes) T (c.combWords d)
  bits : ∀ t < 2 * ((c.scombCfg d J w').w * J + w') + 1,
    s.mem (off base ((c.scombCfg d J w').bits + t)) = if B.testBit t then 1 else 0
  ptr : (s.mem.readW (off base c.sPtr) 32).setWidth 64 =
    T + BitVec.ofNat 64 (8 * (VG.Impl.Weierstrass.tcombWords (c.scombCfg d J w').M.n (2 ^ (64 * (c.scombCfg d J w').M.n)) c.C.p
      (d.tbl.take J)).length)

/-- `esi = j'`, from any `HPre`. -/
theorem movEsiAll {K : TCombCfg} {u : State} (j' : Nat) :
    WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 j'))]) u fun t => ∀ s₀ j,
      HPre K base size s₀ j u → HPre K base size s₀ j' t ∧ t.mem = u.mem ∧ t.rd = u.rd ∧ t.wr = u.wr :=
  wp_movi fun t ut => WP.block_nil fun _ _ I =>
    ⟨⟨I.scr.of_keeps ut.keeps (by decide) (by decide), ut.gpr,
      I.keep.trans (ut.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [ut.mem]; exact I.unch⟩, ut.mem, ut.rd, ut.wr⟩

/-- A round of the comb in two runs, from the counter `j₀` in both: the top
comb, the counter, and the full combs. -/
theorem sround_rel (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') (hR : GRows c.C P (sSpec d.w J w') d.tbl)
    {A : State → State → Prop} (H₁ : SAfter c d J w' base T B₁ s₁) (H₂ : SAfter c d J w' base T B₂ t₁)
    (ag : ∀ {j u v}, HPre (c.scombCfg d J w') base size s₁ j u → HPre (c.scombCfg d J w') base size t₁ j v →
      A u v)
    {i : Nat} (hi : i < 2) {fst : Bool} (j₀ : Nat)
    (top : RelCT isa A ((c.scombCfg d J w').topS J w' i c.sPtr fst) (fun _ _ => True))
    (mov : RelCT isa A (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J i)))]) (fun _ _ => True))
    (step : RelCT isa A (c.scombCfg d J w').stepS (fun _ _ => True))
    (hsp : SpOk ((c.scombCfg d J w').roundS J w' i c.sPtr fst) (20 + c.dep)) :
    RelCT isa (fun u v =>
      (HPre (c.scombCfg d J w') base size s₁ j₀ u ∧ TblMem u T (c.combWords d) ∧
        (fst = false → ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ, c.sl DX], wordsVal u.mem base x c.n < c.C.p)) ∧
      (HPre (c.scombCfg d J w') base size t₁ j₀ v ∧ TblMem v T (c.combWords d) ∧
        (fst = false → ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ, c.sl DX], wordsVal v.mem base x c.n < c.C.p)))
      ((c.scombCfg d J w').roundS J w' i c.sPtr fst)
      (fun u v => (∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) s₁ i False z 0 u) ∧
        (∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) t₁ i False z 0 v)) := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hBs' : (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ size :=
    Nat.le_trans (sBs hN hN4) (Nat.le_trans (Nat.le_add_right _ 4) (sq hc))
  have topW : ∀ {s₀ : State} {B : Nat}, SAfter c d J w' base T B s₀ → ∀ {u : State},
      (HPre (c.scombCfg d J w') base size s₀ j₀ u ∧ TblMem u T (c.combWords d) ∧
        (fst = false → ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ, c.sl DX], wordsVal u.mem base x c.n < c.C.p)) →
      WP isa ((c.scombCfg d J w').topS J w' i c.sPtr fst) u fun t =>
        HPre (c.scombCfg d J w') base size s₀ 0 t ∧ TblMem t T (c.combWords d) ∧
        (∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y, (c.scombCfg d J w').A.z,
          (c.scombCfg d J w').D.x], wordsVal t.mem base x (c.scombCfg d J w').M.n < c.C.p) ∧
        (False → ZA (c.scombCfg d J w') c.C base t (zmul ((if fst then 0 else 0) +
          gDig B (J * (c.scombCfg d J w').w) w' i) P)) := fun {s₀ B} Hs {u} h =>
    topS_ok (Qt := False) (z := 0) hH (stopELay hc hSF.ww hJ hSF.k4 hN hN4 hSF.wq hi) hC hR hV hSF.wq.1 hc.p_lt Hs.mod hws Hs.fix
      Hs.bits (sBw hc hN hN4) hBs' Hs.ptr (spW hc) hi hsp.left h.1 h.2.1
      (fun hf => ⟨h.2.2 hf, False.elim⟩)
  unfold TCombCfg.roundS
  refine RelCT.seq ((top.mono (fun u v h => ag h.1.1 h.2.1) (fun _ _ h => h)).wp
    (fun u v h => ⟨topW H₁ h.1, topW H₂ h.2⟩)) ?_
  refine RelCT.seq ((mov.mono (fun u v h => ag h.2.1.1 h.2.2.1) (fun _ _ h => h)).wpDep
    (fun u v _ => ⟨movEsiAll (K := c.scombCfg d J w') (base := base) (TCombCfg.hctr J i),
      movEsiAll (K := c.scombCfg d J w') (base := base) (TCombCfg.hctr J i)⟩)) ?_
  have hspS : SpOk (c.scombCfg d J w').stepS (20 + c.dep) := TCombB.spOk_ofLoop hsp.right.right
  have stepW : ∀ {s₀ : State} {B : Nat}, SAfter c d J w' base T B s₀ → ∀ j u, 1 ≤ j → j ≤ J →
      (∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) s₀ i False z j u) →
      WP isa (c.scombCfg d J w').stepS u fun u' =>
        (∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) s₀ i False z (j - 1) u') ∧
        u'.zf = some (decide (j - 1 = 0)) := fun {s₀ B} Hs j u h1 h2 ⟨z, I⟩ =>
    WP.mono (stepS_ok (B := B) hH hC hV hc.p_lt Hs.mod hws Hs.fix hspS hi h1 h2 I id False.elim)
      fun u' ⟨I', z'⟩ => ⟨⟨_, I'⟩, z'⟩
  refine (relCountLoop (n := J) (fun j u => ∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) s₁ i False z j u)
    (fun j v => ∃ z, SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) t₁ i False z j v)
    (fun _ _ _ => step.mono (fun u v h => by
      obtain ⟨⟨_, I₁⟩, ⟨_, I₂⟩⟩ := h; exact ag I₁.pre I₂.pre) (fun _ _ h => h))
    (fun j u h1 h2 h => stepW H₁ j u h1 h2 h) (fun j v h1 h2 h => stepW H₂ j v h1 h2 h) hJ.1).mono ?_ (fun _ _ h => h)
  intro u v h
  obtain ⟨_, σ₁, σ₂, ⟨_, ⟨Ju, tu, bu, _⟩, ⟨Jv, tv, bv, _⟩⟩, F₁, F₂⟩ := h
  obtain ⟨Iu, mu, ru, wu⟩ := F₁ _ _ Ju
  obtain ⟨Iv, mv, rv, wv⟩ := F₂ _ _ Jv
  refine ⟨⟨0, ⟨Iu, tu.unch (by rw [ru, wu]) (fun _ _ _ _ => by rw [mu]), fun x hx => by rw [mu]; exact bu x hx,
    False.elim⟩⟩, ⟨0, ⟨Iv, tv.unch (by rw [rv, wv]) (fun _ _ _ _ => by rw [mv]), fun x hx => by rw [mv]; exact bv x hx,
    False.elim⟩⟩⟩

/-- The comb after the top comb's row's address is stored, in two runs. -/
theorem srest_rel (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') (hR : GRows c.C P (sSpec d.w J w') d.tbl)
    (ct : CombSCT c d J w') (b : Bool) (H₁ : SAfter c d J w' base T B₁ s₁) (H₂ : SAfter c d J w' base T B₂ t₁)
    (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₁) (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₁)
    (hw : s₁.wr = t₁.wr) (hd : s₁.gpr .edi = t₁.gpr .edi) (he : s₁.gpr .esp = t₁.gpr .esp)
    (e₁ : s₁.gpr .esi = 0) (e₂ : t₁.gpr .esi = 0)
    (hsp : SpOk ((c.scombCfg d J w').combS J w' c.sPtr) (20 + c.dep)) :
    RelCT isa (fun u v => u = s₁ ∧ v = t₁)
      (.seq ((c.scombCfg d J w').roundS J w' 1 c.sPtr true) <|
        .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.dblZAIP (c.scombCfg d J w').S (c.scombCfg d J w').A
          (c.scombCfg d J w').D.x)) <|
        .seq ((c.scombCfg d J w').roundS J w' 0 c.sPtr false) <|
        .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
          (.block (c.scombCfg d J w').outFix)) (fun _ _ => True) := by
  have h7 := hc.n10
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hL := hH.lay
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  obtain hp0 : 0 < c.C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsq := sq hc
  -- Both runs agree wherever both are before a piece.
  have ag : ∀ {j u v}, HPre (c.scombCfg d J w') base size s₁ j u →
      HPre (c.scombCfg d J w') base size t₁ j v → VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v := by
    intro j u v Iu Iv
    have nd : Reg.edi ∉ powClob := by decide
    have ne : Reg.esp ∉ powClob := by decide
    have wu := combWf_keep wf₁ Iu.keep.2.2 (Iu.keep.1 _ nd) (Iu.keep.1 _ ne)
    have wv := combWf_keep wf₂ Iv.keep.2.2 (Iv.keep.1 _ nd) (Iv.keep.1 _ ne)
    have hnu := Iu.scr.nowrap
    have hnv := Iv.scr.nowrap
    refine combSAgree (by omega_using [hsq]) wu wv (by rw [Iu.keep.2.2, Iv.keep.2.2, hw])
      (Iu.esi.trans Iv.esi.symm) (by rw [Iu.keep.1 _ nd, Iv.keep.1 _ nd, hd])
      (by rw [Iu.keep.1 _ ne, Iv.keep.1 _ ne, he]) ?_ ?_
    · rw [byteWord Iu.scr wu, byteWord Iv.scr wv]
      exact widen32_inj ((Iu.tsym hL H₁.fix).trans (Iv.tsym hL H₂.fix).symm)
    · rw [byteWord Iu.scr wu, byteWord Iv.scr wv,
        unch_read32 Iu.unch (by omega_using [hnu, hsq]) (spW hc),
        unch_read32 Iv.unch (by omega_using [hnv, hsq]) (spW hc)]
      exact widen32_inj (H₁.ptr.trans H₂.ptr.symm)
  -- The doubling's facts, in a run.
  have dblW : ∀ {s₀ : State} {B : Nat}, SAfter c d J w' base T B s₀ → ∀ {u : State},
      (∃ z, TCombS.SInv (c.scombCfg d J w') c.C P base size T (c.combWords d) s₀ 1 False z 0 u) →
      WP isa (fprog (c.scombCfg d J w').F (Impl.Weierstrass.dblZAIP (c.scombCfg d J w').S
        (c.scombCfg d J w').A (c.scombCfg d J w').D.x)) u fun t =>
        HPre (c.scombCfg d J w') base size s₀ (TCombCfg.hctr 0 1) t ∧ TblMem t T (c.combWords d) ∧
        (false = false → ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ, c.sl DX], wordsVal t.mem base x c.n < c.C.p) := by
    intro s₀ B Hs u ⟨z, I⟩
    have hro := I.pre.ro hL
    have hsp₀ : u.gpr .esp = s₀.gpr .esp := I.pre.keep.1 _ (by decide)
    refine WP.withSp hsp.right.right.left (by rw [hsp₀]; exact Hs.fix.sp_lo)
      (WP.mono (TCombS.zdbl_ok hL hC hV.unit hp0 hV.fn Hs.mod I.pre (A := zmul z P) (Q := False) I.bnd
        (by rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact Hs.fix.ro_lt _ (by simp [combRo, TCombCfg.toComb]))
        (by show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact Hs.fix.a)
        False.elim) fun t ⟨Pt, kt, bt, _⟩ fr => ⟨Pt, Hs.fix.tblAt I.pre.keep.2.2 hsp₀ I.tab (by rw [kt.rd, kt.wr]) fr,
          fun _ => bt⟩)
  have pre₀ : ∀ {s : State}, Scr s base size c.dep → s.gpr .esi = 0 → HPre (c.scombCfg d J w') base size s 0 s :=
    fun hs e => ⟨hs, e, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- Round `1`.
  refine RelCT.seq ((sround_rel hc hC hSF hR H₁ H₂ ag (i := 1) (by decide) (fst := true) 0 (ct.top1 b) (ct.mov1 b)
    (ct.step b) hsp.right.left).mono (fun u v h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨⟨pre₀ H₁.scr e₁, H₁.fix.tbl, fun h => Bool.noConfusion h⟩,
        ⟨pre₀ H₂.scr e₂, H₂.fix.tbl, fun h => Bool.noConfusion h⟩⟩) (fun _ _ h => h)) ?_
  -- The doubling.
  refine RelCT.seq (((ct.dbl b).mono (fun u v h => by
      obtain ⟨⟨_, I₁⟩, ⟨_, I₂⟩⟩ := h; exact ag I₁.pre I₂.pre) (fun _ _ h => h)).wp
    (fun u v h => ⟨dblW H₁ h.1, dblW H₂ h.2⟩)) ?_
  -- Round `0`.
  refine RelCT.seq ((sround_rel hc hC hSF hR H₁ H₂ ag (i := 0) (by decide) (fst := false) (TCombCfg.hctr 0 1)
    (ct.top0 b) (ct.mov0 b) (ct.step b) hsp.right.right.right.left).mono (fun u v h => ⟨h.2.1, h.2.2⟩)
    (fun _ _ h => h)) ?_
  -- The end.
  exact (ct.tail b).mono (fun u v h => by obtain ⟨⟨_, I₁⟩, ⟨_, I₂⟩⟩ := h; exact ag I₁.pre I₂.pre)
    (fun _ _ h => h)

end

/-- `[k]G` by the comb of `TCombCfg.combS` is constant time for two arbitrary
scalars when its working space's and tables' addresses agree. -/
theorem gMulS_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hh : d.ham = true) {J w' : Nat} (ct : CombSCT c d J w') : GMulRelB c d scratchSecond := by
  intro base g₁ g₂ s₀ t₀ k₁ k₂ hs₁ hs₂ F₁ F₂ hk₁ hk₂ hb₁ hb₂ hTM₁ hTM₂ hout hap₁ hap₂ hsp₁ hsp₂ hg wf₁
    wf₂ hw he
  obtain hSF := ((hT d hcd).2 hh).2 J w' ct.short
  obtain ⟨P, hR⟩ := hSF.rows
  have h7 := hc.n10
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hN1 : 1 ≤ Cfg.sN d.w J w' := by
    unfold Cfg.sN; have : 1 ≤ d.w * J := Nat.mul_pos (by have := hSF.ww.1; omega_using [this]) hJ.1
    omega_using [this]
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  unfold Cfg.combBody
  rw [ite_eq_left hh]
  simp only [ct.short]
  have hout₂ : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g₂ .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
    rw [← hg]; exact hout
  have hedi : ∀ {x y : State}, Scr x base size c.dep → Scr y base size c.dep →
      VG.X86.Taint.Agree (τr [.edi]) x y := fun hx hy =>
    agree_regs fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact widen32_inj (hx.edi.trans hy.edi.symm)
  have prep := ct.prep.mono (P' := fun s t => s = s₀ ∧ t = t₀)
    (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact hedi hs₁ hs₂) (fun _ _ _ => trivial)
  have prep' := prep.wp (fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact ⟨combPrepare_ok hc hcd (c.combForm.b3 c.C.b) hs₁ F₁ hk₁ hb₁ hTM₁ hout hap₁ hsp₁,
      combPrepare_ok hc hcd (c.combForm.b3 c.C.b) hs₂ F₂ hk₂ hb₂ hTM₂ hout₂ hap₂ hsp₂⟩)
  refine prep'.seq ?_
  intro s t tr₁ tr₂ s' t' h e₁ e₂
  obtain ⟨_, ⟨K₁, S₁, M₁, T₁, -, -⟩, ⟨K₂, S₂, M₂, T₂, -, -⟩⟩ := h
  rw [← hg] at T₂
  have hp := ct.sprep.mono (P' := fun x y => x = s ∧ y = t)
    (fun x y h => by rcases h with ⟨rfl, rfl⟩; exact hedi S₁ S₂) (fun _ _ _ => trivial)
  have hp' := hp.wp (fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact ⟨sPrep_ok hc hN1 hN hSF.red.1 S₁ hk₁ T₁.bits, sPrep_ok hc hN1 hN hSF.red.1 S₂ hk₂ T₂.bits⟩)
  refine (hp'.seq (Q := fun _ _ => True) ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  intro x y tr₁' tr₂' x' y' h f₁ f₂
  obtain ⟨_, ⟨B₁, L₁, U₁, i₁⟩, ⟨B₂, L₂, U₂, i₂⟩⟩ := h
  have G₁ := sFixed hc S₁ T₁ U₁ L₁ B₁
  have G₂ := sFixed hc S₂ T₂ U₂ L₂ B₂
  have X₁ := S₁.of_keeps L₁ (by decide)
  have X₂ := S₂.of_keeps L₂ (by decide)
  have MM : ∀ {u v : State}, Scr u base size c.dep → ModOkW c.MP' size c.C.p u.mem base →
      Unch base (hPrepW c) u.mem v.mem → ModOkW c.MP' size c.C.p v.mem base := fun hu M U =>
    M.unch U (apart_hPrepW hc (i := MP) (by decide))
      (by have := sl_le c h7 (i := MP) (by decide); have := hu.nowrap; omega_arith)
  have N₁ := MM S₁ M₁ U₁
  have N₂ := MM S₂ M₂ U₂
  have nd : Reg.edi ∉ [Reg.eax, .ebx, .ecx, .edx, .esi] := by decide
  have ne : Reg.esp ∉ [Reg.eax, .ebx, .ecx, .edx, .esi] := by decide
  have nd' : Reg.edi ∉ [Reg.eax] := by decide
  have ne' : Reg.esp ∉ [Reg.eax] := by decide
  have wx : x.wr = s₀.wr := by rw [L₁.2.2, K₁.2.2]
  have wy : y.wr = t₀.wr := by rw [L₂.2.2, K₂.2.2]
  have dx : x.gpr .edi = s₀.gpr .edi := by rw [L₁.1 _ nd, K₁.1 _ nd']
  have dy : y.gpr .edi = t₀.gpr .edi := by rw [L₂.1 _ nd, K₂.1 _ nd']
  have qx : x.gpr .esp = s₀.gpr .esp := by rw [L₁.1 _ ne, K₁.1 _ ne']
  have qy : y.gpr .esp = t₀.gpr .esp := by rw [L₂.1 _ ne, K₂.1 _ ne']
  have eS : c.scomb d J w' = (c.scombCfg d J w').combS J w' c.sPtr := by
    unfold Cfg.scomb; rw [ct.woven, ct.looped, ct.folded]; rfl
  have spS : SpOk (c.scomb d J w') (20 + c.dep) := by rw [eS]; exact ct.sp
  have combRel : RelCT isa (fun u v => u = x ∧ v = y) (c.scomb d J w') (fun _ _ => True) := by
    intro u₀ v₀ tu tv u₁ v₁ huv g₁ g₂
    obtain ⟨hx, hy⟩ := huv
    rw [hx] at g₁
    rw [hy] at g₂
    rw [eS] at g₁ g₂
    unfold TCombCfg.combS at g₁ g₂
    refine ((((ct.init scratchSecond).mono (P' := fun u v => u = x ∧ v = y) (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact combFixed_agree wf₁ wf₂ X₁ X₂ wx wy dx dy qx qy hw he (i₁.trans i₂.symm) G₁.tsym G₂.tsym)
        (fun _ _ h => h)).wp (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨TCombS.afterPtr_ok hH hR hV X₁ N₁ hws G₁ B₁ (sBs hN hN4) (spr hc) spp (sq hc),
          TCombS.afterPtr_ok hH hR hV X₂ N₂ hws G₂ B₂ (sBs hN hN4) (spr hc) spp (sq hc)⟩)).seq
      (Q := fun _ _ => True) ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ g₁ g₂
    intro u v tr₁'' tr₂'' u' v' h g₁' g₂'
    obtain ⟨_, ⟨ku, -, su, fu, mu, bu, pu⟩, ⟨kv, -, sv', fv, mv, bv, pv⟩⟩ := h
    have nde : Reg.edi ∉ [Reg.eax] := by decide
    have nse : Reg.esi ∉ [Reg.eax] := by decide
    exact srest_rel hc hC hSF hR ct scratchSecond ⟨su, mu, fu, bu, pu⟩ ⟨sv', mv, fv, bv, pv⟩
      (combWf_keep wf₁ (by rw [ku.2.2, wx]) (by rw [ku.1 _ nde, dx]) (by rw [ku.1 _ ne', qx]))
      (combWf_keep wf₂ (by rw [kv.2.2, wy]) (by rw [kv.1 _ nde, dy]) (by rw [kv.1 _ ne', qy]))
      (by rw [ku.2.2, kv.2.2, wx, wy, hw]) (widen32_inj (su.edi.trans sv'.edi.symm))
      (by rw [ku.1 _ ne', kv.1 _ ne', qx, qy, he]) (by rw [ku.1 _ nse, i₁]) (by rw [kv.1 _ nse, i₂]) ct.sp
      _ _ _ _ _ _ ⟨rfl, rfl⟩ g₁' g₂'
  revert f₁ f₂
  rcases hfx : c.fix with _ | ⟨e, xf, yf⟩
  · intro f₁ f₂
    exact combRel _ _ _ _ _ _ ⟨rfl, rfl⟩ f₁ f₂
  · intro f₁ f₂
    refine (RelCT.seq (combRel.wp (F₁ := fun u => Scr u base size c.dep) (F₂ := fun v => Scr v base size c.dep)
      (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨WP.mono (scomb_ok hc hC hSF hN4 hSF.ev X₁ N₁ G₁ B₁ spS) fun t ht => X₁.of_keeps ht.1 (by decide),
          WP.mono (scomb_ok hc hC hSF hN4 hSF.ev X₂ N₂ G₂ B₂ spS) fun t ht => X₂.of_keeps ht.1 (by decide)⟩))
      ((ct.fix e xf yf hfx).mono (fun u v h => hedi h.2.1 h.2.2) (fun _ _ h => h))) _ _ _ _ _ _ ⟨rfl, rfl⟩ f₁ f₂

end VG.Proof.Ecdsa.X86
