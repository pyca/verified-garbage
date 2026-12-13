module

public import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.HComb
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.Instr
-- separate module: the constant time of the woven comb and of the combs of `TCombCfg.combSL` and `TCombCfg.combSF`, apart from `SCombCT.lean`'s, which the curves of `TCombCfg.combS` import

/-!
# ECDSA on x86 (32-bit): the constant time of the comb of `TCombCfg.combSW`

`[k]G` by the woven comb (`Cfg.woven`) leaks the same for any two scalars
(`gMulSW_rel`), given the taint checks of its pieces (`CombSWCT`), as for the
comb of `TCombCfg.combS` (`SCombCT.lean`). The calls of the field's functions
in a woven step take arguments whose offsets the taint checker does not
follow, so after each call no word of the working space is public to it: each
call, each chunk of the selection between them and the stores are checked
apart, from the taint in which the row's address at `Cfg.sPtr + 4` is public
too (`combSWτAt`), which both runs re-establish from what the selection keeps
(`agW`, `TCombSW.wstep_rel`). The loops' invariants are the comb's own
(`TCombSW.WInv`, with no claim on the accumulator).

The comb of `TCombCfg.combSL` (`Cfg.looped`), whose rounds are the woven comb's loop with each
full comb `stepS`, leaks the same too (`gMulSL_rel`), from the taint checks of `CombSLCT`: the
woven comb's top comb and round's end, and its steps as `SCombCT.lean`'s (`TCombSW.LInv`).

The comb of `TCombCfg.combSF` (`Cfg.folded`), of `J + 1` combs of `w` teeth in each round, leaks
the same too (`gMulSF_rel`), from the taint checks of `CombSFCT`: as Hamburg's comb, each piece
from the comb's taint (`combτAt`), the loops' invariants the comb's own (`TCombS.FLoop`, with no
claim on the accumulator).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass VG.Impl.Weierstrass.X86
open VG.Proof.Weierstrass.X86.TCombH VG.X86.Wp VG.Impl.Mont.X86 VG.Proof.Weierstrass.X86.TCombSW

variable {c : Cfg} {d : CombData} {scratchSecond : Bool}

/-- The comb's taint with the words at `p` and `p + 4` public too. -/
def combSWτAt (scratchSecond : Bool) (p : Nat) (room : Nat := 20) : VG.X86.Taint.T :=
  { combτAt scratchSecond room with
    slots := [(combRegion scratchSecond, 60, 4), (combRegion scratchSecond, p, 4), (combRegion scratchSecond, p + 4, 4)] }

/-- Agreement in the comb's taint with the words at `p` and `p + 4` public. -/
theorem combSWAgree {rm : Nat} {p : Nat} (hp : p + 8 ≤ 8192) {s t : State} (hs : VG.X86.Taint.Wf (combτAt scratchSecond rm) s)
    (ht : VG.X86.Taint.Wf (combτAt scratchSecond rm) t)
    (hw : s.wr = t.wr) (hi : s.gpr .esi = t.gpr .esi) (hd : s.gpr .edi = t.gpr .edi)
    (hsp : s.gpr .esp = t.gpr .esp)
    (h60 : s.mem.readW (VG.X86.Taint.byteAddr s (combRegion scratchSecond) 60) 32 =
      t.mem.readW (VG.X86.Taint.byteAddr t (combRegion scratchSecond) 60) 32)
    (hpp : s.mem.readW (VG.X86.Taint.byteAddr s (combRegion scratchSecond) p) 32 =
      t.mem.readW (VG.X86.Taint.byteAddr t (combRegion scratchSecond) p) 32)
    (hpt : s.mem.readW (VG.X86.Taint.byteAddr s (combRegion scratchSecond) (p + 4)) 32 =
      t.mem.readW (VG.X86.Taint.byteAddr t (combRegion scratchSecond) (p + 4)) 32) :
    VG.X86.Taint.Agree (combSWτAt scratchSecond p rm) s t := by
  refine ⟨⟨?_, fun h => by cases h⟩, fun _ => hw, ⟨hs.lens, hs.bases, hs.wbases, hs.args, hs.argBases, hs.stk,
    hs.frames, hs.room⟩, ⟨ht.lens, ht.bases, ht.wbases, ht.args, ht.argBases, ht.stk, ht.frames, ht.room⟩,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [combSWτAt, combτAt, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hi
    · exact hd
    · exact hsp
  · refine VG.X86.Taint.slotsOk_of_list rfl fun sl hsl => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl
    · cases scratchSecond
      · show 60 + 4 ≤ 8192; decide
      · show 60 + 4 ≤ 8192; decide
    · cases scratchSecond
      · show p + 4 ≤ 8192; omega_using [hp]
      · show p + 4 ≤ 8192; omega_using [hp]
    · cases scratchSecond
      · show p + 4 + 4 ≤ 8192; omega_using [hp]
      · show p + 4 + 4 ≤ 8192; omega_using [hp]
  · intro i k hk
    rw [show (combSWτAt scratchSecond p rm).slots =
      VG.Slots.ofList [(combRegion scratchSecond, 60, 4), (combRegion scratchSecond, p, 4),
        (combRegion scratchSecond, p + 4, 4)] from rfl, VG.Slots.has_ofList] at hk
    obtain ⟨sl, hmem, rfl, hlo, hhi⟩ := hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact slot_agree ⟨hhi, hlo⟩ h60
    · exact slot_agree ⟨hhi, hlo⟩ hpp
    · exact slot_agree ⟨hhi, hlo⟩ hpt
  · intro h; cases h
  · intro k hlo hhi; have : k < 0 := hhi; omega_arith

/-- The taint checks of the woven comb's pieces, and the stack it uses. -/
structure CombSWCT (c : Cfg) (d : CombData) (J w' : Nat) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b)))) (fun _ _ => True)
  sprep : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (c.sPrep (Cfg.sN d.w J w')) (fun _ _ => True)
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block ((c.scombCfg d J w').topPtr J c.sPtr ++ [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J 1)))]))
    (fun _ _ => True)
  top : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) ((c.scombCfg d J w').lTop J w' c.sPtr)
    (fun _ _ => True)
  adv : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J)), decCounter]) (fun _ _ => True)
  ent : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) ((c.scombCfg d J w').hentry 2) (fun _ _ => True)
  head : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.block ([decCounter] ++ (c.scombCfg d J w').hdigit 2 ++ (c.scombCfg d J w').selSetupR ++
      [.store (sc (c.sPtr + 4)) .edx])) (fun _ _ => True)
  ops : ∀ b, ∀ op ∈ Impl.Weierstrass.maddZIP (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').E
    (c.scombCfg d J w').D.x, RelCT isa (VG.X86.Taint.Agree (combSWτAt b c.sPtr (20 + c.dep)))
      (opCode (c.scombCfg d J w').F op) (fun _ _ => True)
  chunks : ∀ b k (hk : k < ((c.scombCfg d J w').selChunks (c.sPtr + 4) 17).length),
    RelCT isa (VG.X86.Taint.Agree (combSWτAt b c.sPtr (20 + c.dep)))
      (.block (((c.scombCfg d J w').selChunks (c.sPtr + 4) 17)[k]'hk)) (fun _ _ => True)
  stores : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSWτAt b c.sPtr (20 + c.dep))) (.block (c.scombCfg d J w').selStores)
    (fun _ _ => True)
  rest : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (.block (c.scombCfg d J w').selOne) <|
      .seq (Mont.subCall (c.scombCfg d J w').F (c.scombCfg d J w').neg (c.scombCfg d J w').zero
        (c.scombCfg d J w').E.y) <|
      .seq (.block ((c.scombCfg d J w').hsignMask 2)) <|
      .seq (.block (Impl.Weierstrass.X86.sel (2 * c.n) (c.scombCfg d J w').E.y (c.scombCfg d J w').E.y
        (c.scombCfg d J w').neg)) (.block TCombCfg.hlast)) (fun _ _ => True)
  madd : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) (c.scombCfg d J w').maddS (fun _ _ => True)
  rtail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (.block [testCounter]) <| .ite .e (.block []) <|
      .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.dblZAIP (c.scombCfg d J w').S (c.scombCfg d J w').A
        (c.scombCfg d J w').D.x)) <|
      .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)),
        testCounter]) (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
      (.block (c.scombCfg d J w').outFix)) (fun _ _ => True)
  sp : SpOk ((c.scombCfg d J w').combSW J w' c.sPtr (c.sPtr + 4)) (20 + c.dep)
  short : c.short = some (J, w')
  woven : c.woven = true
  fix : ∀ e x y, c.fix = some (e, x, y) → RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (c.sFix (Cfg.sN d.w J w') e x y)) (fun _ _ => True)

/-! ## Agreement of the two runs -/

section
variable {J w' : Nat} {base T : Addr} {s₂ t₂ : State} {B₁ B₂ : Nat}

/-- Both runs, where both keep what the rounds keep since `s₂` and `t₂`, after the top comb's row's
address is stored: they agree in the taint with it public. -/
theorem agS (hc : CfgOk c) (hSF : SFacts c d J w') {b : Bool} (H₁ : SAfter c d J w' base T B₁ s₂)
    (H₂ : SAfter c d J w' base T B₂ t₂) (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂)
    (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr) (hd : s₂.gpr .edi = t₂.gpr .edi)
    (he : s₂.gpr .esp = t₂.gpr .esp) {j : Nat} {u v : State}
    (Iu : HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u)
    (Iv : HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v) :
    VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hL := (scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev).lay
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  obtain hsq := sq hc
  have nd : Reg.edi ∉ powClob := by decide
  have ne : Reg.esp ∉ powClob := by decide
  have wu := combWf_keep wf₁ Iu.keep.2.2 (Iu.keep.1 _ nd) (Iu.keep.1 _ ne)
  have wv := combWf_keep wf₂ Iv.keep.2.2 (Iv.keep.1 _ nd) (Iv.keep.1 _ ne)
  have hnu := Iu.scr.nowrap
  have hnv := Iv.scr.nowrap
  have pW : ∀ w ∈ combWx (c.scombCfg d J w') ++ [(c.sPtr + 4, 4)], c.sPtr + 4 ≤ w.1 ∨ w.1 + w.2 ≤ c.sPtr :=
    fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact spW hc w h
      · rw [List.mem_singleton.mp h]; exact .inl (Nat.le_refl _)
  refine combSAgree (by omega_using [hsq]) wu wv (by rw [Iu.keep.2.2, Iv.keep.2.2, hw])
    (Iu.esi.trans Iv.esi.symm) (by rw [Iu.keep.1 _ nd, Iv.keep.1 _ nd, hd])
    (by rw [Iu.keep.1 _ ne, Iv.keep.1 _ ne, he]) ?_ ?_
  · rw [byteWord Iu.scr wu, byteWord Iv.scr wv]
    exact widen32_inj ((Iu.tsym hL hT H₁.fix).trans (Iv.tsym hL hT H₂.fix).symm)
  · rw [byteWord Iu.scr wu, byteWord Iv.scr wv,
      unch_read32 Iu.unch (by omega_using [hnu, hsq]) pW,
      unch_read32 Iv.unch (by omega_using [hnv, hsq]) pW]
    exact widen32_inj (H₁.ptr.trans H₂.ptr.symm)

/-- Both runs, where both keep what the selection keeps from `u₃` and `v₃`, after a woven step's
head stored the same row's address: they agree in the taint with it public too. -/
theorem agW (hc : CfgOk c) (hSF : SFacts c d J w') {b : Bool} (H₁ : SAfter c d J w' base T B₁ s₂)
    (H₂ : SAfter c d J w' base T B₂ t₂) (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂)
    (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr) (hd : s₂.gpr .edi = t₂.gpr .edi)
    (he : s₂.gpr .esp = t₂.gpr .esp) {j : Nat} {u₃ v₃ u v : State} {X : Addr} {R a₁ a₂ k : Nat}
    {ws : List (BitVec 64)}
    (P₁ : HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u₃)
    (P₂ : HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v₃)
    (t₁ : (u₃.mem.readW (off base (c.sPtr + 4)) 32).setWidth 64 = X)
    (t₂' : (v₃.mem.readW (off base (c.sPtr + 4)) 32).setWidth 64 = X)
    (S₁ : SelS (c.scombCfg d J w') base (c.scombCfg d J w').M (c.scombCfg d J w').wk
      (TCombS.zW (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').D.x) T ws R a₁ 17 u₃ k u)
    (hu : Scr u base size c.dep)
    (S₂ : SelS (c.scombCfg d J w') base (c.scombCfg d J w').M (c.scombCfg d J w').wk
      (TCombS.zW (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').D.x) T ws R a₂ 17 v₃ k v)
    (hv : Scr v base size c.dep) :
    VG.X86.Taint.Agree (combSWτAt b c.sPtr (20 + c.dep)) u v := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hL := (scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev).lay
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  obtain hsq := sq hc
  have h8 : c.sPtr + 8 ≤ 8192 := hT.le
  obtain ⟨g₁, -, w₁, o₁, -, -⟩ := S₁
  obtain ⟨g₂, -, w₂, o₂, -, -⟩ := S₂
  have nd : Reg.edi ∉ powClob := by decide
  have ne : Reg.esp ∉ powClob := by decide
  have nd' : Reg.edi ∉ [Reg.eax, .ecx, .edx] := by decide
  have ne' : Reg.esp ∉ [Reg.eax, .ecx, .edx] := by decide
  have ni' : Reg.esi ∉ [Reg.eax, .ecx, .edx] := by decide
  have wu := combWf_keep wf₁ (by rw [w₁, P₁.keep.2.2]) (by rw [g₁ _ nd', P₁.keep.1 _ nd])
    (by rw [g₁ _ ne', P₁.keep.1 _ ne])
  have wv := combWf_keep wf₂ (by rw [w₂, P₂.keep.2.2]) (by rw [g₂ _ nd', P₂.keep.1 _ nd])
    (by rw [g₂ _ ne', P₂.keep.1 _ ne])
  have hnu := hu.nowrap
  have hnv := hv.nowrap
  -- The words the selection keeps, apart from what the calls write.
  have keepW : ∀ {q : Nat} {x y : State}, q + 4 ≤ size →
      (∀ w ∈ progW (c.scombCfg d J w').M (c.scombCfg d J w').wk
        (TCombS.zW (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').D.x), q + 4 ≤ w.1 ∨ w.1 + w.2 ≤ q) →
      Outs base (progW (c.scombCfg d J w').M (c.scombCfg d J w').wk
        (TCombS.zW (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').D.x)) x.mem y.mem →
      Scr y base size c.dep → y.mem.readW (off base q) 32 = x.mem.readW (off base q) 32 := fun hq hW o hy => by
    have := hy.nowrap
    exact unch_read32 (Outs.unch o) (by omega_using [hq, this]) hW
  have inWx := fun {w : Nat × Nat} (hw : w ∈ progW (c.scombCfg d J w').M (c.scombCfg d J w').wk
      (TCombS.zW (c.scombCfg d J w').S (c.scombCfg d J w').A (c.scombCfg d J w').D.x)) =>
    TCombB.progW_combWx' TCombS.zW_ws w hw
  have hp4 : (c.scombCfg d J w').ptr + 4 ≤ size := hL.ptr_le
  refine combSWAgree h8 wu wv (by rw [w₁, w₂, P₁.keep.2.2, P₂.keep.2.2, hw])
    (by rw [g₁ _ ni', g₂ _ ni', P₁.esi, P₂.esi]) (by rw [g₁ _ nd', g₂ _ nd', P₁.keep.1 _ nd, P₂.keep.1 _ nd, hd])
    (by rw [g₁ _ ne', g₂ _ ne', P₁.keep.1 _ ne, P₂.keep.1 _ ne, he]) ?_ ?_ ?_
  · rw [byteWord hu wu, byteWord hv wv]
    show u.mem.readW (off base (c.scombCfg d J w').ptr) 32 = v.mem.readW (off base (c.scombCfg d J w').ptr) 32
    rw [keepW hp4 (fun w hw => combW_ptr hL w (inWx hw)) o₁ hu,
      keepW hp4 (fun w hw => combW_ptr hL w (inWx hw)) o₂ hv]
    exact widen32_inj ((P₁.tsym hL hT H₁.fix).trans (P₂.tsym hL hT H₂.fix).symm)
  · have pW : ∀ w ∈ combWx (c.scombCfg d J w') ++ [(c.sPtr + 4, 4)], c.sPtr + 4 ≤ w.1 ∨ w.1 + w.2 ≤ c.sPtr :=
      fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact spW hc w h
        · rw [List.mem_singleton.mp h]; exact .inl (Nat.le_refl _)
    have hn₃ := P₁.scr.nowrap
    have hn₄ := P₂.scr.nowrap
    rw [byteWord hu wu, byteWord hv wv, keepW (sq hc) (fun w hw => spW hc w (inWx hw)) o₁ hu,
      keepW (sq hc) (fun w hw => spW hc w (inWx hw)) o₂ hv,
      unch_read32 P₁.unch (by omega_using [hn₃, hsq]) pW, unch_read32 P₂.unch (by omega_using [hn₄, hsq]) pW]
    exact widen32_inj (H₁.ptr.trans H₂.ptr.symm)
  · rw [byteWord hu wu, byteWord hv wv, keepW hT.le (fun w hw => hT.wx w (inWx hw)) o₁ hu,
      keepW hT.le (fun w hw => hT.wx w (inWx hw)) o₂ hv]
    exact widen32_inj (t₁.trans t₂'.symm)


/-- A round of the woven comb in two runs, from `esi = J + 2²² i` in both. -/
theorem lround_relW (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') {P : Point c.C}
    (hR : GRows c.C P (sSpec d.w J w') d.tbl) (ct : CombSWCT c d J w') (b : Bool)
    (H₁ : SAfter c d J w' base T B₁ s₂) (H₂ : SAfter c d J w' base T B₂ t₂)
    (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂) (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr)
    (hd : s₂.gpr .edi = t₂.gpr .edi) (he : s₂.gpr .esp = t₂.gpr .esp) {i : Nat} (hi : i < 2) :
    RelCT isa (fun u v =>
      (HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ (TCombCfg.hctr J i) u ∧ TblMem u T (c.combWords d) ∧
        (i = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y, (c.scombCfg d J w').A.z,
          (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)) ∧
      (HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ (TCombCfg.hctr J i) v ∧ TblMem v T (c.combWords d) ∧
        (i = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y, (c.scombCfg d J w').A.z,
          (c.scombCfg d J w').D.x], wordsVal v.mem base x (c.scombCfg d J w').M.n < c.C.p)))
      ((c.scombCfg d J w').lRound J w' c.sPtr (c.sPtr + 4)) (fun _ _ => True) := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  have hEt := stopELay hc hSF.ww hJ hSF.k4 hN hN4 hSF.wq (i := 0) (by decide)
  have hBs' : (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ size :=
    Nat.le_trans (sBs hN hN4) (Nat.le_trans (Nat.le_add_right _ 4) (sq hc))
  have hnb : (c.scombCfg d J w').kbytes ≤ Cfg.sN d.w J w' + 1 := by
    show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  obtain ⟨hn6, hJ2, hops⟩ := hSF.woven ct.woven
  have hspR : SpOk ((c.scombCfg d J w').lRound J w' c.sPtr (c.sPtr + 4)) (20 + c.dep) :=
    TCombB.spOk_ofLoop ct.sp.right.left
  have ag : ∀ {j u v}, HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u →
      HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v → VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v :=
    fun Iu Iv => agS hc hSF H₁ H₂ wf₁ wf₂ hw hd he Iu Iv
  unfold TCombCfg.lRound at hspR ⊢
  -- The top comb.
  refine RelCT.seq (((ct.top b).mono (fun u v h => ag h.1.1 h.2.1) fun _ _ h => h).wp fun u v h =>
    ⟨ltop_ok (Qt := False) (z := 0) hH hEt hC hR hV hSF.wq.1 hc.p_lt H₁.mod hws H₁.fix H₁.bits (sBw hc hN hN4)
        hBs' H₁.ptr (spW hc) hT (Nat.le_refl _) (.inl (Nat.le_refl _)) hi hspR.left h.1.1 h.1.2.1
        (fun h0 => ⟨h.1.2.2 h0, False.elim⟩),
      ltop_ok (Qt := False) (z := 0) hH hEt hC hR hV hSF.wq.1 hc.p_lt H₂.mod hws H₂.fix H₂.bits (sBw hc hN hN4)
        hBs' H₂.ptr (spW hc) hT (Nat.le_refl _) (.inl (Nat.le_refl _)) hi hspR.left h.2.1 h.2.2.1
        (fun h0 => ⟨h.2.2.2 h0, False.elim⟩)⟩) ?_
  -- Comb `J - 1`'s counter.
  refine RelCT.seq (((ct.adv b).mono (fun u v h => ag h.2.1.1 h.2.2.1) fun _ _ h => h).wp fun u v h =>
    ⟨ladv_ok hJ hi h.2.1.1 h.2.1.2.1 h.2.1.2.2.1, ladv_ok hJ hi h.2.2.1 h.2.2.2.1 h.2.2.2.2.1⟩) ?_
  -- Its entry.
  refine RelCT.seq (((ct.ent b).mono (fun u v h => ag h.2.1.1 h.2.2.1) fun _ _ h => h).wp fun u v h =>
    ⟨lent_ok hH hC hV hc.p_lt H₁.mod hws H₁.fix hT hnb hJ2 hi hspR.right.right.left h.2.1.1 h.2.1.2.1 h.2.1.2.2,
      lent_ok hH hC hV hc.p_lt H₂.mod hws H₂.fix hT hnb hJ2 hi hspR.right.right.left h.2.2.1 h.2.2.2.1
        h.2.2.2.2⟩) ?_
  -- The woven steps.
  have hspW : SpOk ((c.scombCfg d J w').wStep (c.sPtr + 4)) (20 + c.dep) := TCombB.spOk_ofLoop hspR.right.right.right.left
  have hJ1 : J - 1 + 1 = J := Nat.sub_add_cancel hJ.1
  refine RelCT.seq ((relCountLoop (n := J - 1)
    (fun j u => ∃ z, WInv (c.scombCfg d J w') c.C P base size (c.sPtr + 4) B₁ T (c.combWords d) s₂ i False z j u)
    (fun j v => ∃ z, WInv (c.scombCfg d J w') c.C P base size (c.sPtr + 4) B₂ T (c.combWords d) t₂ i False z j v)
    (fun j h1 h2 => wstep_rel hH hC hV H₁.mod H₂.mod hws H₁.fix H₂.fix hT hnb hn6 hops hspW hi h1
      (by omega_using [h2, hJ1]) _ _ (fun _ u v Iu Iv => ag Iu Iv)
      (fun u₃ v₃ k a₁ a₂ u v P₁ P₂ t₁ t₂ S₁ hu S₂ hv => agW hc hSF H₁ H₂ wf₁ wf₂ hw hd he P₁ P₂ t₁ t₂ S₁ hu S₂ hv)
      (ct.head b) (ct.ops b) (ct.chunks b) (ct.stores b) (ct.rest b))
    (fun j u h1 h2 ⟨_, W⟩ => WP.mono (wstep_ok (Q' := False) hH hC hV hc.p_lt H₁.mod hws H₁.fix hT hnb hn6 hops
      hspW hi h1 (by omega_using [h2, hJ1]) W id False.elim) fun u' ⟨W', z'⟩ => ⟨⟨_, W'⟩, z'⟩)
    (fun j v h1 h2 ⟨_, W⟩ => WP.mono (wstep_ok (Q' := False) hH hC hV hc.p_lt H₂.mod hws H₂.fix hT hnb hn6 hops
      hspW hi h1 (by omega_using [h2, hJ1]) W id False.elim) fun v' ⟨W', z'⟩ => ⟨⟨_, W'⟩, z'⟩)
    (by omega_using [hJ2])).mono (fun u v h => ⟨⟨0, h.2.1⟩, ⟨0, h.2.2⟩⟩) fun _ _ h => h) ?_
  -- Comb `0`'s addition.
  refine RelCT.seq (((ct.madd b).mono (fun u v h => by
      obtain ⟨⟨_, W₁⟩, ⟨_, W₂⟩⟩ := h; exact ag W₁.pre W₂.pre) fun _ _ h => h).wp fun u v h => by
    obtain ⟨⟨_, W₁⟩, ⟨_, W₂⟩⟩ := h
    exact ⟨lmadd_ok hH hC hV H₁.mod H₁.fix hT hspR.right.right.right.right.left W₁,
      lmadd_ok hH hC hV H₂.mod H₂.fix hT hspR.right.right.right.right.left W₂⟩) ?_
  -- The round's end.
  exact (ct.rtail b).mono (fun u v h => ag h.2.1.1 h.2.2.1) fun _ _ h => h


/-- The top comb's row's address stored, and `esi = J + 2²²`. -/
theorem initW (hc : CfgOk c) (hSF : SFacts c d J w') {P : Point c.C} (hR : GRows c.C P (sSpec d.w J w') d.tbl)
    {s : State} {B : Nat} (hs : Scr s base size c.dep) (hM : ModOkW c.MP' size c.C.p s.mem base)
    (hF : TCombFixed (c.scombCfg d J w') c.C base size s (B % 2 ^ (2 * d.w * J)) T (c.combWords d))
    (hB : ∀ t < Cfg.sN d.w J w' + 1, s.mem (off base (c.sBits (Cfg.sN d.w J w') + t)) =
      if B.testBit t then 1 else 0) :
    WP isa (.block ((c.scombCfg d J w').topPtr J c.sPtr ++
      ([.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J 1)))] : List Instr)))
      s fun u => SAfter c d J w' base T B u ∧ u.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J 1) ∧
        Keeps [.eax, .esi] s u ∧ Unch base [(c.sPtr, 4)] s.mem u.mem := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  rw [WP.block_append_iff]
  refine WP.mono (TCombS.afterPtr_ok hH hR hV hs hM hws hF
    (fun t ht => by rw [hbits, ← sBits_eq c hN4]; exact hB t ht) (sBs hN hN4) (spr hc) spp (sq hc))
    fun s₁ ⟨k₁, U₁, hs₁, hF₁, hM₁, hB₁, hpT⟩ => ?_
  refine VG.X86.Wp.wp_movi fun s₂ u₂ => WP.block_nil ?_
  refine ⟨⟨hs₁.of_keeps u₂.keeps (by decide) (by decide), by rw [u₂.mem]; exact hM₁, ?_,
    by rw [u₂.mem]; exact hB₁, by rw [u₂.mem]; exact hpT⟩, u₂.gpr,
    (k₁.mono (by decide)).trans (u₂.keeps.mono (by decide)), by rw [u₂.mem]; exact U₁⟩
  exact ⟨by show toM _ _ _ = _; rw [u₂.mem]; exact hF₁.a, fun x hx => by rw [u₂.mem]; exact hF₁.ro_lt x hx,
    by rw [u₂.mem]; exact hF₁.zero, fun t ht => by rw [u₂.mem]; exact hF₁.bits t ht, hF₁.k_lt,
    by rw [u₂.mem]; exact hF₁.tsym, hF₁.tbl.unch (by rw [u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [u₂.mem]),
    hF₁.out, by rw [u₂.wr, u₂.other _ (by decide)]; exact hF₁.apart, by rw [u₂.other _ (by decide)]; exact hF₁.sp_lo⟩

/-- The rounds and the end of the woven comb in two runs, after `initW`. -/
theorem srestW_rel (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') {P : Point c.C}
    (hR : GRows c.C P (sSpec d.w J w') d.tbl) (ct : CombSWCT c d J w') (b : Bool)
    (H₁ : SAfter c d J w' base T B₁ s₂) (H₂ : SAfter c d J w' base T B₂ t₂)
    (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂) (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr)
    (hd : s₂.gpr .edi = t₂.gpr .edi) (he : s₂.gpr .esp = t₂.gpr .esp)
    (e₁ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J 1)) (e₂ : t₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J 1)) :
    RelCT isa (fun u v => u = s₂ ∧ v = t₂)
      (.seq (.loop ((c.scombCfg d J w').lRound J w' c.sPtr (c.sPtr + 4)) .ne) <|
        .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
          (.block (c.scombCfg d J w').outFix)) (fun _ _ => True) := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  have hEt := stopELay hc hSF.ww hJ hSF.k4 hN hN4 hSF.wq (i := 0) (by decide)
  have hBs' : (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ size :=
    Nat.le_trans (sBs hN hN4) (Nat.le_trans (Nat.le_add_right _ 4) (sq hc))
  have hnb : (c.scombCfg d J w').kbytes ≤ Cfg.sN d.w J w' + 1 := by
    show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  obtain ⟨hn6, hJ2, hops⟩ := hSF.woven ct.woven
  have hspR : SpOk ((c.scombCfg d J w').lRound J w' c.sPtr (c.sPtr + 4)) (20 + c.dep) :=
    TCombB.spOk_ofLoop ct.sp.right.left
  -- Before round `k - 1`, and after the rounds.
  let I : State → Nat → State → Prop := fun s₀ k u =>
    if k = 0 then HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₀ (TCombCfg.hctr 0 0) u ∧
      TblMem u T (c.combWords d) ∧ (∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y,
        (c.scombCfg d J w').A.z, (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)
    else HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₀ (TCombCfg.hctr J (k - 1)) u ∧
      TblMem u T (c.combWords d) ∧ (k - 1 = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y,
        (c.scombCfg d J w').A.z, (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)
  have roundW : ∀ {s₀ : State} {B : Nat}, SAfter c d J w' base T B s₀ → ∀ k u, 1 ≤ k → k ≤ 2 → I s₀ k u →
      WP isa ((c.scombCfg d J w').lRound J w' c.sPtr (c.sPtr + 4)) u fun u' =>
        I s₀ (k - 1) u' ∧ u'.zf = some (decide (k - 1 = 0)) := by
    intro s₀ B Hs k u h1 h2 Iu
    simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at Iu
    refine WP.mono (lround_ok (B := B) hH hEt hC hR hV hSF.wq.1 hc.p_lt Hs.mod hws Hs.fix Hs.bits (sBw hc hN hN4)
      hBs' Hs.ptr (spW hc) hT hnb (Nat.le_refl _) (.inl (Nat.le_refl _)) hn6 hops hJ2 (i := k - 1)
      (by omega_using [h2]) hspR (z := 0) Iu.1 Iu.2.1 (fun _ => False) (fun h0 => ⟨Iu.2.2 h0, False.elim⟩)
      (fun _ _ _ h => h) (fun _ _ _ h => h.elim)) fun u' ⟨Iu', tu', bu', _, zu'⟩ => ?_
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · simp only [I, show ¬ (1 - 1 = 1) from by decide, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨⟨Iu', tu', bu'⟩, zu'⟩
    · simp only [I, show 2 - 1 = 1 from rfl, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨⟨Iu', tu', fun _ => bu'⟩, zu'⟩
  have ag : ∀ {j u v}, HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u →
      HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v → VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v :=
    fun Iu Iv => agS hc hSF H₁ H₂ wf₁ wf₂ hw hd he Iu Iv
  refine RelCT.seq ((relCountLoop (n := 2) (I s₂) (I t₂) (fun k h1 h2 => (lround_relW hc hC hSF hR ct b H₁ H₂
      wf₁ wf₂ hw hd he (i := k - 1) (by omega_using [h2])).mono (fun u v h => by
        simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at h
        exact h) fun _ _ h => h)
    (fun k u h1 h2 Iu => roundW H₁ k u h1 h2 Iu) (fun k v h1 h2 Iv => roundW H₂ k v h1 h2 Iv) (by decide)).mono
    (fun u v ⟨r₁, r₂⟩ => by
      subst r₁; subst r₂
      simp only [I, show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show 2 - 1 = 1 from rfl]
      exact ⟨⟨⟨H₁.scr, e₁, Keeps.refl _ _, Unch.refl _ _ _⟩, H₁.fix.tbl, fun h => absurd h (by decide)⟩,
        ⟨⟨H₂.scr, e₂, Keeps.refl _ _, Unch.refl _ _ _⟩, H₂.fix.tbl, fun h => absurd h (by decide)⟩⟩)
    fun _ _ h => h) ?_
  exact (ct.tail b).mono (fun u v h => by
    simp only [I, ↓reduceIte] at h
    exact ag h.1.1 h.2.1) fun _ _ h => h

end

/-- `[k]G` by the woven comb is constant time for two arbitrary scalars when its working space's
and tables' addresses agree. -/
theorem gMulSW_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hh : d.ham = true) {J w' : Nat} (ct : CombSWCT c d J w') : GMulRelB c d scratchSecond := by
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
  have eS : c.scomb d J w' = (c.scombCfg d J w').combSW J w' c.sPtr (c.sPtr + 4) := by
    unfold Cfg.scomb; rw [ct.woven]; rfl
  have spS : SpOk (c.scomb d J w') (20 + c.dep) := by rw [eS]; exact ct.sp
  have combRel : RelCT isa (fun u v => u = x ∧ v = y) (c.scomb d J w') (fun _ _ => True) := by
    intro u₀ v₀ tu tv u₁ v₁ huv g₁ g₂
    obtain ⟨hx, hy⟩ := huv
    rw [hx] at g₁
    rw [hy] at g₂
    rw [eS] at g₁ g₂
    unfold TCombCfg.combSW at g₁ g₂
    refine ((((ct.init scratchSecond).mono (P' := fun u v => u = x ∧ v = y) (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact combFixed_agree wf₁ wf₂ X₁ X₂ wx wy dx dy qx qy hw he (i₁.trans i₂.symm) G₁.tsym G₂.tsym)
        (fun _ _ h => h)).wp (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨initW hc hSF hR X₁ N₁ G₁ B₁, initW hc hSF hR X₂ N₂ G₂ B₂⟩)).seq
      (Q := fun _ _ => True) ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ g₁ g₂
    intro u v tr₁'' tr₂'' u' v' h g₁' g₂'
    obtain ⟨_, ⟨Hu, eu, ku, -⟩, ⟨Hv, ev, kv, -⟩⟩ := h
    have nde : Reg.edi ∉ [Reg.eax, .esi] := by decide
    have nse : Reg.esp ∉ [Reg.eax, .esi] := by decide
    exact srestW_rel hc hC hSF hR ct scratchSecond Hu Hv
      (combWf_keep wf₁ (by rw [ku.2.2, wx]) (by rw [ku.1 _ nde, dx]) (by rw [ku.1 _ nse, qx]))
      (combWf_keep wf₂ (by rw [kv.2.2, wy]) (by rw [kv.1 _ nde, dy]) (by rw [kv.1 _ nse, qy]))
      (by rw [ku.2.2, kv.2.2, wx, wy, hw]) (widen32_inj (Hu.scr.edi.trans Hv.scr.edi.symm))
      (by rw [ku.1 _ nse, kv.1 _ nse, qx, qy, he]) eu ev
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


/-! ## The rounds one loop, without weaving (`TCombCfg.combSL`) -/

/-- The taint checks of the pieces of the comb of `TCombCfg.combSL`, and the stack it uses: the woven
comb's start, top comb, round's end and end (`CombSWCT`), and its full combs `stepS`. -/
structure CombSLCT (c : Cfg) (d : CombData) (J w' : Nat) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b)))) (fun _ _ => True)
  sprep : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (c.sPrep (Cfg.sN d.w J w')) (fun _ _ => True)
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block ((c.scombCfg d J w').topPtr J c.sPtr ++ [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr J 1)))]))
    (fun _ _ => True)
  top : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) ((c.scombCfg d J w').lTop J w' c.sPtr)
    (fun _ _ => True)
  adv : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J))]) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep))) (c.scombCfg d J w').stepS (fun _ _ => True)
  rtail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (.block [testCounter]) <| .ite .e (.block []) <|
      .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.dblZAIP (c.scombCfg d J w').S (c.scombCfg d J w').A
        (c.scombCfg d J w').D.x)) <|
      .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)),
        testCounter]) (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)))
    (.seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
      (.block (c.scombCfg d J w').outFix)) (fun _ _ => True)
  sp : SpOk ((c.scombCfg d J w').combSL J w' c.sPtr) (20 + c.dep)
  short : c.short = some (J, w')
  woven : c.woven = false
  looped : c.looped = true
  fix : ∀ e x y, c.fix = some (e, x, y) → RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (c.sFix (Cfg.sN d.w J w') e x y)) (fun _ _ => True)

section
variable {J w' : Nat} {base T : Addr} {s₂ t₂ : State} {B₁ B₂ : Nat}

/-- A round of the comb of `TCombCfg.combSL` in two runs, from `esi = J + 2²² i` in both. -/
theorem lround_relL (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') {P : Point c.C}
    (hR : GRows c.C P (sSpec d.w J w') d.tbl) (ct : CombSLCT c d J w') (b : Bool)
    (H₁ : SAfter c d J w' base T B₁ s₂) (H₂ : SAfter c d J w' base T B₂ t₂)
    (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂) (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr)
    (hd : s₂.gpr .edi = t₂.gpr .edi) (he : s₂.gpr .esp = t₂.gpr .esp) {i : Nat} (hi : i < 2) :
    RelCT isa (fun u v =>
      (HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ (TCombCfg.hctr J i) u ∧ TblMem u T (c.combWords d) ∧
        (i = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y, (c.scombCfg d J w').A.z,
          (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)) ∧
      (HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ (TCombCfg.hctr J i) v ∧ TblMem v T (c.combWords d) ∧
        (i = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y, (c.scombCfg d J w').A.z,
          (c.scombCfg d J w').D.x], wordsVal v.mem base x (c.scombCfg d J w').M.n < c.C.p)))
      ((c.scombCfg d J w').lRoundL J w' c.sPtr) (fun _ _ => True) := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  have hEt := stopELay hc hSF.ww hJ hSF.k4 hN hN4 hSF.wq (i := 0) (by decide)
  have hBs' : (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ size :=
    Nat.le_trans (sBs hN hN4) (Nat.le_trans (Nat.le_add_right _ 4) (sq hc))
  have hnb : (c.scombCfg d J w').kbytes ≤ Cfg.sN d.w J w' + 1 := by
    show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  have hspR : SpOk ((c.scombCfg d J w').lRoundL J w' c.sPtr) (20 + c.dep) :=
    TCombB.spOk_ofLoop ct.sp.right.left
  have ag : ∀ {j u v}, HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u →
      HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v → VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v :=
    fun Iu Iv => agS hc hSF H₁ H₂ wf₁ wf₂ hw hd he Iu Iv
  unfold TCombCfg.lRoundL at hspR ⊢
  -- The top comb.
  refine RelCT.seq (((ct.top b).mono (fun u v h => ag h.1.1 h.2.1) fun _ _ h => h).wp fun u v h =>
    ⟨ltop_ok (Qt := False) (z := 0) hH hEt hC hR hV hSF.wq.1 hc.p_lt H₁.mod hws H₁.fix H₁.bits (sBw hc hN hN4)
        hBs' H₁.ptr (spW hc) hT (Nat.le_refl _) (.inl (Nat.le_refl _)) hi hspR.left h.1.1 h.1.2.1
        (fun h0 => ⟨h.1.2.2 h0, False.elim⟩),
      ltop_ok (Qt := False) (z := 0) hH hEt hC hR hV hSF.wq.1 hc.p_lt H₂.mod hws H₂.fix H₂.bits (sBw hc hN hN4)
        hBs' H₂.ptr (spW hc) hT (Nat.le_refl _) (.inl (Nat.le_refl _)) hi hspR.left h.2.1 h.2.2.1
        (fun h0 => ⟨h.2.2.2 h0, False.elim⟩)⟩) ?_
  -- Comb `J`'s counter.
  refine RelCT.seq (((ct.adv b).mono (fun u v h => ag h.2.1.1 h.2.2.1) fun _ _ h => h).wp fun u v h =>
    ⟨ladvL_ok (P := P) (Q := False) (z := 0) hJ hi h.2.1.1 h.2.1.2.1 h.2.1.2.2.1 False.elim,
      ladvL_ok (P := P) (Q := False) (z := 0) hJ hi h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 False.elim⟩) ?_
  -- The full combs.
  have hspS : SpOk (c.scombCfg d J w').stepS (20 + c.dep) := TCombB.spOk_ofLoop hspR.right.right.left
  refine RelCT.seq ((relCountLoop (n := J)
    (fun j u => ∃ z, LInv (c.scombCfg d J w') c.C P base size (c.sPtr + 4) T (c.combWords d) s₂ i False z j u)
    (fun j v => ∃ z, LInv (c.scombCfg d J w') c.C P base size (c.sPtr + 4) T (c.combWords d) t₂ i False z j v)
    (fun _ _ _ => (ct.step b).mono (fun u v h => by
      obtain ⟨⟨_, I₁⟩, ⟨_, I₂⟩⟩ := h; exact ag I₁.pre I₂.pre) (fun _ _ h => h))
    (fun j u h1 h2 ⟨_, L⟩ => WP.mono (lstep_ok (B := B₁) hH hC hV hc.p_lt H₁.mod hws H₁.fix hT hnb hspS hi h1 h2 L
      id False.elim) fun u' ⟨L', z'⟩ => ⟨⟨_, L'⟩, z'⟩)
    (fun j v h1 h2 ⟨_, L⟩ => WP.mono (lstep_ok (B := B₂) hH hC hV hc.p_lt H₂.mod hws H₂.fix hT hnb hspS hi h1 h2 L
      id False.elim) fun v' ⟨L', z'⟩ => ⟨⟨_, L'⟩, z'⟩)
    hJ.1).mono (fun u v h => ⟨⟨0, h.2.1⟩, ⟨0, h.2.2⟩⟩) fun _ _ h => h) ?_
  -- The round's end.
  exact (ct.rtail b).mono (fun u v h => by obtain ⟨⟨_, L₁⟩, ⟨_, L₂⟩⟩ := h; exact ag L₁.pre L₂.pre)
    fun _ _ h => h

/-- The rounds and the end of the comb of `TCombCfg.combSL` in two runs, after `initW`. -/
theorem srestL_rel (hc : CfgOk c) (hC : Law c.C) (hSF : SFacts c d J w') {P : Point c.C}
    (hR : GRows c.C P (sSpec d.w J w') d.tbl) (ct : CombSLCT c d J w') (b : Bool)
    (H₁ : SAfter c d J w' base T B₁ s₂) (H₂ : SAfter c d J w' base T B₂ t₂)
    (wf₁ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) s₂) (wf₂ : VG.X86.Taint.Wf (combτAt b (20 + c.dep)) t₂) (hw : s₂.wr = t₂.wr)
    (hd : s₂.gpr .edi = t₂.gpr .edi) (he : s₂.gpr .esp = t₂.gpr .esp)
    (e₁ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J 1)) (e₂ : t₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J 1)) :
    RelCT isa (fun u v => u = s₂ ∧ v = t₂)
      (.seq (.loop ((c.scombCfg d J w').lRoundL J w' c.sPtr) .ne) <|
        .seq (fprog (c.scombCfg d J w').F (Impl.Weierstrass.ztohIP (c.scombCfg d J w').A (c.scombCfg d J w').D.x))
          (.block (c.scombCfg d J w').outFix)) (fun _ _ => True) := by
  have hJ := hSF.jb
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hN4 : Cfg.sN d.w J w' % 4 = 0 := hSF.n4
  have hH := scombHLay (d := d) hc hSF.ww hJ hSF.k4 hN hN4 hSF.ev
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hT := stslot hc hN hN4 (d := d) (J := J) (w' := w')
  have hEt := stopELay hc hSF.ww hJ hSF.k4 hN hN4 hSF.wq (i := 0) (by decide)
  have hBs' : (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ size :=
    Nat.le_trans (sBs hN hN4) (Nat.le_trans (Nat.le_add_right _ 4) (sq hc))
  have hnb : (c.scombCfg d J w').kbytes ≤ Cfg.sN d.w J w' + 1 := by
    show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  have hspR : SpOk ((c.scombCfg d J w').lRoundL J w' c.sPtr) (20 + c.dep) :=
    TCombB.spOk_ofLoop ct.sp.right.left
  -- Before round `k - 1`, and after the rounds.
  let I : State → Nat → State → Prop := fun s₀ k u =>
    if k = 0 then HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₀ (TCombCfg.hctr 0 0) u ∧
      TblMem u T (c.combWords d) ∧ (∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y,
        (c.scombCfg d J w').A.z, (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)
    else HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₀ (TCombCfg.hctr J (k - 1)) u ∧
      TblMem u T (c.combWords d) ∧ (k - 1 = 0 → ∀ x ∈ [(c.scombCfg d J w').A.x, (c.scombCfg d J w').A.y,
        (c.scombCfg d J w').A.z, (c.scombCfg d J w').D.x], wordsVal u.mem base x (c.scombCfg d J w').M.n < c.C.p)
  have roundW : ∀ {s₀ : State} {B : Nat}, SAfter c d J w' base T B s₀ → ∀ k u, 1 ≤ k → k ≤ 2 → I s₀ k u →
      WP isa ((c.scombCfg d J w').lRoundL J w' c.sPtr) u fun u' =>
        I s₀ (k - 1) u' ∧ u'.zf = some (decide (k - 1 = 0)) := by
    intro s₀ B Hs k u h1 h2 Iu
    simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at Iu
    refine WP.mono (lroundL_ok (B := B) hH hEt hC hR hV hSF.wq.1 hc.p_lt Hs.mod hws Hs.fix Hs.bits (sBw hc hN hN4)
      hBs' Hs.ptr (spW hc) hT hnb (Nat.le_refl _) (.inl (Nat.le_refl _)) (i := k - 1)
      (by omega_using [h2]) hspR (z := 0) Iu.1 Iu.2.1 (fun _ => False) (fun h0 => ⟨Iu.2.2 h0, False.elim⟩)
      (fun _ _ _ h => h) (fun _ _ _ h => h.elim)) fun u' ⟨Iu', tu', bu', _, zu'⟩ => ?_
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · simp only [I, show ¬ (1 - 1 = 1) from by decide, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨⟨Iu', tu', bu'⟩, zu'⟩
    · simp only [I, show 2 - 1 = 1 from rfl, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨⟨Iu', tu', fun _ => bu'⟩, zu'⟩
  have ag : ∀ {j u v}, HPreT (c.scombCfg d J w') base size (c.sPtr + 4) s₂ j u →
      HPreT (c.scombCfg d J w') base size (c.sPtr + 4) t₂ j v → VG.X86.Taint.Agree (combSτAt b c.sPtr (20 + c.dep)) u v :=
    fun Iu Iv => agS hc hSF H₁ H₂ wf₁ wf₂ hw hd he Iu Iv
  refine RelCT.seq ((relCountLoop (n := 2) (I s₂) (I t₂) (fun k h1 h2 => (lround_relL hc hC hSF hR ct b H₁ H₂
      wf₁ wf₂ hw hd he (i := k - 1) (by omega_using [h2])).mono (fun u v h => by
        simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at h
        exact h) fun _ _ h => h)
    (fun k u h1 h2 Iu => roundW H₁ k u h1 h2 Iu) (fun k v h1 h2 Iv => roundW H₂ k v h1 h2 Iv) (by decide)).mono
    (fun u v ⟨r₁, r₂⟩ => by
      subst r₁; subst r₂
      simp only [I, show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show 2 - 1 = 1 from rfl]
      exact ⟨⟨⟨H₁.scr, e₁, Keeps.refl _ _, Unch.refl _ _ _⟩, H₁.fix.tbl, fun h => absurd h (by decide)⟩,
        ⟨⟨H₂.scr, e₂, Keeps.refl _ _, Unch.refl _ _ _⟩, H₂.fix.tbl, fun h => absurd h (by decide)⟩⟩)
    fun _ _ h => h) ?_
  exact (ct.tail b).mono (fun u v h => by
    simp only [I, ↓reduceIte] at h
    exact ag h.1.1 h.2.1) fun _ _ h => h

end

/-- `[k]G` by the comb of `TCombCfg.combSL` is constant time for two arbitrary scalars when its working space's
and tables' addresses agree. -/
theorem gMulSL_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hh : d.ham = true) {J w' : Nat} (ct : CombSLCT c d J w') : GMulRelB c d scratchSecond := by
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
  have eS : c.scomb d J w' = (c.scombCfg d J w').combSL J w' c.sPtr := by
    unfold Cfg.scomb; rw [ct.woven, ct.looped]; rfl
  have spS : SpOk (c.scomb d J w') (20 + c.dep) := by rw [eS]; exact ct.sp
  have combRel : RelCT isa (fun u v => u = x ∧ v = y) (c.scomb d J w') (fun _ _ => True) := by
    intro u₀ v₀ tu tv u₁ v₁ huv g₁ g₂
    obtain ⟨hx, hy⟩ := huv
    rw [hx] at g₁
    rw [hy] at g₂
    rw [eS] at g₁ g₂
    unfold TCombCfg.combSL at g₁ g₂
    refine ((((ct.init scratchSecond).mono (P' := fun u v => u = x ∧ v = y) (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact combFixed_agree wf₁ wf₂ X₁ X₂ wx wy dx dy qx qy hw he (i₁.trans i₂.symm) G₁.tsym G₂.tsym)
        (fun _ _ h => h)).wp (fun u v h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨initW hc hSF hR X₁ N₁ G₁ B₁, initW hc hSF hR X₂ N₂ G₂ B₂⟩)).seq
      (Q := fun _ _ => True) ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ g₁ g₂
    intro u v tr₁'' tr₂'' u' v' h g₁' g₂'
    obtain ⟨_, ⟨Hu, eu, ku, -⟩, ⟨Hv, ev, kv, -⟩⟩ := h
    have nde : Reg.edi ∉ [Reg.eax, .esi] := by decide
    have nse : Reg.esp ∉ [Reg.eax, .esi] := by decide
    exact srestL_rel hc hC hSF hR ct scratchSecond Hu Hv
      (combWf_keep wf₁ (by rw [ku.2.2, wx]) (by rw [ku.1 _ nde, dx]) (by rw [ku.1 _ nse, qx]))
      (combWf_keep wf₂ (by rw [kv.2.2, wy]) (by rw [kv.1 _ nde, dy]) (by rw [kv.1 _ nse, qy]))
      (by rw [ku.2.2, kv.2.2, wx, wy, hw]) (widen32_inj (Hu.scr.edi.trans Hv.scr.edi.symm))
      (by rw [ku.1 _ nse, kv.1 _ nse, qx, qy, he]) eu ev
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


/-! ## Every comb of `w` teeth, the rounds one loop (`TCombCfg.combSF`) -/

section
open VG.Proof.Weierstrass.X86.TCombS

/-- The comb of `TCombCfg.combSF` leaks the same in two runs, given that its pieces do from
states that agree wherever both runs are before a comb (`HPre`). -/
theorem combSF_rel {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {J B₁ B₂ : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} {A : State → State → Prop}
    (hH : HLay K size 2 (J + 1)) (hC : Law C) (hV : HVals K C P 2 (J + 1) tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ t₀ : State} (hs₁ : Scr s₀ base size (Mont.mulDepth K.F)) (hs₂ : Scr t₀ base size (Mont.mulDepth K.F))
    (hM₁ : ModOkW K.M size C.p s₀.mem base) (hM₂ : ModOkW K.M size C.p t₀.mem base)
    (hF₁ : TCombFixed K C base size s₀ (B₁ % 2 ^ K.kbytes) T
      (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hF₂ : TCombFixed K C base size t₀ (B₂ % 2 ^ K.kbytes) T
      (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (e₁ : s₀.gpr .esi = 0) (e₂ : t₀.gpr .esi = 0)
    (ag : ∀ {j s t}, HPre K base size s₀ j s → HPre K base size t₀ j t → A s t)
    (init : RelCT isa A (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr (J + 1) 1)))])
      (fun _ _ => True))
    (step : RelCT isa A (K.stepF (J + 1)) (fun _ _ => True))
    (rtail : RelCT isa A
      (.seq (.block [testCounter]) <| .ite .e (.block []) <| .seq (fprog K.F (Impl.Weierstrass.dblZAIP K.S K.A K.D.x)) <|
        .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 (J + 1))),
          testCounter]) (fun _ _ => True))
    (tail : RelCT isa A (.seq (fprog K.F (Impl.Weierstrass.ztohIP K.A K.D.x)) (.block K.outFix)) (fun _ _ => True))
    (hsp : SpOk (K.combSF (J + 1)) (20 + Mont.mulDepth K.F)) :
    RelCT isa (fun s t => s = s₀ ∧ t = t₀) (K.combSF (J + 1)) (fun _ _ => True) := by
  have hspR : SpOk (K.roundF (J + 1)) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hsp.right.left
  have hspR' := hspR
  unfold TCombCfg.roundF at hspR'
  have hspS : SpOk (K.stepF (J + 1)) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hspR'.left
  -- Before round `k - 1`, and after the rounds, with no claim on the accumulator.
  let I : State → Nat → Nat → State → Prop := fun s₀ B k u =>
    if k = 0 then HPre K base size s₀ (TCombCfg.hctr 0 0) u ∧
      TblMem u T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal u.mem base x K.M.n < C.p)
    else FLoop K C P base size B J T tbl s₀ (k - 1) (fun _ => False) 0 (J + 1) u
  have roundW : ∀ {s₀ : State} {B : Nat}, ModOkW K.M size C.p s₀.mem base →
      TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T
        (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) →
      ∀ k u, 1 ≤ k → k ≤ 2 → I s₀ B k u →
      WP isa (K.roundF (J + 1)) u fun u' => I s₀ B (k - 1) u' ∧ u'.zf = some (decide (k - 1 = 0)) := by
    intro s₀ B hM hF k u h1 h2 Iu
    simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at Iu
    refine WP.mono (roundF_ok hH hC hV hpn hM hF hspR (i := k - 1) (by omega_using [h2]) Iu (fun _ => rfl)
      (fun _ _ _ h => h) (fun _ _ _ _ h => h.elim)) fun u' ⟨Iu', tu', bu', _, zu'⟩ => ?_
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · simp only [I, show ¬ (1 - 1 = 1) from by decide, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨⟨Iu', tu', bu'⟩, zu'⟩
    · simp only [I, show 2 - 1 = 1 from rfl, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at Iu' zu' ⊢
      exact ⟨.inr ⟨fun h => absurd h (by decide), ⟨Iu', tu', bu', False.elim⟩⟩, zu'⟩
  -- A round in two runs.
  have round : ∀ k, 1 ≤ k → k ≤ 2 → RelCT isa (fun u v => I s₀ B₁ k u ∧ I t₀ B₂ k v)
      (K.roundF (J + 1)) (fun _ _ => True) := fun k h1 h2 => by
    unfold TCombCfg.roundF
    refine RelCT.seq ((relCountLoop (n := J + 1)
      (FLoop K C P base size B₁ J T tbl s₀ (k - 1) (fun _ => False) 0)
      (FLoop K C P base size B₂ J T tbl t₀ (k - 1) (fun _ => False) 0)
      (fun _ _ _ => step.mono (fun _ _ h => ag h.1.pre h.2.pre) (fun _ _ h => h))
      (fun j u g1 g2 L => floopStep_ok hH hC hV hpn hM₁ hF₁ hspS (by omega_using [h2]) (fun _ => rfl)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h.elim) g1 g2 L)
      (fun j v g1 g2 L => floopStep_ok hH hC hV hpn hM₂ hF₂ hspS (by omega_using [h2]) (fun _ => rfl)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h.elim) g1 g2 L)
      (by omega_using [])).mono (fun u v h => by
        simp only [I, show k ≠ 0 by omega_using [h1], ↓reduceIte] at h
        exact h) (fun _ _ h => h)) ?_
    exact rtail.mono (fun _ _ h => ag h.1.pre h.2.pre) (fun _ _ h => h)
  have pre₀ : ∀ {s : State}, Scr s base size (Mont.mulDepth K.F) → s.gpr .esi = 0 → HPre K base size s 0 s := fun hs e =>
    ⟨hs, e, Keeps.refl _ _, Unch.refl _ _ _⟩
  have initW : ∀ {s : State} {B : Nat}, Scr s base size (Mont.mulDepth K.F) → s.gpr .esi = 0 →
      TCombFixed K C base size s (B % 2 ^ K.kbytes) T
        (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) →
      WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr (J + 1) 1)))]) s fun u => I s B 2 u :=
    fun hs e hF => WP.mono (movEsi_ok (K := K) (TCombCfg.hctr (J + 1) 1) (pre₀ hs e)) fun u ⟨I₁, m₁, r₁, w₁⟩ => by
      simp only [I, show (2 : Nat) ≠ 0 from by decide, ↓reduceIte]
      exact .inl ⟨rfl, rfl, I₁, hF.tbl.unch (by rw [r₁, w₁]) (fun _ _ _ _ => by rw [m₁])⟩
  unfold TCombCfg.combSF
  refine RelCT.seq ((init.mono (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact ag (pre₀ hs₁ e₁) (pre₀ hs₂ e₂))
    (fun _ _ h => h)).wp (fun s t h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨initW hs₁ e₁ hF₁, initW hs₂ e₂ hF₂⟩)) ?_
  refine RelCT.seq ((relCountLoop (n := 2) (I s₀ B₁) (I t₀ B₂) round (roundW hM₁ hF₁) (roundW hM₂ hF₂)
    (by decide)).mono (fun _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ h => h)) ?_
  exact tail.mono (fun u v h => by
    simp only [I, ↓reduceIte] at h
    exact ag h.1.1 h.2.1) (fun _ _ h => h)

end

/-- The taint checks of the pieces of the comb of `TCombCfg.combSF`, of `J + 1` combs of `w`
teeth, and the stack it uses: each from the comb's taint (`combτAt`), as Hamburg's comb's. -/
structure CombSFCT (c : Cfg) (d : CombData) (J w' : Nat) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b)))) (fun _ _ => True)
  sprep : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (c.sPrep (Cfg.sN d.w J w')) (fun _ _ => True)
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr (J + 1) 1)))]) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.scombCfg d (J + 1) 0).stepF (J + 1))
    (fun _ _ => True)
  rtail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.seq (.block [testCounter]) <| .ite .e (.block []) <|
      .seq (fprog (c.scombCfg d (J + 1) 0).F (Impl.Weierstrass.dblZAIP (c.scombCfg d (J + 1) 0).S
        (c.scombCfg d (J + 1) 0).A (c.scombCfg d (J + 1) 0).D.x)) <|
      .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 (J + 1))),
        testCounter]) (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.seq (fprog (c.scombCfg d (J + 1) 0).F (Impl.Weierstrass.ztohIP (c.scombCfg d (J + 1) 0).A
      (c.scombCfg d (J + 1) 0).D.x)) (.block (c.scombCfg d (J + 1) 0).outFix)) (fun _ _ => True)
  sp : SpOk ((c.scombCfg d (J + 1) 0).combSF (J + 1)) (20 + c.dep)
  short : c.short = some (J, w')
  woven : c.woven = false
  looped : c.looped = false
  folded : c.folded = true
  fix : ∀ e x y, c.fix = some (e, x, y) → RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (c.sFix (Cfg.sN d.w J w') e x y)) (fun _ _ => True)

/-- `[k]G` by the comb of `TCombCfg.combSF` is constant time for two arbitrary scalars when its working space's
and tables' addresses agree. -/
theorem gMulSF_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hh : d.ham = true) {J w' : Nat} (ct : CombSFCT c d J w') : GMulRelB c d scratchSecond := by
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
  have eS : c.scomb d J w' = (c.scombCfg d (J + 1) 0).combSF (J + 1) := by
    unfold Cfg.scomb; rw [ct.woven, ct.looped, ct.folded]; rfl
  have spS : SpOk (c.scomb d J w') (20 + c.dep) := by rw [eS]; exact ct.sp
  -- The comb of `J + 1` combs of `w` teeth: its layout, values and fixed facts.
  obtain ⟨rfl, hJ8⟩ := hSF.folded ct.folded
  have eN : Cfg.sN d.w (J + 1) 0 = Cfg.sN d.w J d.w := by unfold Cfg.sN; rw [Nat.mul_succ, Nat.add_zero]
  have hH' := scombHLay (d := d) (J := J + 1) (w' := 0) hc hSF.ww ⟨by omega_using [], hJ8⟩
    (by rw [show 2 * d.w * (J + 1) = Cfg.sN d.w J d.w by unfold Cfg.sN; rw [Nat.mul_assoc, Nat.mul_succ]]
        exact hN4)
    (by rw [eN]; exact hN) (by rw [eN]; exact hN4) hSF.ev
  have hL' := hH'.lay
  have G₁' := sFixed (J := J + 1) (w' := 0) hc S₁ T₁ U₁ L₁ (by rw [eN]; exact B₁)
  have G₂' := sFixed (J := J + 1) (w' := 0) hc S₂ T₂ U₂ L₂ (by rw [eN]; exact B₂)
  have ag : ∀ {j : Nat} {u v : State}, TCombH.HPre (c.scombCfg d (J + 1) 0) base size x j u →
      TCombH.HPre (c.scombCfg d (J + 1) 0) base size y j v → VG.X86.Taint.Agree (combτAt scratchSecond (20 + c.dep)) u v := by
    intro j u v I₁ I₂
    have nd'' : Reg.edi ∉ powClob := by decide
    have ne'' : Reg.esp ∉ powClob := by decide
    have w₁ : u.wr = s₀.wr := by rw [I₁.keep.2.2, L₁.2.2, K₁.2.2]
    have w₂ : v.wr = t₀.wr := by rw [I₂.keep.2.2, L₂.2.2, K₂.2.2]
    have d₁ : u.gpr .edi = s₀.gpr .edi := by rw [I₁.keep.1 _ nd'', L₁.1 _ nd, K₁.1 _ nd']
    have d₂ : v.gpr .edi = t₀.gpr .edi := by rw [I₂.keep.1 _ nd'', L₂.1 _ nd, K₂.1 _ nd']
    have q₁ : u.gpr .esp = s₀.gpr .esp := by rw [I₁.keep.1 _ ne'', L₁.1 _ ne, K₁.1 _ ne']
    have q₂ : v.gpr .esp = t₀.gpr .esp := by rw [I₂.keep.1 _ ne'', L₂.1 _ ne, K₂.1 _ ne']
    have p₁ := I₁.tsym hL' G₁'
    have p₂ := I₂.tsym hL' G₂'
    exact combFixed_agree wf₁ wf₂ I₁.scr I₂.scr w₁ w₂ d₁ d₂ q₁ q₂ hw he (I₁.esi.trans I₂.esi.symm) p₁ p₂
  have combRel : RelCT isa (fun u v => u = x ∧ v = y) (c.scomb d J d.w) (fun _ _ => True) := by
    rw [eS]
    have hpn' : c.C.p < 2 ^ (64 * (c.scombCfg d (J + 1) 0).M.n) := hc.p_lt
    have N₁' : ModOkW (c.scombCfg d (J + 1) 0).M size c.C.p x.mem base := N₁
    have N₂' : ModOkW (c.scombCfg d (J + 1) 0).M size c.C.p y.mem base := N₂
    have eW : c.combWords d = VG.Impl.Weierstrass.tcombWords (c.scombCfg d (J + 1) 0).M.n
        (2 ^ (64 * (c.scombCfg d (J + 1) 0).M.n)) c.C.p d.tbl := rfl
    rw [eW] at G₁' G₂'
    exact combSF_rel (K := c.scombCfg d (J + 1) 0) (tbl := d.tbl) hH' hC (sValsW hc hR) hpn' X₁ X₂ N₁' N₂'
      G₁' G₂' i₁ i₂ ag (ct.init scratchSecond)
      (ct.step scratchSecond) (ct.rtail scratchSecond) (ct.tail scratchSecond) ct.sp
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
