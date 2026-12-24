module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P384GroupRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainMath
public import VerifiedGarbage.Proof.Weierstrass.Plane
import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.CallLay

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain, run

Between windows the chain holds `kR`: a window's elements (`wK0`) and the other lanes of the group's results. A
column copied to lane 3 (`cpCol`) is a linear block, checked (`cp_run0`, …).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384ChainLoop

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N VG.Proof.Fe48.X86_64.P384Chain
open VG.Impl.Fe48.X86_64.P384Chain
open VG.Impl.Fe48.X86_64.P384ChainLoop VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384N
open VG.Proof.Fe48.X86_64.P384Group (parG prodsG hdS_slot GV)
open VG.Proof.Weierstrass (Unch Unch.refl)

/-- What the chain holds between windows: a window's elements, then lanes 0–2 of the group's results. -/
def kR : List EntS := wK0 ++ [⟨68, 0, 3, 0⟩, ⟨68, 1, 3, 0⟩, ⟨68, 2, 3, 0⟩, ⟨84, 0, 2, 0⟩, ⟨84, 1, 2, 0⟩, ⟨84, 2, 2, 0⟩,
  ⟨92, 0, 1, 0⟩, ⟨92, 1, 1, 0⟩, ⟨92, 2, 1, 0⟩]

/-- The copy's outputs: each element of `kR` itself, but lane 3 of the group's results from lane `l`. -/
def cpO (l : Nat) : List Out :=
  (List.range 24).map fun i =>
    let e := kR.getD i .zero
    ⟨e.b, e.k, [⟨if i = 4 ∨ i = 5 ∨ i = 6 then 15 + 3 * (i - 4) + l else i, 1, false⟩]⟩

/-- The copy, as a block. -/
def cpL (l : Nat) : List BlkL := [.gen (cpO l) [68, 84, 92] (cpOut l)]

theorem cp_run0 : RunL parG 8 7 14 0 16 zN kR (cpL 0) kR := by decide +kernel
theorem cp_run1 : RunL parG 8 7 14 0 16 zN kR (cpL 1) kR := by decide +kernel
theorem cp_run2 : RunL parG 8 7 14 0 16 zN kR (cpL 2) kR := by decide +kernel

local notation "pp" => Spec.P384.p

/-- The values after column `l` is copied to lane 3. -/
def cpX {m : Nat} [NeZero m] (l : Nat) (x : Nat → Fin m) (i : Nat) : Fin m :=
  if i = 4 ∨ i = 5 ∨ i = 6 then x (15 + 3 * (i - 4) + l) else x i

theorem cpRun {l : Nat} (hl : l < 3) : RunL parG 8 7 14 0 16 zN kR (cpL l) kR := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  exacts [cp_run0, cp_run1, cp_run2]

/-- Column `l` copied to lane 3. -/
theorem cp_wp {l : Nat} (hl : l < 3) {s₀ : State} (hc : Ctx parG s₀) (hk : KOk kFix s₀) {x : Nat → Fin pp}
    (hH : HoldsS U 0 8 s₀ kR x) :
    WP isa (.block (cpCol l)) s₀ fun s => VsL parG s₀ s ∧ Ctx parG s ∧ KOk kFix s ∧ HoldsS U 0 8 s kR (cpX l x) := by
  rw [show (.block (cpCol l) : Prog isa) = seqCL sqrNI mulNI (cpL l) by rw [cpCol, genLinK_eq]; rfl]
  exact run_okL P384Group.parL_G (by decide) (by decide) prodsG (cpRun hl) hc hk hH fun i hi => by
    have hi' : i < 24 := hi
    simp only [cpL, List.map_cons, List.map_nil, BlkL.blk, BlkL.gen, seqX, Blk.val, outX, cpO, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
      Option.map_some, Option.getD_some, evF, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add, cpX]
    split <;> rfl

/-! ## What the chain keeps -/

/-- What the chain writes: the scale's slot and the group's `x`, from the group's `n` to the masks' copy, and the
chain's point. -/
def zA : List (Nat × Nat) := [(384, 256), (896, 512), (1664, 512), (2240, 1088), (3776, 256)]

def parA : Par := { parC with zs := zA }

/-- What the chain keeps: the general registers but `rax`, the regions, and memory outside `zA`. -/
structure CK0 (s₀ s : State) : Prop where
  gpr : ∀ r, scr r = false → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Unch (s₀.gpr .rdi) zA s₀.mem s.mem

theorem CK0.trans {s₀ s₁ s₂ : State} (h : CK0 s₀ s₁) (h' : CK0 s₁ s₂) : CK0 s₀ s₂ := by
  refine ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr, ?_⟩
  have m' := h'.mem
  rw [h.gpr _ (by decide)] at m'
  exact (h.mem.trans m').mono fun w hw => by
    rcases List.mem_append.1 hw with hw | hw <;> exact hw

theorem CK0.of_unch {s₀ s : State} {zs : List (Nat × Nat)} (hs : SubZ zA zs)
    (hg : ∀ r, scr r = false → s.gpr r = s₀.gpr r)
    (hd : s.rd = s₀.rd) (hw : s.wr = s₀.wr) (hm : Unch (s₀.gpr .rdi) zs s₀.mem s.mem) : CK0 s₀ s :=
  ⟨hg, hd, hw, fun x hx => hm x fun w hw => by
    obtain ⟨z, hz, h1⟩ := hs w hw
    have := hx z hz
    omega⟩

/-- What the chain keeps, and the fixed opmasks. -/
structure CK (s₀ s : State) : Prop extends CK0 s₀ s where
  kk : KOk kFix s

theorem CK.trans {s₀ s₁ s₂ : State} (h : CK s₀ s₁) (h' : CK s₁ s₂) : CK s₀ s₂ := ⟨h.toCK0.trans h'.toCK0, h'.kk⟩

theorem CK.of_unch {s₀ s : State} {zs : List (Nat × Nat)} (hs : SubZ zA zs)
    (hg : ∀ r, scr r = false → s.gpr r = s₀.gpr r)
    (hd : s.rd = s₀.rd) (hw : s.wr = s₀.wr) (hm : Unch (s₀.gpr .rdi) zs s₀.mem s.mem) (hk : KOk kFix s) : CK s₀ s :=
  ⟨CK0.of_unch hs hg hd hw hm, hk⟩

theorem CK.of_vs {s₀ s : State} {zs : List (Nat × Nat)} (hs : SubZ zA zs) (v : VsL { parC with zs } s₀ s)
    (hk : KOk kFix s) : CK s₀ s :=
  CK.of_unch hs v.gpr v.rd v.wr v.mem hk

/-- What the chain's steps start from: the context and the fixed opmasks. -/
structure CA (s : State) : Prop where
  c : Ctx parA s
  k : KOk kFix s

/-- The context, kept. -/
theorem ctxA0 {s₀ s : State} (hc : Ctx parA s₀) (h : CK0 s₀ s) : Ctx parA s := by
  have v : Vs parA s₀ (vm s₀ s) := ⟨rfl, h.mem⟩
  have c := hc.vs prodsG.cst v
  exact VG.Proof.Fe48.X86_64.ctx_of_cst (fun _ => rfl) c (by rw [h.gpr _ (by decide)]; rfl)
    (by rw [h.gpr _ (by decide)]; rfl) (by rw [h.rd]; rfl) (by rw [h.wr]; rfl) fun _ _ => rfl

theorem ctxA {s₀ s : State} (hc : CA s₀) (h : CK s₀ s) : CA s := ⟨ctxA0 hc.c h.toCK0, h.kk⟩

/-- An element in a slot outside the parts written. -/
theorem hdS_unch {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (hd : s.gpr .rdi = s₀.gpr .rdi) (hm : Unch (s₀.gpr .rdi) zs s₀.mem s.mem) (ha : Slot 0 8 zs a.ent)
    (H : HdS U 0 8 s₀ a x) : HdS U 0 8 s a x :=
  HdS.keep (P := parC) (zs := zs) (s₀ := s₀) (s := vm s₀ s) ⟨rfl, hm⟩ ha H |> fun h =>
    hdS_slot (s := vm s₀ s) (t := s) rfl (by rw [hd]; rfl) ha.1 h

/-! ## A window between windows -/

section
variable {m : Nat} [NeZero m]

/-- A window's elements' values, by index. -/
def wv (I : WinIn m) (i : Nat) : Fin m := [I.X, I.N, I.H, I.L, I.xc, I.nc, I.zc, I.U0, I.C, I.U2, I.U3].getD i 0

theorem wv_eq (I : WinIn m) : ∀ i < wK0.length, evF (wEnv I) (wS0.getD i []) = wv I i := by
  intro i hi
  rcases lt15W hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wS0, wv, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, evF, wEnv, wVal, Bool.cond_false,
      fin1, Fin.one_mul, Fin.zero_add] <;> rfl

/-- Between windows: a window's elements, then lanes 0–2 of the group's results (`G k l`: `x`, `n`, `z` of
column `l`). -/
def kRv (I : WinIn m) (G : Nat → Nat → Fin m) (i : Nat) : Fin m :=
  if i < 15 then wv I i else G ((i - 15) / 3) ((i - 15) % 3)

end

/-- The group's lanes 0–2, past a window's elements. -/
def kX : List EntS := [⟨68, 0, 3, 0⟩, ⟨68, 1, 3, 0⟩, ⟨68, 2, 3, 0⟩, ⟨84, 0, 2, 0⟩, ⟨84, 1, 2, 0⟩, ⟨84, 2, 2, 0⟩,
  ⟨92, 0, 1, 0⟩, ⟨92, 1, 1, 0⟩, ⟨92, 2, 1, 0⟩]

theorem kR_eq : kR = wK0 ++ kX := rfl

theorem kX_slotW : ∀ a ∈ kX, Slot 0 8 zW a.ent := by decide

theorem subAW : SubZ zA zW := by decide

theorem ctxW {s : State} (hc : CA s) : Ctx parW s := Ctx.zs (P := parA) (zs := zW) subAW (by decide) hc.c

theorem kRv_split {I : WinIn pp} {G : Nat → Nat → Fin pp} {s : State} (h : HoldsS U 0 8 s kR (kRv I G)) :
    HoldsS U 0 8 s wK0 (fun i => evF (wEnv I) (wS0.getD i [])) ∧ HoldsS U 0 8 s kX fun i => kRv I G (15 + i) := by
  rw [kR_eq] at h
  obtain ⟨h1, h2⟩ := h.app
  exact ⟨h1.congr fun i hi => by simp only [wv_eq I i hi, kRv, show i < 15 from hi, ↓reduceIte], h2⟩

theorem kRv_join {I : WinIn pp} {G : Nat → Nat → Fin pp} {s : State}
    (h1 : HoldsS U 0 8 s wK0 (fun i => evF (wEnv I) (wS0.getD i []))) (h2 : HoldsS U 0 8 s kX fun i => kRv I G (15 + i)) :
    HoldsS U 0 8 s kR (kRv I G) := by
  rw [kR_eq]
  refine (h1.mk h2).congr fun i hi => ?_
  by_cases e : i < 15
  · have e' : i < wK0.length := e
    simp only [e', ↓reduceIte, wv_eq I i e', kRv, e]
  · have e' : ¬ i < wK0.length := e
    simp only [e', ↓reduceIte, kRv, e, show 15 + (i - wK0.length) = i from by simp only [wK0, List.length_cons, List.length_nil]; omega]

theorem kRv_win (I : WinIn pp) (G : Nat → Nat → Fin pp) (i : Nat) (hi : 15 ≤ i) :
    kRv (winNext I) G i = kRv I G i := by
  simp only [kRv, show ¬ i < 15 by omega, ↓reduceIte]

/-- A window, between windows: the window's elements move on (`winNext`), the group's lanes stay. -/
theorem win_step (I : WinIn pp) (G : Nat → Nat → Fin pp) {s₀ : State} (hc : CA s₀)
    (hH : HoldsS U 0 8 s₀ kR (kRv I G)) :
    WP isa winP.inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (winNext I) G) := by
  obtain ⟨h1, h2⟩ := kRv_split hH
  refine WP.mono (win_wp I (ctxW hc) hc.k h1) fun s ⟨v, _, kk, H⟩ => ⟨CK.of_vs subAW v kk, kRv_join
    (H.congr fun i hi => win_next I i hi) fun i hi => ?_⟩
  dsimp only
  rw [kRv_win I G _ (by omega)]
  exact hdS_unch v.rdi v.mem (kX_slotW _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)) (h2 i hi)

/-- The window's column from lane `l` of the group. -/
def withCol {m : Nat} [NeZero m] (I : WinIn m) (G : Nat → Nat → Fin m) (l : Nat) : WinIn m :=
  { I with xc := G 0 l, nc := G 1 l, zc := G 2 l }

theorem cpX_kRv (I : WinIn pp) (G : Nat → Nat → Fin pp) {l : Nat} (hl : l < 3) :
    ∀ i < kR.length, cpX l (kRv I G) i = kRv (withCol I G l) G i := by
  intro i hi
  have hi' : i < 24 := hi
  unfold cpX kRv
  by_cases e : i = 4 ∨ i = 5 ∨ i = 6
  · simp only [e, ↓reduceIte, show ¬ 15 + 3 * (i - 4) + l < 15 by omega,
      show (15 + 3 * (i - 4) + l - 15) / 3 = i - 4 by omega, show (15 + 3 * (i - 4) + l - 15) % 3 = l by omega]
    rcases e with rfl | rfl | rfl <;> rfl
  · simp only [e, ↓reduceIte]
    by_cases f : i < 15
    · simp only [f, ↓reduceIte]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [f, ↓reduceIte]

theorem subAG : SubZ zA P384Group.zG := by decide

theorem ctxG {s : State} (hc : CA s) : Ctx parG s := Ctx.zs (P := parA) (zs := P384Group.zG) subAG (by decide) hc.c

/-- Column `l < 3` to lane 3, and its window. -/
theorem winL_step {l : Nat} (hl : l < 3) (I : WinIn pp) (G : Nat → Nat → Fin pp) {s₀ : State} (hc : CA s₀)
    (hH : HoldsS U 0 8 s₀ kR (kRv I G)) :
    WP isa (winL l).inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (winNext (withCol I G l)) G) := by
  show WP isa (.seq (.block (cpCol l)) winP.inlineAll) s₀ _
  refine WP.seq (WP.mono (cp_wp hl (ctxG hc) hc.k hH) fun s ⟨v, _, kk, H⟩ => ?_)
  have k := CK.of_vs subAG v kk
  exact WP.mono (win_step _ G (ctxA hc k) (H.congr (cpX_kRv I G hl))) fun t ⟨k', H'⟩ => ⟨k.trans k', H'⟩

/-! ## A group's masks, copied -/

open VG.Impl.Rsa.X86_64.CrtIfma (at_) in
theorem ea_at (s : State) (d : Nat) : s.ea (at_ .rdi d) = s.gpr .rdi + BitVec.ofNat 64 d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

/-- A word of the working space, writable. -/
theorem winRW {s : State} (hc : Ctx parA s) {d : Nat} (hd : d + 8 ≤ 8192) :
    InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 8 := by
  obtain ⟨r, hr, hcn⟩ := VG.CallLay.inRegions_sub (off := d - min d 8160) (l := 8)
    (hc.win (min d 8160) (show min d 8160 + 32 ≤ 8192 by omega)) (by omega) (by decide)
  refine ⟨r, hr, ?_⟩
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show min d 8160 + (d - min d 8160) = d by omega] at hcn

theorem sub_offA (x B : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (x - (B + BitVec.ofNat 64 c)).toNat = ((x - B).toNat + (2 ^ 64 - c)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have := x.isLt; have := B.isLt
  omega

open VG.Impl.Rsa.X86_64.CrtIfma (at_) in
/-- A word moved. -/
theorem mv_ok {s : State} (hc : Ctx parA s) {a d : Nat} (ha : a + 8 ≤ 8192) (hd : d + 8 ≤ 8192) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi a)), .store (at_ .rdi d) .rax]) s fun t =>
      t.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d) (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 a) 64) ∧
        VG.Proof.MlKem.X86_64.Keep [.rax] s t := by
  have hR : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 a) 8 := by
    obtain ⟨r, hr, h⟩ := winRW hc ha; exact ⟨r, List.mem_append_right _ hr, h⟩
  have hW := winRW hc hd
  exact VG.Proof.MlKem.X86_64.WP.keep [.rax] (show WP isa _ s (fun t => t.mem = _) by xrun [ea_at, hR, hW]) rfl

/-- The first `n` parts' masks. -/
def masksN (v n : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    [.mov .rax (.mem (Impl.Rsa.X86_64.CrtIfma.at_ .rdi (DM + 32 * v + 8 * j))),
     .store (Impl.Rsa.X86_64.CrtIfma.at_ .rdi (P384Group.MKF + 8 * j)) .rax]

/-- What the copy of the first `n` parts' masks leaves. -/
def MInv (v n : Nat) (s t : State) : Prop :=
  VG.Proof.MlKem.X86_64.Keep [.rax] s t ∧ Unch (s.gpr .rdi) [(3296, 8 * n)] s.mem t.mem ∧
    ∀ j < n, ∀ k < 8, t.mem (s.gpr .rdi + BitVec.ofNat 64 (3296 + 8 * j + k)) =
      s.mem (s.gpr .rdi + BitVec.ofNat 64 (DM + 32 * v + 8 * j + k))

theorem masksN_ok {v : Nat} (hv : v < 6) {s : State} (hc : CA s) :
    ∀ n ≤ 4, WP isa (.block (masksN v n)) s (MInv v n s)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    have ih := masksN_ok hv hc n (by omega)
    simp only [masksN] at ih ⊢
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono ih fun t ⟨tk, tu, tb⟩ => ?_
    have hct : Ctx parA t := ctxA0 hc.c (CK0.of_unch (zs := [(3296, 8 * n)]) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      exact ⟨(2240, 1088), by decide, by simp only; omega⟩) (fun r hr => tk.1 r (by simpa using P384Group.ne_rax hr)) tk.2.1 tk.2.2 tu)
    have hd : t.gpr .rdi = s.gpr .rdi := tk.1 _ (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (mv_ok hct (by simp only [DM]; omega) (by simp only [P384Group.MKF]; omega)) fun u ⟨um, uk⟩ => ?_
    rw [hd] at um
    simp only [P384Group.MKF, DM] at um
    refine ⟨tk.trans uk |>.mono (by decide), fun x hx => ?_, fun j hj k hk => ?_⟩
    · have hx := hx _ (List.mem_singleton_self _)
      simp only [VG.Proof.Mont.ofs] at hx
      rw [um, Mem.writeW, Mem.write_apply (by
        rw [sub_offA _ _ (by omega)]; have := (x - s.gpr .rdi).isLt; omega)]
      exact tu x fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp only [VG.Proof.Mont.ofs]; omega
    · rw [um, VG.Proof.Fe48.X86_64.P384Sel.wbyte _ _ _ (by omega) (by omega)]
      by_cases e : j < n
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact tb j e k hk
      · obtain rfl : j = n := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 3296 + 8 * j + k - (3296 + 8 * j) = k by omega]
        have e : (t.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (1408 + 32 * v + 8 * j)) 64).extractLsb' (8 * k) 8 =
            t.mem (s.gpr .rdi + BitVec.ofNat 64 (1408 + 32 * v + 8 * j) + BitVec.ofNat 64 k) :=
          Mem.extractLsb'_read (n := 8) _ _ hk
        rw [e, VG.Proof.Fe48.X86_64.P384Sel.adr1]
        exact tu _ fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw
          simp only [VG.Proof.Mont.ofs, Mem.sub_ofNat_toNat _ (show 1408 + 32 * v + 8 * j + k < 2 ^ 64 by omega)]
          omega

/-! ## A group, between windows -/

open VG.Proof.Fe48.X86_64.P384Group (GrpIn GSel gK0 gS0 gKe8 gSe8 gEnv gVal grp_ok)
open VG.Proof.Fe48.X86_64.P384Sel (MaskOk)

/-- What the choices of group `v` take, from the digits' masks at `DM`. -/
structure GSel0 (I : GrpIn pp) (s₀ : State) (v : Nat) (F : Nat → Nat → Nat) : Prop where
  mask : ∀ j < 4, MaskOk s₀ (DM + 32 * v + 8 * j) (F j)
  lt : ∀ j < 4, ∀ l < 4, F j l < 8
  sx : ∀ j < 4, ∀ l < 4, I.sx j l = I.tx (F j l) j
  sy : ∀ j < 4, ∀ l < 4, I.sy j l = if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (DM + 32 * v + 8 * j + 7))).getLsbD l then
    I.ty (F j l) j else -I.ty (F j l) j

theorem GSel0.gsel {I : GrpIn pp} {s₀ s : State} {v : Nat} {F : Nat → Nat → Nat} (G : GSel0 I s₀ v F)
    (h : MInv v 4 s₀ s) : GSel I s F := by
  have hd : s.gpr .rdi = s₀.gpr .rdi := h.1.1 _ (by decide)
  refine ⟨fun j hj i hi hi' l hl => ?_, G.lt, G.sx, fun j hj l hl => ?_⟩
  · rw [hd, show P384Group.MKF + 8 * j + i - 1 = 3296 + 8 * j + (i - 1) by simp only [P384Group.MKF]; omega,
      h.2.2 j hj _ (by omega), show DM + 32 * v + 8 * j + (i - 1) = DM + 32 * v + 8 * j + i - 1 by omega]
    exact G.mask j hj i hi hi' l hl
  · rw [G.sy j hj l hl, hd, show P384Group.MKF + 8 * j + 7 = 3296 + 8 * j + 7 by rfl, h.2.2 j hj 7 (by decide)]

/-- The group's inputs past the bias and the scale: the bias `B1`, then the tables. -/
def kSt : List EntS := (gK0.drop 4).take 4 ++ gK0.drop 9

def stV {m : Nat} [NeZero m] (I : GrpIn m) (i : Nat) : Fin m := if i < 4 then 0 else gVal I ((i + 8) / 4) (i % 4)

theorem gS0_eq : ∀ i < 73, gS0.getD i [] = [⟨if i ≤ 8 then i else i + 3, 1, false⟩] := by decide +kernel

theorem gK0_b : ∀ i < 4, gK0.getD i .zero = kR.getD (11 + i) .zero := by decide +kernel
theorem gK0_u : gK0.getD 8 .zero = kR.getD 7 .zero := by decide +kernel
theorem gK0_s1 : ∀ i < 4, gK0.getD (4 + i) .zero = kSt.getD i .zero := by decide +kernel
theorem gK0_s2 : ∀ i < 64, gK0.getD (9 + i) .zero = kSt.getD (4 + i) .zero := by decide +kernel
theorem gK0_len : gK0.length = 73 := by decide +kernel
theorem kSt_len : kSt.length = 68 := by decide +kernel
theorem kSt_slot : ∀ a ∈ kSt, Slot 0 8 zA a.ent := by decide +kernel

theorem getD_mem' {K : List EntS} {i : Nat} (hi : i < K.length) : K.getD i .zero ∈ K := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi

/-- The group's inputs, from the chain's elements and the tables. -/
theorem gIn_holds {I : WinIn pp} {G : Nat → Nat → Fin pp} {IG : GrpIn pp} {s : State} (hu : I.U0 = IG.u 0)
    (hH : HoldsS U 0 8 s kR (kRv I G)) (hS : HoldsS U 0 8 s kSt (stV IG)) :
    HoldsS U 0 8 s gK0 fun i => evF (gEnv IG) (gS0.getD i []) := by
  intro i hi
  rw [gK0_len] at hi
  dsimp only
  rw [gS0_eq i hi]
  simp only [evF, Bool.cond_false, VG.Proof.Fe48.X86_64.fin1, Fin.one_mul, Fin.zero_add, gEnv]
  rcases (by omega : i < 4 ∨ (4 ≤ i ∧ i < 8) ∨ i = 8 ∨ 9 ≤ i) with h | h | rfl | h
  · rw [gK0_b i h]
    have := hH (11 + i) (show 11 + i < 24 by omega)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact this
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [gK0_s1 j (by omega)]
    have := hS j (by rw [kSt_len]; omega)
    simp only [stV, show j < 4 by omega, ↓reduceIte] at this
    rw [show (if 4 + j ≤ 8 then 4 + j else 4 + j + 3) / 4 = 1 by split <;> omega]
    exact this
  · rw [gK0_u]
    have := hH 7 (by decide)
    simp only [kRv, show (7 : Nat) < 15 by decide, ↓reduceIte, wv, hu] at this
    exact this
  · obtain ⟨j, rfl⟩ : ∃ j, i = 9 + j := ⟨i - 9, by omega⟩
    rw [gK0_s2 j (by omega)]
    have := hS (4 + j) (by rw [kSt_len]; omega)
    simp only [stV, show ¬ 4 + j < 4 by omega, ↓reduceIte] at this
    rw [show (if 9 + j ≤ 8 then 9 + j else 9 + j + 3) = 4 + j + 8 by split <;> omega,
      show (4 + j + 8) % 4 = (4 + j) % 4 by omega]
    exact this

/-- The group's results, `x`, `n`, `z` of column `l`. -/
def grpG {m : Nat} [NeZero m] (I : GrpIn m) (k l : Nat) : Fin m := evF (gEnv I) (gSe8.getD (73 + 4 * k + l) [])

/-- Where an element between windows is among the group's results. -/
def gIx (i : Nat) : Nat := if i < 15 then 73 + 4 * (i - 4) + 3 else 73 + 4 * ((i - 15) / 3) + (i - 15) % 3

theorem kR_grp : ∀ i < 24, (i = 4 ∨ i = 5 ∨ i = 6 ∨ 15 ≤ i) → kR.getD i .zero = gKe8.getD (gIx i) .zero ∧
    gIx i < gKe8.length := by decide +kernel

theorem kR_keepG : ∀ i < 24, ¬ (i = 4 ∨ i = 5 ∨ i = 6 ∨ 15 ≤ i) →
    Slot 0 8 P384Group.zG (kR.getD i .zero).ent := by decide +kernel

theorem kR_slotM : ∀ a ∈ kR, Slot 0 8 [(3296, 32)] a.ent := by decide +kernel
theorem kSt_slotM : ∀ a ∈ kSt, Slot 0 8 [(3296, 32)] a.ent := by decide +kernel

theorem subAM : SubZ zA [(3296, 32)] := by decide

theorem masks_eq (v : Nat) : masks v = masksN v 4 := rfl

theorem ck_minv {v : Nat} {s t : State} (h : MInv v 4 s t) (hk : KOk kFix t) : CK s t :=
  CK.of_unch subAM (fun r hr => h.1.1 r (by simpa using P384Group.ne_rax hr)) h.1.2.1 h.1.2.2 h.2.1 hk

theorem masks_alu (v : Nat) : (masksN v 4).all aluI = true := by
  simp [masksN, aluI]

/-- A group, between windows: its masks, its sums; the column in lane 3 is the window's next. -/
theorem grp_step {v : Nat} (hv : v < 6) (I : WinIn pp) (G : Nat → Nat → Fin pp) (IG : GrpIn pp) {F : Nat → Nat → Nat}
    {s₀ : State} (hc : CA s₀) (hH : HoldsS U 0 8 s₀ kR (kRv I G)) (hS : HoldsS U 0 8 s₀ kSt (stV IG))
    (hu : I.U0 = IG.u 0) (hG : GSel0 IG s₀ v F) :
    WP isa (grpRun v).inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (withCol I (grpG IG) 3) (grpG IG)) := by
  show WP isa (.seq (.block (masks v)) P384Group.grpCode.inlineAll) s₀ _
  rw [masks_eq]
  refine WP.seq (WP.mono (WP.kregAlu (masks_alu v) (masksN_ok hv hc 4 (Nat.le_refl _))) fun s₁ ⟨h₁, e₁⟩ => ?_)
  have k₁ := ck_minv h₁ (KOk.kreg hc.k e₁)
  have hd₁ : s₁.gpr .rdi = s₀.gpr .rdi := k₁.gpr _ (by decide)
  have hH₁ : HoldsS U 0 8 s₁ kR (kRv I G) := fun i hi => hdS_unch hd₁ h₁.2.1 (kR_slotM _ (getD_mem' hi)) (hH i hi)
  have hS₁ : HoldsS U 0 8 s₁ kSt (stV IG) := fun i hi => hdS_unch hd₁ h₁.2.1 (kSt_slotM _ (getD_mem' hi)) (hS i hi)
  refine WP.mono (grp_ok IG (hG.gsel h₁) (ctxG (ctxA hc k₁)) k₁.kk (gIn_holds hu hH₁ hS₁)) fun s₂ ⟨g, _, kk, H⟩ => ?_
  have k₂ : CK s₁ s₂ := CK.of_unch subAG g.gpr g.rd g.wr g.mem kk
  refine ⟨k₁.trans k₂, fun i hi => ?_⟩
  have hi' : i < 24 := hi
  by_cases e : i = 4 ∨ i = 5 ∨ i = 6 ∨ 15 ≤ i
  · obtain ⟨he, hl⟩ := kR_grp i hi' e
    rw [he]
    have := H (gIx i) hl
    rcases e with rfl | rfl | rfl | e
    · exact this
    · exact this
    · exact this
    · have e' : ¬ i < 15 := by omega
      simp only [gIx, e', ↓reduceIte] at this
      simp only [kRv, gIx, e', ↓reduceIte, grpG]
      exact this
  · have := hdS_unch (g.gpr _ (by decide)) g.mem (kR_keepG i hi' e) (hH₁ i hi)
    have ev : kRv (withCol I (grpG IG) 3) (grpG IG) i = kRv I G i := by
      have h15 : i < 15 := by omega
      simp only [kRv, h15, ↓reduceIte]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
        i = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [ev]; exact this

/-! ## Facts kept by the chain -/

/-- A byte between the parts written: the digits' masks. -/
theorem CK.byte {s₀ s : State} (h : CK s₀ s) {d : Nat} (hd : 1408 ≤ d) (hd' : d < 1664) :
    s.mem (s.gpr .rdi + BitVec.ofNat 64 d) = s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 d) := by
  rw [h.gpr _ (by decide)]
  refine h.mem _ fun w hw => ?_
  show (s₀.gpr .rdi + BitVec.ofNat 64 d - s₀.gpr .rdi).toNat < w.1 ∨
    w.1 + w.2 ≤ (s₀.gpr .rdi + BitVec.ofNat 64 d - s₀.gpr .rdi).toNat
  rw [Mem.sub_ofNat_toNat _ (by omega)]
  simp only [zA, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem GSel0.ck {I : GrpIn pp} {s₀ s : State} {v : Nat} {F : Nat → Nat → Nat} (hv : v < 6) (G : GSel0 I s₀ v F)
    (h : CK s₀ s) : GSel0 I s v F := by
  refine ⟨fun j hj i hi hi' l hl => ?_, G.lt, G.sx, fun j hj l hl => ?_⟩
  · rw [h.byte (by simp only [DM]; omega) (by simp only [DM]; omega)]; exact G.mask j hj i hi hi' l hl
  · rw [G.sy j hj l hl, h.byte (by simp only [DM]; omega) (by simp only [DM]; omega)]

theorem kSt_ck {IG : GrpIn pp} {s₀ s : State} (h : CK s₀ s) (hS : HoldsS U 0 8 s₀ kSt (stV IG)) :
    HoldsS U 0 8 s kSt (stV IG) :=
  fun i hi => hdS_unch (h.gpr _ (by decide)) h.mem (kSt_slot _ (getD_mem' hi)) (hS i hi)

/-! ## A group and its four windows -/

section
variable {m : Nat} [NeZero m]

/-- Three windows, on the group's lanes 2, 1 and 0. -/
def run3 (I : WinIn m) (G : Nat → Nat → Fin m) : WinIn m :=
  winNext (withCol (winNext (withCol (winNext (withCol I G 2)) G 1)) G 0)

/-- A group's four windows, from lane 3. -/
def run4 (I : WinIn m) (G : Nat → Nat → Fin m) : WinIn m := run3 (winNext (withCol I G 3)) G

theorem run3_u (I : WinIn m) (G : Nat → Nat → Fin m) : (run3 I G).U0 = I.U0 := by
  simp only [run3, winNext, withCol]
theorem run4_u (I : WinIn m) (G : Nat → Nat → Fin m) : (run4 I G).U0 = I.U0 := by
  simp only [run4, run3, winNext, withCol]

end

/-- The windows on lanes 2, 1 and 0. -/
theorem run3_step (I : WinIn pp) (G : Nat → Nat → Fin pp) {s₀ : State} (hc : CA s₀)
    (hH : HoldsS U 0 8 s₀ kR (kRv I G)) :
    WP isa (.seq (winL 2).inlineAll (.seq (winL 1).inlineAll (winL 0).inlineAll)) s₀ fun s =>
      CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (run3 I G) G) := by
  refine WP.seq (WP.mono (winL_step (by decide) I G hc hH) fun s₁ ⟨k₁, H₁⟩ => ?_)
  refine WP.seq (WP.mono (winL_step (by decide) _ G (ctxA hc k₁) H₁) fun s₂ ⟨k₂, H₂⟩ => ?_)
  have k₁₂ := k₁.trans k₂
  exact WP.mono (winL_step (by decide) _ G (ctxA hc k₁₂) H₂) fun s ⟨k, H⟩ => ⟨k₁₂.trans k, H⟩

/-- A group between groups, and its four windows. -/
theorem mid_step {v : Nat} (hv : v < 6) (I : WinIn pp) (G : Nat → Nat → Fin pp) (IG : GrpIn pp) {F : Nat → Nat → Nat}
    {s₀ : State} (hc : CA s₀) (hH : HoldsS U 0 8 s₀ kR (kRv I G)) (hS : HoldsS U 0 8 s₀ kSt (stV IG))
    (hu : I.U0 = IG.u 0) (hG : GSel0 IG s₀ v F) :
    WP isa (chainMid v).inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (run4 I (grpG IG)) (grpG IG)) := by
  show WP isa (.seq (grpRun v).inlineAll (.seq winP.inlineAll (.seq (winL 2).inlineAll
    (.seq (winL 1).inlineAll (winL 0).inlineAll)))) s₀ _
  refine WP.seq (WP.mono (grp_step hv I G IG hc hH hS hu hG) fun s₁ ⟨k₁, H₁⟩ => ?_)
  refine WP.seq (WP.mono (win_step _ _ (ctxA hc k₁) H₁) fun s₂ ⟨k₂, H₂⟩ => ?_)
  have k₁₂ := k₁.trans k₂
  exact WP.mono (run3_step _ _ (ctxA hc k₁₂) H₂) fun s ⟨k, H⟩ => ⟨k₁₂.trans k, H⟩

section
variable {m : Nat} [NeZero m]

/-- The last group's windows, and its lane 0 in lane 3. -/
def runL (I : WinIn m) (G : Nat → Nat → Fin m) : WinIn m :=
  withCol (winNext (withCol (winNext (withCol (winNext (withCol I G 3)) G 2)) G 1)) G 0

end

/-- The last group: three windows, then its lane 0 copied to lane 3. -/
theorem last_step (I : WinIn pp) (G : Nat → Nat → Fin pp) (IG : GrpIn pp) {F : Nat → Nat → Nat}
    {s₀ : State} (hc : CA s₀) (hH : HoldsS U 0 8 s₀ kR (kRv I G)) (hS : HoldsS U 0 8 s₀ kSt (stV IG))
    (hu : I.U0 = IG.u 0) (hG : GSel0 IG s₀ 0 F) :
    WP isa chainLast.inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (runL I (grpG IG)) (grpG IG)) := by
  show WP isa (.seq (grpRun 0).inlineAll (.seq winP.inlineAll (.seq (winL 2).inlineAll
    (.seq (winL 1).inlineAll (.block (cpCol 0)))))) s₀ _
  refine WP.seq (WP.mono (grp_step (by decide) I G IG hc hH hS hu hG) fun s₁ ⟨k₁, H₁⟩ => ?_)
  refine WP.seq (WP.mono (win_step _ _ (ctxA hc k₁) H₁) fun s₂ ⟨k₂, H₂⟩ => ?_)
  have k₁₂ := k₁.trans k₂
  refine WP.seq (WP.mono (winL_step (by decide) _ _ (ctxA hc k₁₂) H₂) fun s₃ ⟨k₃, H₃⟩ => ?_)
  have k₁₃ := k₁₂.trans k₃
  refine WP.seq (WP.mono (winL_step (by decide) _ _ (ctxA hc k₁₃) H₃) fun s₄ ⟨k₄, H₄⟩ => ?_)
  have k₁₄ := k₁₃.trans k₄
  exact WP.mono (cp_wp (by decide) (ctxG (ctxA hc k₁₄)) (ctxA hc k₁₄).k H₄) fun s ⟨v, _, kk, H⟩ =>
    ⟨k₁₄.trans (CK.of_vs subAG v kk), H.congr (cpX_kRv _ _ (by decide))⟩

/-! ## The top group and the chain's start -/

open VG.Proof.Fe48.X86_64.P384ChainInit (IniIn iK0 iS0 iEnv iVal)

/-- What the top group keeps for the chain's start: lanes 0, 2 and 3 of the scale's slot, and the bias. -/
def kT : List EntS := iK0.drop 3

section
variable {m : Nat} [NeZero m]

def tV (u0 u2 u3 : Fin m) (i : Nat) : Fin m := [u0, u2, u3].getD i 0

/-- The chain's start, from the top group's lane 3. -/
def iniOf (IG : GrpIn m) (u2 u3 : Fin m) : IniIn m := ⟨grpG IG 0 3, grpG IG 1 3, grpG IG 2 3, IG.u 0, u2, u3⟩

end

theorem kT_slotM : ∀ a ∈ kT, Slot 0 8 [(3296, 32)] a.ent := by decide +kernel
theorem kT_slotG : ∀ a ∈ kT, Slot 0 8 P384Group.zG a.ent := by decide +kernel
theorem kT_len : kT.length = 7 := by decide +kernel
theorem gK0_bT : ∀ i < 4, gK0.getD i .zero = kT.getD (3 + i) .zero := by decide +kernel
theorem gK0_uT : gK0.getD 8 .zero = kT.getD 0 .zero := by decide +kernel
theorem iK0_g : ∀ k < 3, iK0.getD k .zero = gKe8.getD (73 + 4 * k + 3) .zero := by decide +kernel
theorem iK0_t : ∀ i < 7, iK0.getD (3 + i) .zero = kT.getD i .zero := by decide +kernel
theorem kX_g : ∀ i < 9, kX.getD i .zero = gKe8.getD (73 + 4 * (i / 3) + i % 3) .zero := by decide +kernel
theorem gKe8_len : 84 < gKe8.length := by decide +kernel

/-- The top group's inputs, from the scale, the bias and the tables. -/
theorem gIn_holdsT {IG : GrpIn pp} {s : State} {u2 u3 : Fin pp}
    (hT : HoldsS U 0 8 s kT (tV (IG.u 0) u2 u3)) (hS : HoldsS U 0 8 s kSt (stV IG)) :
    HoldsS U 0 8 s gK0 fun i => evF (gEnv IG) (gS0.getD i []) := by
  intro i hi
  rw [gK0_len] at hi
  dsimp only
  rw [gS0_eq i hi]
  simp only [evF, Bool.cond_false, VG.Proof.Fe48.X86_64.fin1, Fin.one_mul, Fin.zero_add, gEnv]
  rcases (by omega : i < 4 ∨ (4 ≤ i ∧ i < 8) ∨ i = 8 ∨ 9 ≤ i) with h | h | rfl | h
  · rw [gK0_bT i h]
    have := hT (3 + i) (by rw [kT_len]; omega)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact this
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [gK0_s1 j (by omega)]
    have := hS j (by rw [kSt_len]; omega)
    simp only [stV, show j < 4 by omega, ↓reduceIte] at this
    rw [show (if 4 + j ≤ 8 then 4 + j else 4 + j + 3) / 4 = 1 by split <;> omega]
    exact this
  · rw [gK0_uT]
    exact hT 0 (by rw [kT_len]; decide)
  · obtain ⟨j, rfl⟩ : ∃ j, i = 9 + j := ⟨i - 9, by omega⟩
    rw [gK0_s2 j (by omega)]
    have := hS (4 + j) (by rw [kSt_len]; omega)
    simp only [stV, show ¬ 4 + j < 4 by omega, ↓reduceIte] at this
    rw [show (if 9 + j ≤ 8 then 9 + j else 9 + j + 3) = 4 + j + 8 by split <;> omega,
      show (4 + j + 8) % 4 = (4 + j) % 4 by omega]
    exact this

/-- The top group: its masks and its sums, the start's elements kept. -/
theorem grp_top (IG : GrpIn pp) {F : Nat → Nat → Nat} {s₀ : State} (hc : CA s₀) {u2 u3 : Fin pp}
    (hT : HoldsS U 0 8 s₀ kT (tV (IG.u 0) u2 u3)) (hS : HoldsS U 0 8 s₀ kSt (stV IG)) (hG : GSel0 IG s₀ 5 F) :
    WP isa (grpRun 5).inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kT (tV (IG.u 0) u2 u3) ∧
      HoldsS U 0 8 s gKe8 fun i => evF (gEnv IG) (gSe8.getD i []) := by
  show WP isa (.seq (.block (masks 5)) P384Group.grpCode.inlineAll) s₀ _
  rw [masks_eq]
  refine WP.seq (WP.mono (WP.kregAlu (masks_alu 5) (masksN_ok (by decide) hc 4 (Nat.le_refl _))) fun s₁ ⟨h₁, e₁⟩ => ?_)
  have k₁ := ck_minv h₁ (KOk.kreg hc.k e₁)
  have hd₁ : s₁.gpr .rdi = s₀.gpr .rdi := k₁.gpr _ (by decide)
  have hT₁ : HoldsS U 0 8 s₁ kT (tV (IG.u 0) u2 u3) :=
    fun i hi => hdS_unch hd₁ h₁.2.1 (kT_slotM _ (getD_mem' hi)) (hT i hi)
  have hS₁ : HoldsS U 0 8 s₁ kSt (stV IG) := fun i hi => hdS_unch hd₁ h₁.2.1 (kSt_slotM _ (getD_mem' hi)) (hS i hi)
  refine WP.mono (grp_ok IG (hG.gsel h₁) (ctxG (ctxA hc k₁)) k₁.kk (gIn_holdsT hT₁ hS₁)) fun s₂ ⟨g, _, kk, H⟩ => ?_
  exact ⟨k₁.trans (CK.of_unch subAG g.gpr g.rd g.wr g.mem kk),
    fun i hi => hdS_unch (g.gpr _ (by decide)) g.mem (kT_slotG _ (getD_mem' hi)) (hT₁ i hi), H⟩

theorem iniV_g (IG : GrpIn pp) (u2 u3 : Fin pp) :
    ∀ k < 3, evF (iEnv (iniOf IG u2 u3)) (iS0.getD k []) = grpG IG k 3 := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [iS0, List.getD_cons_succ, List.getD_cons_zero, evF, iEnv, iVal, iniOf, Bool.cond_false,
      VG.Proof.Fe48.X86_64.fin1, Fin.one_mul, Fin.zero_add]

theorem iniV_t (IG : GrpIn pp) (u2 u3 : Fin pp) :
    ∀ i < 7, evF (iEnv (iniOf IG u2 u3)) (iS0.getD (3 + i) []) = tV (IG.u 0) u2 u3 i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [iS0, List.getD_cons_succ, List.getD_cons_zero, evF, iEnv, iVal, iniOf, tV, Bool.cond_false,
      VG.Proof.Fe48.X86_64.fin1, Fin.one_mul, Fin.zero_add, List.getD_nil] <;> rfl

/-- The chain's start, on the top group's lane 3, with the group's other lanes kept. -/
theorem ini_top (IG : GrpIn pp) {s₀ : State} (hc : CA s₀) {u2 u3 : Fin pp}
    (hT : HoldsS U 0 8 s₀ kT (tV (IG.u 0) u2 u3)) (H : HoldsS U 0 8 s₀ gKe8 fun i => evF (gEnv IG) (gSe8.getD i [])) :
    WP isa P384ChainInit.iniCode.inlineAll s₀ fun s => CK s₀ s ∧
      HoldsS U 0 8 s kR (kRv (iniWin (iniOf IG u2 u3)) (grpG IG)) := by
  have hI : HoldsS U 0 8 s₀ iK0 fun i => evF (iEnv (iniOf IG u2 u3)) (iS0.getD i []) := by
    intro i hi
    have hi' : i < 10 := hi
    by_cases e : i < 3
    · dsimp only
      rw [iK0_g i e, iniV_g IG u2 u3 i e]
      exact H _ (by have := gKe8_len; omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
      dsimp only
      rw [iK0_t j (by omega), iniV_t IG u2 u3 j (by omega)]
      exact hT j (by rw [kT_len]; omega)
  have hX : HoldsS U 0 8 s₀ kX fun i => kRv (iniWin (iniOf IG u2 u3)) (grpG IG) (15 + i) := by
    intro i hi
    have hi' : i < 9 := hi
    rw [kX_g i hi']
    simp only [kRv, show ¬ 15 + i < 15 by omega, ↓reduceIte, show 15 + i - 15 = i by omega, grpG]
    exact H _ (by have := gKe8_len; omega)
  refine WP.mono (ini_wp _ (ctxW hc) hc.k hI) fun s ⟨v, _, kk, H'⟩ => ⟨CK.of_vs subAW v kk, kRv_join
    (H'.congr fun i hi => ini_next _ i hi) fun i hi => ?_⟩
  exact hdS_unch v.rdi v.mem (kX_slotW _ (getD_mem' hi)) (hX i hi)

/-- The top group: its sums, the chain's start on its lane 3, and windows on its other lanes. -/
theorem top_step (IG : GrpIn pp) {F : Nat → Nat → Nat} {s₀ : State} (hc : CA s₀) {u2 u3 : Fin pp}
    (hT : HoldsS U 0 8 s₀ kT (tV (IG.u 0) u2 u3)) (hS : HoldsS U 0 8 s₀ kSt (stV IG)) (hG : GSel0 IG s₀ 5 F) :
    WP isa chainTop.inlineAll s₀ fun s => CK s₀ s ∧
      HoldsS U 0 8 s kR (kRv (run3 (iniWin (iniOf IG u2 u3)) (grpG IG)) (grpG IG)) := by
  show WP isa (.seq (grpRun 5).inlineAll (.seq P384ChainInit.iniCode.inlineAll (.seq (winL 2).inlineAll
    (.seq (winL 1).inlineAll (winL 0).inlineAll)))) s₀ _
  refine WP.seq (WP.mono (grp_top IG hc hT hS hG) fun s₁ ⟨k₁, T₁, H₁⟩ => ?_)
  refine WP.seq (WP.mono (ini_top IG (ctxA hc k₁) T₁ H₁) fun s₂ ⟨k₂, H₂⟩ => ?_)
  have k₁₂ := k₁.trans k₂
  exact WP.mono (run3_step _ _ (ctxA hc k₁₂) H₂) fun s ⟨k, H⟩ => ⟨k₁₂.trans k, H⟩

/-! ## The chain -/

section
variable {m : Nat} [NeZero m]

/-- What the chain leaves from the six groups' inputs: every column but the last added, the last in lane 3. -/
def chainW (IG : Nat → GrpIn m) (u2 u3 : Fin m) : WinIn m :=
  runL (run4 (run4 (run4 (run4 (run3 (iniWin (iniOf (IG 5) u2 u3)) (grpG (IG 5))) (grpG (IG 4))) (grpG (IG 3)))
    (grpG (IG 2))) (grpG (IG 1))) (grpG (IG 0))

end

/-- The chain, run: from the tables, the scale, the bias and the digits' masks. -/
theorem chain_run (IG : Nat → GrpIn pp) {F : Nat → Nat → Nat → Nat} {s₀ : State} (hc : CA s₀) {u2 u3 : Fin pp}
    (hT : HoldsS U 0 8 s₀ kT (tV ((IG 5).u 0) u2 u3)) (hS : ∀ v < 6, HoldsS U 0 8 s₀ kSt (stV (IG v)))
    (hu : ∀ v < 6, (IG v).u 0 = (IG 5).u 0) (hG : ∀ v < 6, GSel0 (IG v) s₀ v (F v)) :
    WP isa chain.inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (chainW IG u2 u3) (grpG (IG 0))) := by
  show WP isa (.seq chainTop.inlineAll (.seq (chainMid 4).inlineAll (.seq (chainMid 3).inlineAll
    (.seq (chainMid 2).inlineAll (.seq (chainMid 1).inlineAll chainLast.inlineAll))))) s₀ _
  refine WP.seq (WP.mono (top_step (IG 5) hc hT (hS 5 (by decide)) (hG 5 (by decide))) fun s₁ ⟨k₁, H₁⟩ => ?_)
  refine WP.seq (WP.mono (mid_step (by decide) _ _ (IG 4) (ctxA hc k₁) H₁ (kSt_ck k₁ (hS 4 (by decide)))
    (by rw [run3_u, hu 4 (by decide)]; rfl) ((hG 4 (by decide)).ck (by decide) k₁)) fun s₂ ⟨k₂, H₂⟩ => ?_)
  have k₂' := k₁.trans k₂
  refine WP.seq (WP.mono (mid_step (by decide) _ _ (IG 3) (ctxA hc k₂') H₂ (kSt_ck k₂' (hS 3 (by decide)))
    (by rw [run4_u, run3_u, hu 3 (by decide)]; rfl) ((hG 3 (by decide)).ck (by decide) k₂')) fun s₃ ⟨k₃, H₃⟩ => ?_)
  have k₃' := k₂'.trans k₃
  refine WP.seq (WP.mono (mid_step (by decide) _ _ (IG 2) (ctxA hc k₃') H₃ (kSt_ck k₃' (hS 2 (by decide)))
    (by rw [run4_u, run4_u, run3_u, hu 2 (by decide)]; rfl) ((hG 2 (by decide)).ck (by decide) k₃'))
    fun s₄ ⟨k₄, H₄⟩ => ?_)
  have k₄' := k₃'.trans k₄
  refine WP.seq (WP.mono (mid_step (by decide) _ _ (IG 1) (ctxA hc k₄') H₄ (kSt_ck k₄' (hS 1 (by decide)))
    (by rw [run4_u, run4_u, run4_u, run3_u, hu 1 (by decide)]; rfl) ((hG 1 (by decide)).ck (by decide) k₄'))
    fun s₅ ⟨k₅, H₅⟩ => ?_)
  have k₅' := k₄'.trans k₅
  exact WP.mono (last_step _ _ (IG 0) (ctxA hc k₅') H₅ (kSt_ck k₅' (hS 0 (by decide)))
    (by rw [run4_u, run4_u, run4_u, run4_u, run3_u, hu 0 (by decide)]; rfl) ((hG 0 (by decide)).ck (by decide) k₅'))
    fun s ⟨k, H⟩ => ⟨k₅'.trans k, H⟩

/-! ## The chain's points -/

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

/-- A window on column `23 - t`, `1 ≤ t ≤ 22`: from `acc t` times `P` to `acc (t + 1)` times `P`. -/
theorem wstep (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) {t : Nat} (h1 : 1 ≤ t) (ht : t ≤ 22) {I : WinIn C.p}
    (hI : TInv C I.X I.N (I.H * I.C) I.L (zmul (acc d t) P)) (hS : Scl C I.xc I.nc I.zc (zmul (colv d (23 - t)) P)) :
    TInv C (winNext I).X (winNext I).N ((winNext I).H * (winNext I).C) (winNext I).L (zmul (acc d (t + 1)) P) := by
  obtain ⟨e1, e2⟩ := win_exc hC hO hP hP0 hn hno hd h1 ht
  have w := win_math hC ha h2 I (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) hI hS e1 e2
  rw [dneg4_zmul hC hP, hC.add_zmul hP] at w
  simp only [acc]
  exact w

/-- Three windows on group `v`'s lanes 2, 1 and 0. -/
theorem run3_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) {v t : Nat} (hv : 1 ≤ v) (h1 : 1 ≤ t) (hvt : t + 4 * v = 21) {I : WinIn C.p}
    {G : Nat → Nat → Fe C} (hI : TInv C I.X I.N (I.H * I.C) I.L (zmul (acc d t) P))
    (hG : ∀ l < 4, Scl C (G 0 l) (G 1 l) (G 2 l) (zmul (colv d (4 * v + l)) P)) :
    TInv C (run3 I G).X (run3 I G).N ((run3 I G).H * (run3 I G).C) (run3 I G).L (zmul (acc d (t + 3)) P) := by
  have a := wstep hC hO ha h2 hP hP0 hn hno hd h1 (by omega) (I := withCol I G 2) hI
    (by rw [show 23 - t = 4 * v + 2 by omega]; exact hG 2 (by decide))
  have b := wstep hC hO ha h2 hP hP0 hn hno hd (t := t + 1) (by omega) (by omega) (I := withCol (winNext (withCol I G 2)) G 1) a
    (by rw [show 23 - (t + 1) = 4 * v + 1 by omega]; exact hG 1 (by decide))
  exact wstep hC hO ha h2 hP hP0 hn hno hd (t := t + 2) (show 1 ≤ t + 2 by omega) (show t + 2 ≤ 22 by omega) b
    (by rw [show 23 - (t + 2) = 4 * v + 0 by omega]; exact hG 0 (by decide))

/-- A group's four windows. -/
theorem run4_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) {v t : Nat} (hv : 1 ≤ v) (h1 : 1 ≤ t) (hvt : t + 4 * v = 20) {I : WinIn C.p}
    {G : Nat → Nat → Fe C} (hI : TInv C I.X I.N (I.H * I.C) I.L (zmul (acc d t) P))
    (hG : ∀ l < 4, Scl C (G 0 l) (G 1 l) (G 2 l) (zmul (colv d (4 * v + l)) P)) :
    TInv C (run4 I G).X (run4 I G).N ((run4 I G).H * (run4 I G).C) (run4 I G).L (zmul (acc d (t + 4)) P) := by
  have a := wstep hC hO ha h2 hP hP0 hn hno hd h1 (by omega) (I := withCol I G 3) hI
    (by rw [show 23 - t = 4 * v + 3 by omega]; exact hG 3 (by decide))
  exact run3_math hC hO ha h2 hP hP0 hn hno hd (t := t + 1) hv (by omega) (by omega) a hG

/-- The last group's windows, and its lane 0 for the last addition. -/
theorem runL_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) {I : WinIn C.p} {G : Nat → Nat → Fe C}
    (hI : TInv C I.X I.N (I.H * I.C) I.L (zmul (acc d 20) P))
    (hG : ∀ l < 4, Scl C (G 0 l) (G 1 l) (G 2 l) (zmul (colv d l) P)) :
    TInv C (runL I G).X (runL I G).N ((runL I G).H * (runL I G).C) (runL I G).L (zmul (acc d 23) P) ∧
      Scl C (runL I G).xc (runL I G).nc (runL I G).zc (zmul (colv d 0) P) := by
  have a := wstep hC hO ha h2 hP hP0 hn hno hd (t := 20) (by decide) (by decide) (I := withCol I G 3) hI (hG 3 (by decide))
  have b := wstep hC hO ha h2 hP hP0 hn hno hd (t := 21) (by decide) (by decide) (I := withCol (winNext (withCol I G 3)) G 2) a
    (hG 2 (by decide))
  exact ⟨wstep hC hO ha h2 hP hP0 hn hno hd (t := 22) (by decide) (by decide) b (hG 1 (by decide)), hG 0 (by decide)⟩

/-- The chain's math: with each group's columns the multiples `colv`, it leaves `acc 23` times `P` and the last
column. -/
theorem chain_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) (IG : Nat → GrpIn C.p) (u2 u3 : Fe C)
    (hG : ∀ v < 6, ∀ l < 4, Scl C (grpG (IG v) 0 l) (grpG (IG v) 1 l) (grpG (IG v) 2 l) (zmul (colv d (4 * v + l)) P)) :
    TInv C (chainW IG u2 u3).X (chainW IG u2 u3).N ((chainW IG u2 u3).H * (chainW IG u2 u3).C) (chainW IG u2 u3).L
      (zmul (acc d 23) P) ∧
      Scl C (chainW IG u2 u3).xc (chainW IG u2 u3).nc (chainW IG u2 u3).zc (zmul (colv d 0) P) := by
  have i0 := ini_math hC (iniOf (IG 5) u2 u3) (hG 5 (by decide) 3 (by decide))
  rw [show colv d (4 * 5 + 3) = acc d 1 by simp [acc]] at i0
  have a5 := run3_math hC hO ha h2 hP hP0 hn hno hd (v := 5) (t := 1) (by decide) (by decide) (by decide) i0 (hG 5 (by decide))
  have a4 := run4_math hC hO ha h2 hP hP0 hn hno hd (v := 4) (t := 4) (by decide) (by decide) (by decide) a5 (hG 4 (by decide))
  have a3 := run4_math hC hO ha h2 hP hP0 hn hno hd (v := 3) (t := 8) (by decide) (by decide) (by decide) a4 (hG 3 (by decide))
  have a2 := run4_math hC hO ha h2 hP hP0 hn hno hd (v := 2) (t := 12) (by decide) (by decide) (by decide) a3 (hG 2 (by decide))
  have a1 := run4_math hC hO ha h2 hP hP0 hn hno hd (v := 1) (t := 16) (by decide) (by decide) (by decide) a2 (hG 1 (by decide))
  exact runL_math hC hO ha h2 hP hP0 hn hno hd a1 fun l hl => by simpa using hG 0 (by decide) l hl

end

/-! ## A group's columns -/

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

/-- Part `j`'s weight, `2^(96 j)`. -/
def Wj (j : Nat) : Int := if j = 0 then 1 else if j = 1 then W1 else if j = 2 then W2 else W3

theorem ent_eq (d : Nat → Nat → Int) (c : Nat) : ∀ j < 4, ent d c j = Wj j * d c j := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp [ent, Wj]

/-- A column of a group: with the tables' entries `(2 e + 1) 2^(96 j) P` at the scale `u`, each part's entry chosen
(`F j`) and signed (`sg j`) as the digit `d c j`, the group leaves the column's multiple `colv d c` times `P`. -/
theorem grp_math (hC : Law C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) (IG : GrpIn C.p) {c l : Nat} (hc : c < 24) (hl : l < 4) {F : Nat → Nat} {sg : Nat → Bool}
    (hT : ∀ j < 4, Sc (IG.u 0) (IG.tx (F j) j) (IG.ty (F j) j) (zmul (((2 * F j + 1 : Nat) : Int) * Wj j) P))
    (hsx : ∀ j < 4, IG.sx j l = IG.tx (F j) j)
    (hsy : ∀ j < 4, IG.sy j l = if sg j then IG.ty (F j) j else -IG.ty (F j) j)
    (hdig : ∀ j < 4, d c j = if sg j then ((2 * F j + 1 : Nat) : Int) else -((2 * F j + 1 : Nat) : Int)) :
    Scl C (grpG IG 0 l) (grpG IG 1 l) (grpG IG 2 l) (zmul (colv d c) P) := by
  let x : Nat → Fe C := fun j => afx (zmul (ent d c j) P)
  let y : Nat → Fe C := fun j => afy (zmul (ent d c j) P)
  have hE : ∀ j < 4, zmul (ent d c j) P = .affine (x j) (y j) ∧ IG.sx j l = x j * (IG.u 0 * IG.u 0) ∧
      IG.sy j l = y j * (IG.u 0 * IG.u 0 * IG.u 0) := by
    intro j hj
    obtain ⟨_, X, Y, eQ, eX, eY⟩ := hT j hj
    have e1 : ent d c j = if sg j then ((2 * F j + 1 : Nat) : Int) * Wj j else -(((2 * F j + 1 : Nat) : Int) * Wj j) := by
      rw [ent_eq d c j hj, hdig j hj]; split <;> grind
    rw [hsx j hj, hsy j hj]
    cases hs : sg j
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
      have ez : zmul (ent d c j) P = .affine X (-Y) := by rw [e1, zmul_neg, eQ]; rfl
      simp only [x, y, ez, afx, afy]
      exact ⟨trivial, eX, by rw [eY]; grind⟩
    · simp only [hs, ↓reduceIte] at e1 ⊢
      have ez : zmul (ent d c j) P = .affine X Y := by rw [e1, eQ]
      simp only [x, y, ez, afx, afy]
      exact ⟨trivial, eX, eY⟩
  obtain ⟨h01, h23, hS, hsum⟩ := grp_exc hC hO hP hP0 hn hno hd hc (x := x) (y := y) fun j hj => (hE j hj).1
  rw [← hsum]
  exact P384Group.grp_col hC h2 IG hl (fun j hj => (hE j hj).2.1) (fun j hj => (hE j hj).2.2) (hT 0 (by decide)).1 h01 h23 hS

end

end VG.Proof.Fe48.X86_64.P384ChainLoop
