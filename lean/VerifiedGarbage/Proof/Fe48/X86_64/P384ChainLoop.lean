module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P384GroupRun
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
open VG.Impl.Fe48.X86_64.P384ChainLoop VG.Impl.Fe48.X86_64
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

theorem cp_run0 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 0) (cpCol 0)] kR := by decide +kernel
theorem cp_run1 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 1) (cpCol 1)] kR := by decide +kernel
theorem cp_run2 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 2) (cpCol 2)] kR := by decide +kernel

local notation "pp" => Spec.P384.p

/-- The values after column `l` is copied to lane 3. -/
def cpX {m : Nat} [NeZero m] (l : Nat) (x : Nat → Fin m) (i : Nat) : Fin m :=
  if i = 4 ∨ i = 5 ∨ i = 6 then x (15 + 3 * (i - 4) + l) else x i

theorem cpRun {l : Nat} (hl : l < 3) : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO l) (cpCol l)] kR := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  exacts [cp_run0, cp_run1, cp_run2]

/-- Column `l` copied to lane 3. -/
theorem cp_wp {l : Nat} (hl : l < 3) {s₀ : State} (hc : Ctx parG s₀) {x : Nat → Fin pp}
    (hH : HoldsS U 0 8 s₀ kR x) :
    WP isa (.block (cpCol l)) s₀ fun s => Vs parG s₀ s ∧ Ctx parG s ∧ HoldsS U 0 8 s kR (cpX l x) :=
  run_okS prodsG (by decide) (by decide) (cpRun hl) hc hH fun i hi => by
    have hi' : i < 24 := hi
    simp only [seqX, Blk.val, outX, cpO, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
      Option.map_some, Option.getD_some, evF, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add, cpX]
    split <;> rfl

/-! ## What the chain keeps -/

/-- What the chain writes: the scale's slot and the group's `x`, from the group's `n` to the masks' copy, and the
chain's point. -/
def zA : List (Nat × Nat) := [(896, 512), (1664, 1664), (3776, 256)]

def parA : Par := { parC with zs := zA }

/-- What the chain keeps: the general registers but `rax`, the regions, and memory outside `zA`. -/
structure CK (s₀ s : State) : Prop where
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Unch (s₀.gpr .rdi) zA s₀.mem s.mem

theorem CK.refl (s : State) : CK s s := ⟨fun _ _ => rfl, rfl, rfl, Unch.refl _ _ _⟩

theorem CK.trans {s₀ s₁ s₂ : State} (h : CK s₀ s₁) (h' : CK s₁ s₂) : CK s₀ s₂ := by
  refine ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr, ?_⟩
  have m' := h'.mem
  rw [h.gpr _ (by decide)] at m'
  exact (h.mem.trans m').mono fun w hw => by
    rcases List.mem_append.1 hw with hw | hw <;> exact hw

theorem CK.of_unch {s₀ s : State} {zs : List (Nat × Nat)} (hs : SubZ zA zs) (hg : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r)
    (hd : s.rd = s₀.rd) (hw : s.wr = s₀.wr) (hm : Unch (s₀.gpr .rdi) zs s₀.mem s.mem) : CK s₀ s :=
  ⟨hg, hd, hw, fun x hx => hm x fun w hw => by
    obtain ⟨z, hz, h1⟩ := hs w hw
    have := hx z hz
    omega⟩

theorem CK.of_vs {s₀ s : State} {zs : List (Nat × Nat)} (hs : SubZ zA zs) (v : Vs { parC with zs } s₀ s) : CK s₀ s :=
  CK.of_unch hs (fun r _ => by rw [v.gpr]) v.rd v.wr v.mem

/-- The context, kept. -/
theorem ctxA {s₀ s : State} (hc : Ctx parA s₀) (h : CK s₀ s) : Ctx parA s := by
  have v : Vs parA s₀ (vm s₀ s) := ⟨rfl, h.mem⟩
  have c := hc.vs prodsG.cst v
  exact VG.Proof.Fe48.X86_64.ctx_of_cst (fun _ => rfl) c (by rw [h.gpr _ (by decide)]; rfl)
    (by rw [h.gpr _ (by decide)]; rfl) (by rw [h.rd]; rfl) (by rw [h.wr]; rfl) fun _ _ => rfl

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

theorem ctxW {s : State} (hc : Ctx parA s) : Ctx parW s := Ctx.zs (P := parA) (zs := zW) subAW (by decide) hc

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
theorem win_step (I : WinIn pp) (G : Nat → Nat → Fin pp) {s₀ : State} (hc : Ctx parA s₀)
    (hH : HoldsS U 0 8 s₀ kR (kRv I G)) :
    WP isa winP.inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (winNext I) G) := by
  obtain ⟨h1, h2⟩ := kRv_split hH
  refine WP.mono (win_wp I (ctxW hc) h1) fun s ⟨v, _, H⟩ => ⟨CK.of_vs subAW v, kRv_join
    (H.congr fun i hi => win_next I i hi) fun i hi => ?_⟩
  dsimp only
  rw [kRv_win I G _ (by omega)]
  exact hdS_unch (by rw [v.gpr]) v.mem (kX_slotW _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)) (h2 i hi)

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

theorem ctxG {s : State} (hc : Ctx parA s) : Ctx parG s := Ctx.zs (P := parA) (zs := P384Group.zG) subAG (by decide) hc

/-- Column `l < 3` to lane 3, and its window. -/
theorem winL_step {l : Nat} (hl : l < 3) (I : WinIn pp) (G : Nat → Nat → Fin pp) {s₀ : State} (hc : Ctx parA s₀)
    (hH : HoldsS U 0 8 s₀ kR (kRv I G)) :
    WP isa (winL l).inlineAll s₀ fun s => CK s₀ s ∧ HoldsS U 0 8 s kR (kRv (winNext (withCol I G l)) G) := by
  show WP isa (.seq (.block (cpCol l)) winP.inlineAll) s₀ _
  refine WP.seq (WP.mono (cp_wp hl (ctxG hc) hH) fun s ⟨v, _, H⟩ => ?_)
  have k := CK.of_vs subAG v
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

theorem masksN_ok {v : Nat} (hv : v < 6) {s : State} (hc : Ctx parA s) :
    ∀ n ≤ 4, WP isa (.block (masksN v n)) s (MInv v n s)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    have ih := masksN_ok hv hc n (by omega)
    simp only [masksN] at ih ⊢
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono ih fun t ⟨tk, tu, tb⟩ => ?_
    have hct : Ctx parA t := ctxA hc (CK.of_unch (zs := [(3296, 8 * n)]) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      exact ⟨(1664, 1664), by decide, by simp only; omega⟩) (fun r hr => tk.1 r (by simpa using hr)) tk.2.1 tk.2.2 tu)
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

end VG.Proof.Fe48.X86_64.P384ChainLoop
