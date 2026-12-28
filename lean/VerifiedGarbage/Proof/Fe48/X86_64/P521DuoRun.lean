module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoVal
public import VerifiedGarbage.Proof.Fe48.X86_64.DuoExec
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop

/-!
# P-521 on x86-64 with AVX512_IFMA: doublings in the slope plane, two products at a time: the machine

`P521Duo.dblsCode` on the state's slots: the copies between slots and rows (`cpys_ok`), the elements that the rows then
hold (`is_of_hdW`, `hdW_of_is`), and the function (`dbls_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.Duo VG.Impl.Fe48.X86_64.P521Duo
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Fe48.X86_64.Duo
open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl PS.dbls)
open VG.Proof.Mont (word)
open VG.Proof.P256.X86_64.Ifma (ofI ofI_natCast)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Spec.P521 (p)

/-! ## Copies -/

/-- The copies `l` are within `N` bytes, and none changes what a later one reads or an earlier one wrote. -/
def cpyOk (N : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | c :: l => Nat.ble (c.1 + 16) N && Nat.ble (c.2 + 16) N &&
      l.all (fun d => (Nat.ble (c.1 + 16) d.2 || Nat.ble (d.2 + 16) c.1) && (Nat.ble (c.1 + 16) d.1 || Nat.ble (d.1 + 16) c.1)) &&
      cpyOk N l

theorem cpyOk_le {N : Nat} : ∀ {l : List (Nat × Nat)}, cpyOk N l = true → ∀ d ∈ l, d.1 + 16 ≤ N ∧ d.2 + 16 ≤ N
  | [], _, _, h => absurd h List.not_mem_nil
  | c :: l, h, d, hd => by
    simp only [cpyOk, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1.1
    · exact cpyOk_le h.2 d hd

/-- What copies keep. -/
structure CpKeep (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  kreg : t.kreg = s.kreg
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem cpys_ok {B : Addr} {N : Nat} (hN : N < 2 ^ 62) : ∀ (l : List (Nat × Nat)) (s : State), cpyOk N l = true → s.gpr .rdi = B →
    (∀ d, d + 16 ≤ N → InRegions s.wr (B + BitVec.ofNat 64 d) 16) →
    WP isa (.block (l.flatMap cpy)) s fun t => CpKeep s t ∧
      (∀ c ∈ l, t.mem.readW (B + BitVec.ofNat 64 c.1) 128 = s.mem.readW (B + BitVec.ofNat 64 c.2) 128) ∧
      Unch B (l.map fun c => (c.1, 16)) s.mem t.mem
  | [], s, _, _, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => absurd h List.not_mem_nil, Unch.refl _ _ _⟩
  | c :: l, s, h, hB, hw => by
    simp only [cpyOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have ea (n : Nat) (u : State) (hu : u.gpr .rdi = B) : u.ea (at_ .rdi n) = B + BitVec.ofNat 64 n := by
      rw [← hu]; rfl
    let v := s.mem.readW (B + BitVec.ofNat 64 c.2) 128
    let s₁ := s.setV .l128 .xmm0 v 0
    let s₂ : State := { s₁ with mem := s.mem.writeW (B + BitVec.ofNat 64 c.1) v }
    have e1 : exec (.vmovdquLoad .l128 .xmm0 (at_ .rdi c.2)) s = some s₁ := by
      show (s.load128 (s.ea (at_ .rdi c.2))).map _ = _
      rw [ea _ _ hB, State.load128, ite_eq_left (inReg_right (hw _ h2))]; rfl
    have e2 : exec (.vmovdquStore .l128 (at_ .rdi c.1) .xmm0) s₁ = some s₂ := by
      show s₁.store128 (s₁.ea (at_ .rdi c.1)) (s₁.xmm .xmm0) = _
      rw [ea _ s₁ hB, State.store128, ite_eq_left (show InRegions s₁.wr _ 16 from hw _ h1)]; rfl
    rw [List.flatMap_cons]
    refine WP.block_cons_iff.2 ⟨s₁, e1, WP.block_cons_iff.2 ⟨s₂, e2, ?_⟩⟩
    refine WP.mono (cpys_ok hN l s₂ h4 hB hw) fun t ⟨k, r, m⟩ => ⟨⟨k.gpr, k.kreg, k.rd, k.wr⟩, fun d hd => ?_, fun x hx => ?_⟩
    · have hU : ∀ x, (∀ w ∈ l, VG.Proof.Mont.ofs B x < w.1 ∨ w.1 + 16 ≤ VG.Proof.Mont.ofs B x) → t.mem x = s₂.mem x := fun x hx =>
        m x fun w hw => by obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hw; exact hx c' hc'
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [show t.mem.readW (B + BitVec.ofNat 64 d.1) 128 = s₂.mem.readW (B + BitVec.ofNat 64 d.1) 128 from
          Mem.readW_congr fun i hi => hU _ fun w hw => by
            have := h3 w hw
            rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
            omega]
        exact Mem.readW_writeW_self (n := 16) _ _ _ (by decide)
      · rw [r d hd]
        exact Mem.readW_writeW_sep (Offset.sep B (by have := (h3 d hd).1; omega) (by have := cpyOk_le h4 d hd; omega) (by omega)) (by decide)
    · rw [m x fun w hw => hx w (List.mem_cons_of_mem _ hw)]
      have := hx (c.1, 16) List.mem_cons_self
      refine Mem.write_apply (n := 16) fun h => ?_
      rw [Offset.lt_iff x B (by omega)] at h
      simp only [VG.Proof.Mont.ofs] at this
      omega

/-! ## Elements in slots and in rows -/

theorem nth_eq : ∀ l : List Nat, l.length = 11 → l = [nth 0 l 0, nth 0 l 1, nth 0 l 2, nth 0 l 3, nth 0 l 4, nth 0 l 5,
    nth 0 l 6, nth 0 l 7, nth 0 l 8, nth 0 l 9, nth 0 l 10]
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem ofI_num {a : Nat → Nat} {A : Nat → Nat} {x : El}
    (h : ∀ i < 11, A (nth 0 x.at i) = a (slotRow i) ∧ nth 0 x.at i < one) :
    ofI p (numL (fun j => (a j : Int)) 11) = fe W A x := by
  have e : numL (fun j => (a j : Int)) 11 = ((x.val W A : Nat) : Int) := by
    rw [El.val]
    have hx := nth_eq x.at x.at_len
    rw [hx, W]
    simp only [ev_lin, (h 0 (by decide)).2, (h 1 (by decide)).2, (h 2 (by decide)).2, (h 3 (by decide)).2, (h 4 (by decide)).2,
      (h 5 (by decide)).2, (h 6 (by decide)).2, (h 7 (by decide)).2, (h 8 (by decide)).2, (h 9 (by decide)).2, (h 10 (by decide)).2,
      (h 0 (by decide)).1, (h 1 (by decide)).1, (h 2 (by decide)).1, (h 3 (by decide)).1, (h 4 (by decide)).1,
      (h 5 (by decide)).1, (h 6 (by decide)).1, (h 7 (by decide)).1, (h 8 (by decide)).1, (h 9 (by decide)).1, (h 10 (by decide)).1]
    show (a 0 : Int) + 2 ^ 48 * (a 1 + 2 ^ 47 * (a 2 + 2 ^ 48 * (a 3 + 2 ^ 47 * (a 4 + 2 ^ 47 * (a 5 + 2 ^ 48 * (a 6 +
      2 ^ 47 * (a 7 + 2 ^ 47 * (a 8 + 2 ^ 48 * (a 9 + 2 ^ 47 * (a 10 + 2 ^ 47 * 0)))))))))) = _
    simp only [lin, Duo.ev, slotRow, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod]
    omega
  rw [e, ofI_natCast]; rfl

/-- Where an element's limbs are in the working space: place `i` of the element `e` of `f`'s registers `b` to `b + 2` is
limb `slotRow i` of lane `k` of the slot at place `q`. -/
def Same (f : Nat → Nat → BitVec 64) (b e : Nat) (s : State) (q k : Nat) : Prop :=
  ∀ i < 11, f (b + i / 4) (2 * (i % 4) + e) = word s.mem (s.gpr .rdi) (32 * (q + slotRow i - 32) + 8 * k)

theorem slotRow_surj : ∀ j < 11, ∃ i < 11, slotRow i = j := by decide

theorem slotRow_lt (i : Nat) : slotRow i < 11 := Nat.mod_lt _ (by decide)

theorem bd_in : ∀ i < 11, 16777217 * UW (slotRow i) ≤ nth 0 (bnd (2 ^ 47 + 2 ^ 24) (2 ^ 48 + 2 ^ 24)) i ∧ nth 0 (bnd 0 0) i = 0 := by
  decide +kernel

theorem bd_out : ∀ i < 11, nth 0 (bnd (2 ^ 50) (2 ^ 51)) i ≤ 134217728 * UW (slotRow i) ∧ 134217728 * UW (slotRow i) < 2 ^ 63 := by
  decide +kernel

/-- The numbers of an element's atoms, as in `rv`. -/
theorem at_row {b e : Nat} (hb : b < 1000) (he : e < 2) {i : Nat} (hi : i < 11) (f : Nat → Nat → BitVec 64) :
    (fun x => (f (x / 8) (x % 8)).toNat) (nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i) =
      (f (b + i / 4) (2 * (i % 4) + e)).toNat ∧ nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i < one := by
  rw [at_nth _ he hi]
  have e' : (if i / 4 = 0 then 8 * b else if i / 4 = 1 then 8 * (b + 1) else 8 * (b + 2)) + 2 * (i % 4) + e =
      8 * (b + i / 4) + (2 * (i % 4) + e) := by
    split
    · omega
    · split <;> omega
  simp only
  rw [e', show (8 * (b + i / 4) + (2 * (i % 4) + e)) / 8 = b + i / 4 by omega,
    show (8 * (b + i / 4) + (2 * (i % 4) + e)) % 8 = 2 * (i % 4) + e by omega]
  exact ⟨rfl, by unfold one; omega⟩

theorem toInt_nn {w : BitVec 64} (h : 0 ≤ w.toInt) : w.toInt = (w.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h
  · rename_i h'; rw [ite_eq_left h']
  · have := w.isLt; omega

theorem toInt_small {w : BitVec 64} (h : w.toNat < 2 ^ 63) : w.toInt = (w.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]

/-- The elements that a slot's lane and the rows hold. -/
theorem val_same {f : Nat → Nat → BitVec 64} {b e : Nat} (hb : b < 1000) (he : e < 2) {s : State} {q k : Nat}
    (h : Same f b e s q k) (hp : ∀ j < 11, pl 0 s (q + j) k = ((word s.mem (s.gpr .rdi) (32 * (q + j - 32) + 8 * k)).toNat : Int)) :
    ofI p (numL (fun j => pl 0 s (q + j) k) 11) = rv f b e := by
  rw [numL_cg hp]
  exact ofI_num (a := fun j => (word s.mem (s.gpr .rdi) (32 * (q + j - 32) + 8 * k)).toNat) fun i hi => by
    obtain ⟨h1, h2⟩ := at_row hb he hi f
    exact ⟨h1.trans (by rw [h i hi]), h2⟩

theorem is_of_hdW {f : Nat → Nat → BitVec 64} {b e : Nat} (hb : b < 1000) (he : e < 2) {s : State} {q k : Nat} (hq : 32 ≤ q)
    (h : Same f b e s q k) {x : Fin p} (H : HdW UW 0 11 s ⟨q, k, 16777217, 0⟩ x) : Is f (lR b e) x := by
  have hb' : ∀ j < 11, 0 ≤ pl 0 s (q + j) k ∧ pl 0 s (q + j) k ≤ 16777217 * UW j := fun j hj => by
    have := H.bd j hj; simp only at this; omega
  have hp : ∀ j < 11, pl 0 s (q + j) k = ((word s.mem (s.gpr .rdi) (32 * (q + j - 32) + 8 * k)).toNat : Int) := fun j hj => by
    have := (hb' j hj).1
    rw [pl_slot rfl (by omega)] at this ⊢
    exact toInt_nn this
  refine ⟨fun i hi => ?_, (val_same hb he h hp).symm.trans H.val⟩
  have h2 := (hb' _ (slotRow_lt i)).2
  rw [hp _ (slotRow_lt i), ← h i hi] at h2
  have hU : 16777217 * UW (slotRow i) ≤ nth 0 (lR b e).hi i ∧ nth 0 (lR b e).lo i = 0 := bd_in i hi
  exact ⟨by rw [hU.2]; exact Nat.zero_le _, Int.ofNat_le.1 (Int.le_trans h2 (Int.ofNat_le.2 hU.1))⟩

/-- A slot's lane holds an element with the bounds `h` times those of its limbs. -/
theorem hdW_of {f : Nat → Nat → BitVec 64} {l : Loc} (hb : l.b < 1000) (he : l.e < 2) {h : Nat}
    (hh : ∀ i < 11, nth 0 l.hi i ≤ h * UW (slotRow i) ∧ h * UW (slotRow i) < 2 ^ 63) {s : State} {q k : Nat} (hq : 32 ≤ q)
    (hs : Same f l.b l.e s q k) {x : Fin p} (H : Is f l x) : HdW UW 0 11 s ⟨q, k, h, 0⟩ x := by
  have hb' : ∀ j < 11, (word s.mem (s.gpr .rdi) (32 * (q + j - 32) + 8 * k)).toNat ≤ h * UW j ∧ h * UW j < 2 ^ 63 := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := slotRow_surj j hj
    have h1 := (H.bd i hi).2
    rw [hs i hi] at h1
    exact ⟨Nat.le_trans h1 (hh i hi).1, (hh i hi).2⟩
  have hp : ∀ j < 11, pl 0 s (q + j) k = ((word s.mem (s.gpr .rdi) (32 * (q + j - 32) + 8 * k)).toNat : Int) := fun j hj => by
    rw [pl_slot rfl (by omega)]
    exact toInt_small (by have := hb' j hj; omega)
  refine ⟨fun j hj => ?_, (val_same hb he hs hp).trans H.val⟩
  simp only
  rw [hp j hj, ← Int.natCast_mul]
  have := (hb' j hj).1
  omega

theorem hdW_of_is {f : Nat → Nat → BitVec 64} {b e : Nat} (hb : b < 1000) (he : e < 2) {s : State} {q k : Nat} (hq : 32 ≤ q)
    (h : Same f b e s q k) {x : Fin p} (H : Is f (lO b e) x) : HdW UW 0 11 s ⟨q, k, 134217728, 0⟩ x :=
  hdW_of (l := lO b e) hb he bd_out hq h H

/-- An element of `f` is one of `g` where they agree. -/
theorem Is.congr {f g : Nat → Nat → BitVec 64} {n : Nat} {l : Loc} {x : Fin p} (H : Is f l x) (hb : l.b + 2 < n) (hn : n ≤ 32)
    (he : l.e < 2) (h : ∀ r < n, ∀ j < 8, g r j = f r j) : Is g l x := by
  have e : ∀ i < 11, g (l.b + i / 4) (2 * (i % 4) + l.e) = f (l.b + i / 4) (2 * (i % 4) + l.e) := fun i hi => h _ (by omega) _ (by omega)
  refine ⟨fun i hi => by rw [e i hi]; exact H.bd i hi, Eq.trans (fe_congr fun i hi => ?_) H.val⟩
  obtain ⟨h1, h2⟩ := at_row (b := l.b) (by omega) he hi g
  exact ⟨congrArg (· % p) (h1.trans ((congrArg BitVec.toNat (e i hi)).trans (at_row (b := l.b) (by omega) he hi f).1.symm)), h2, h2⟩

theorem DInv.congr {S : PS p} {f g : Nat → Nat → BitVec 64} (H : DInv S f) (h : ∀ r < 32, ∀ j < 8, g r j = f r j) : DInv S g := by
  obtain ⟨h1, h2, h3, x, y, h4, h5, h6⟩ := H
  exact ⟨h1.congr (by decide) (Nat.le_refl _) (by decide) h, h2.congr (by decide) (Nat.le_refl _) (by decide) h,
    h3.congr (by decide) (Nat.le_refl _) (by decide) h, x, y, h4.congr (by decide) (Nat.le_refl _) (by decide) h,
    h5.congr (by decide) (Nat.le_refl _) (by decide) h, h6⟩

/-! ## The function's state -/

/-- What the function writes: the state's slot, the slot at 7648, and the rows. -/
def zF : List (Nat × Nat) := [(4032, 352), (7648, 352), (8000, 576)]

/-- What the function runs with: the working space writable, and the constant vectors at `r10`, apart from the parts `zs`
of the working space. -/
structure DCtx (zs : List (Nat × Nat)) (s : State) : Prop where
  wr : ∀ d, d + 64 ≤ 16384 → InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 64
  rd : ∀ c < 42, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c)) 64
  sep : ∀ c < 42, ∀ z ∈ zs, Mem.Sep (s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c)) 64 (s.gpr .rdi + BitVec.ofNat 64 z.1) z.2
  cst : ∀ c < 42, ∀ j < 8, s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c) + BitVec.ofNat 64 (8 * j)) 64 = duoC c j

/-- What parts of the function keep. -/
structure Fr (zs : List (Nat × Nat)) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .rax → r ≠ .rbx → t.gpr r = s.gpr r
  kreg : ∀ k, k ≠ .k6 → k ≠ .k7 → t.kreg k = s.kreg k
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : Unch (s.gpr .rdi) zs s.mem t.mem

theorem Fr.trans {zs : List (Nat × Nat)} {s t u : State} (h : Fr zs s t) (h' : Fr zs t u) : Fr zs s u :=
  ⟨fun r h1 h2 => (h'.gpr r h1 h2).trans (h.gpr r h1 h2), fun k h1 h2 => (h'.kreg k h1 h2).trans (h.kreg k h1 h2),
    h'.rd.trans h.rd, h'.wr.trans h.wr, fun x hx => by
      rw [h'.mem x (by rw [h.gpr _ (by decide) (by decide)]; exact hx), h.mem x hx]⟩

theorem Fr.mono {zs zs' : List (Nat × Nat)} {s t : State} (h : Fr zs s t) (hz : ∀ z ∈ zs, ∃ z' ∈ zs', z'.1 ≤ z.1 ∧ z.1 + z.2 ≤ z'.1 + z'.2) :
    Fr zs' s t := ⟨h.gpr, h.kreg, h.rd, h.wr, h.mem.cover hz⟩

/-- Memory changed only in the parts `zs` keeps the context. -/
theorem DCtx.unch {zs : List (Nat × Nat)} (hz : ∀ z ∈ zs, z.1 + z.2 ≤ 2 ^ 62) {s t : State} (hc : DCtx zs s) (hd : t.gpr .rdi = s.gpr .rdi)
    (h10 : t.gpr .r10 = s.gpr .r10) (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hm : Unch (s.gpr .rdi) zs s.mem t.mem) : DCtx zs t := by
  refine ⟨by rw [hd, hw]; exact hc.wr, by rw [h10, hr, hw]; exact hc.rd, by rw [hd, h10]; exact hc.sep, fun c hc' j hj => ?_⟩
  rw [h10, ← hc.cst c hc' j hj]
  refine Mem.readW_congr fun i hi => hm _ fun z hz' => ?_
  have hs := hc.sep c hc' z hz'
  generalize s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c) = a at hs ⊢
  have := hs (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]; omega)
  rw [Offset.lt_iff _ _ (by have := hz z hz'; omega)] at this
  simp only [VG.Proof.Mont.ofs]
  omega

theorem DCtx.fr {zs : List (Nat × Nat)} (hz : ∀ z ∈ zs, z.1 + z.2 ≤ 2 ^ 62) {s t : State} (hc : DCtx zs s) (h : Fr zs s t) : DCtx zs t :=
  hc.unch hz (h.gpr .rdi (by decide) (by decide)) (h.gpr .r10 (by decide) (by decide)) h.rd h.wr h.mem

/-- The masks are set. -/
def Ks (s : State) : Prop := ∀ o, ∀ j < 8, (s.kreg (kOf o)).getLsbD j = isM o j

theorem ea_row (s : State) (r : Nat) : s.ea (lay.row r) = s.gpr .rdi + BitVec.ofNat 64 (RB + 64 * r) := rfl
theorem ea_cst (s : State) (c : Nat) : s.ea (lay.cst c) = s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c) := rfl

theorem env_of {zs : List (Nat × Nat)} (hz : (8000, 576) ∈ zs) {s : State} (hc : DCtx zs s) (hk : Ks s) : Env lay 9 42 duoC s := by
  refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, fun c h => ?_, fun c h r hr => ?_, fun c h j hj => ?_, hk⟩
  · rw [ea_row]; exact hc.wr _ (by unfold RB; omega)
  · rw [ea_row, ea_row]
    exact Offset.sep _ (by omega) (by unfold RB; omega) (by unfold RB; omega)
  · rw [ea_cst]; exact hc.rd c h
  · rw [ea_cst, ea_row]
    intro x h1 h2
    refine hc.sep c h _ hz x h1 ?_
    rw [Offset.lt_iff _ _ (by unfold RB; omega)] at h2
    rw [Offset.lt_iff _ _ (by decide)]
    simp only [RB] at h2 ⊢
    omega
  · rw [ea_cst]; exact hc.cst c h j hj

/-- The state as the programs see it. -/
def msOf (s : State) : MS := ⟨fun r j => s.vzqword (vreg r) j, fun r j => s.mem.readW (s.ea (lay.row r) + BitVec.ofNat 64 (8 * j)) 64⟩

theorem at_self (s : State) : At lay 9 s s (msOf s) := ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem fr_of_at {s t : State} {u : MS} (h : At lay 9 s t u) : Fr [(8000, 576)] s t := by
  refine ⟨fun r _ _ => by rw [h.gpr], fun k _ _ => by rw [h.kreg], h.rd, h.wr, fun x hx => h.mem x fun r hr h' => ?_⟩
  have := hx _ (List.mem_singleton_self _)
  rw [ea_row, Offset.lt_iff _ _ (by unfold RB; omega)] at h'
  simp only [VG.Proof.Mont.ofs, RB] at this h'
  omega

/-- The masks set, through `rax`. -/
theorem masks_ok (s : State) : WP isa (.block (VG.Impl.Fe48.X86_64.LanesK.setK .k6 0x55 ++ VG.Impl.Fe48.X86_64.LanesK.setK .k7 0xAA)) s
    fun t => Fr [] s t ∧ Ks t ∧ t.mem = s.mem ∧ t.gpr .rbx = s.gpr .rbx := by
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl,
    WP.block_nil ⟨⟨fun r h1 _ => ?_, fun k h1 h2 => ?_, rfl, rfl, fun _ _ => rfl⟩, ?_, rfl, rfl⟩⟩⟩⟩⟩
  · cases r <;> first | rfl | exact absurd rfl h1
  · cases k <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · intro o
    cases o
    · show ∀ j < 8, (kmovw ((BitVec.ofNat 32 0x55).setWidth 64)).getLsbD j = isM false j
      decide
    · show ∀ j < 8, (kmovw ((BitVec.ofNat 32 0xAA).setWidth 64)).getLsbD j = isM true j
      decide

/-- A round's count and test. -/
theorem dec_ok (s : State) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t.zf = some (decide (j - 1 = 0)) ∧ Fr [] s t ∧ t.kreg = s.kreg ∧
        ∀ r k, t.vzqword r k = s.vzqword r k := by
  obtain ⟨s₁, e₁, h₁⟩ := WP.block_cons_iff.1 (P384Plane.decTest_ok s hj hj' hb)
  obtain ⟨s₂, e₂, h₂⟩ := WP.block_cons_iff.1 h₁
  refine WP.block_cons_iff.2 ⟨s₁, e₁, WP.block_cons_iff.2 ⟨s₂, e₂, WP.block_nil ?_⟩⟩
  obtain ⟨⟨a, b, k⟩, -⟩ := WP.block_nil_iff.1 h₂
  cases e₁
  cases e₂
  exact ⟨a, b, ⟨fun r _ hr => k.1 r (by simpa using hr), fun _ _ _ => rfl, k.2.2.1, k.2.2.2, fun x _ => by rw [k.2.1]⟩, rfl,
    fun _ _ => rfl⟩

theorem in_ex : dIn.all (exOk 9 42) = true := by decide +kernel
theorem body_ex : dBody.all (exOk 9 42) = true := by decide +kernel
theorem out_ex : dOut.all (exOk 9 42) = true := by decide +kernel

/-- Two words of a copy. -/
theorem cpy_word {B : Addr} {m m' : Mem} {c : Nat × Nat}
    (h : m'.readW (B + BitVec.ofNat 64 c.1) 128 = m.readW (B + BitVec.ofNat 64 c.2) 128) {e : Nat} (he : e < 2) :
    word m' B (c.1 + 8 * e) = word m B (c.2 + 8 * e) := by
  have h1 := qword_load2 m' (B + BitVec.ofNat 64 c.1) he
  have h2 := qword_load2 m (B + BitVec.ofNat 64 c.2) he
  rw [h, h2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h1
  exact h1.symm

theorem gather_ok : cpyOk 16384 (gather 4032) = true := by decide +kernel
theorem scatter_ok : cpyOk 16384 (scatter 4032 7648) = true := by decide +kernel

theorem scatter_far : ∀ i < 11, ∀ k < 4, 2 ≤ k → ∀ z ∈ (scatter 4032 7648).map (fun c => (c.1, 16)),
    7648 + 32 * i + 8 * k + 8 ≤ z.1 ∨ z.1 + z.2 ≤ 7648 + 32 * i + 8 * k := by decide +kernel

/-- What the function leaves in the slots, for the state `S`: `(s, h, t, H)`, and `(1, F)` in two lanes, where `h F` is `η`. -/
def DSlots (S : PS p) (s : State) : Prop :=
  ∃ h F, HdW UW 0 11 s ⟨158, 0, 134217728, 0⟩ S.s ∧ HdW UW 0 11 s ⟨158, 1, 134217728, 0⟩ h ∧
    HdW UW 0 11 s ⟨158, 2, 134217728, 0⟩ S.t ∧ HdW UW 0 11 s ⟨158, 3, 134217728, 0⟩ S.H ∧
    HdW UW 0 11 s ⟨271, 0, 134217728, 0⟩ (1 : Fin p) ∧ HdW UW 0 11 s ⟨271, 1, 134217728, 0⟩ F ∧ h * F = S.eta

/-- The state in its slot. -/
def SSlot (S : PS p) (s : State) : Prop :=
  HdW UW 0 11 s ⟨158, 0, 16777217, 0⟩ S.s ∧ HdW UW 0 11 s ⟨158, 1, 16777217, 0⟩ S.eta ∧
    HdW UW 0 11 s ⟨158, 2, 16777217, 0⟩ S.t ∧ HdW UW 0 11 s ⟨158, 3, 16777217, 0⟩ S.H

theorem in_all {zs : List (Nat × Nat)} (hz : (8000, 576) ∈ zs) {S : PS p} {s : State} (hc : DCtx zs s) (hk : Ks s) (hS : SSlot S s)
    {Q : State → Prop} {c : Prog isa}
    (k : ∀ t, Fr [(8000, 576)] s t → Ks t → t.gpr .rbx = s.gpr .rbx → DInv S (msOf t).r → WP isa c t Q) :
    WP isa (.seq (.block ((gather 4032).flatMap cpy)) (.seq (.block (code lay dIn)) c)) s Q := by
  have hw16 : ∀ d, d + 16 ≤ 16384 → InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 16 := fun d hd => by
    by_cases h : d + 64 ≤ 16384
    · exact inside (d := 0) (hc.wr d h) (by decide) (by decide) |> fun h => by rwa [BitVec.add_zero] at h
    · have := inside (d := d - 16320) (n := 16) (hc.wr 16320 (by decide)) (by omega) (by decide)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16320 + (d - 16320) = d by omega] at this
  refine WP.seq (WP.mono (cpys_ok (by decide) _ s gather_ok rfl hw16) fun t ⟨K, R, M⟩ => ?_)
  have hd : t.gpr .rdi = s.gpr .rdi := by rw [K.gpr]
  have F1 : Fr [(8000, 576)] s t := ⟨fun r _ _ => by rw [K.gpr], fun k _ _ => by rw [K.kreg], K.rd, K.wr, M.cover fun z hz => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    revert c; decide +kernel⟩
  have hk1 : Ks t := fun o j hj => by rw [K.kreg]; exact hk o j hj
  have hc1 : DCtx [(8000, 576)] t := DCtx.fr (by decide) ⟨hc.wr, hc.rd, fun c h z hz' => by
    cases List.mem_singleton.1 hz'; exact hc.sep c h _ hz, hc.cst⟩ F1
  have same (b k : Nat) (hbk : ∀ i < 11, (RB + 64 * b + 16 * i, 4032 + 32 * slotRow i + 16 * (k / 2)) ∈ gather 4032) :
      Same (msOf t).m b (k % 2) s 158 k := fun i hi => by
    have := cpy_word (R _ (hbk i hi)) (e := k % 2) (Nat.mod_lt _ (by decide))
    show t.mem.readW (t.ea (lay.row _) + _) 64 = _
    rw [ea_row, hd, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Eq.trans ?_ (this.trans ?_)
    · refine congrArg (fun n => t.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
    · refine congrArg (fun n => s.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
  obtain ⟨S1, S2, S3, S4⟩ := hS
  have D := in_ok (u := msOf t) (is_of_hdW (b := 0) (e := 0) (by decide) (by decide) (by decide) (same 0 0 (by decide +kernel)) S1)
    (is_of_hdW (b := 0) (e := 1) (by decide) (by decide) (by decide) (same 0 1 (by decide +kernel)) S2)
    (is_of_hdW (b := 3) (e := 0) (by decide) (by decide) (by decide) (same 3 2 (by decide +kernel)) S3)
    (is_of_hdW (b := 3) (e := 1) (by decide) (by decide) (by decide) (same 3 3 (by decide +kernel)) S4)
  refine WP.seq (WP.mono (run_exec (env_of (List.mem_singleton_self _) hc1 hk1) dIn in_ex (at_self t)) fun t' A => ?_)
  exact k t' (F1.trans (fr_of_at A)) (fun o j hj => by rw [A.kreg]; exact hk1 o j hj) (by rw [A.gpr, K.gpr]) (D.congr A.reg)

theorem loop_ok {zs : List (Nat × Nat)} (hz : (8000, 576) ∈ zs) {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS p} {s : State}
    (hc : DCtx zs s) (hk : Ks s) (hS : DInv S (msOf s).r) (hb : s.gpr .rbx = BitVec.ofNat 64 n) :
    WP isa (.loop (.seq (.block (code lay dBody)) (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne) s fun t =>
      Fr [(8000, 576)] s t ∧ Ks t ∧ DInv (S.dbls n) (msOf t).r := by
  replace hc : DCtx [(8000, 576)] s := ⟨hc.wr, hc.rd, fun c h z hz' => by
    cases List.mem_singleton.1 hz'; exact hc.sep c h _ hz, hc.cst⟩
  let Inv (j : Nat) (t : State) : Prop :=
    Fr [(8000, 576)] s t ∧ Ks t ∧ DInv (S.dbls (n - j)) (msOf t).r ∧ t.gpr .rbx = BitVec.ofNat 64 j
  refine VG.Proof.Weierstrass.X86_64.countLoop_ok (Inv := Inv) (fun j t hj hjn ⟨F, K, D, b⟩ => ?_) (fun t ⟨F, K, D, _⟩ => ⟨F, K, D⟩) hn
    ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, Unch.refl _ _ _⟩, hk, by rw [Nat.sub_self]; exact hS, hb⟩
  have hc1 := hc.fr (by decide) F
  refine WP.seq (WP.mono (run_exec (env_of (List.mem_singleton_self _) hc1 K) dBody body_ex (at_self t)) fun t' A => ?_)
  refine WP.mono (dec_ok t' hj (by omega) (by rw [A.gpr]; exact b)) fun u ⟨b', z, F', k', v'⟩ => ⟨⟨(F.trans (fr_of_at A)).trans
    (F'.mono fun _ h => absurd h List.not_mem_nil), fun o i hi => by rw [k', A.kreg]; exact K o i hi, ?_, b'⟩, z⟩
  rw [show n - (j - 1) = (n - j) + 1 by omega]
  exact (body_ok D).congr fun r hr i hi => (v' _ _).trans (A.reg r hr i hi)

theorem out_all {zs : List (Nat × Nat)} (hz : (8000, 576) ∈ zs) {S : PS p} {s : State} (hc : DCtx zs s) (hk : Ks s) (hS : DInv S (msOf s).r) :
    WP isa (.seq (.block (code lay dOut)) (.block ((scatter 4032 7648).flatMap cpy))) s fun t => Fr zF s t ∧ DSlots S t ∧
      ∀ i < 11, ∀ k, 2 ≤ k → k < 4 → word t.mem (s.gpr .rdi) (7648 + 32 * i + 8 * k) = word s.mem (s.gpr .rdi) (7648 + 32 * i + 8 * k) := by
  replace hc : DCtx [(8000, 576)] s := ⟨hc.wr, hc.rd, fun c h z hz' => by
    cases List.mem_singleton.1 hz'; exact hc.sep c h _ hz, hc.cst⟩
  refine WP.seq (WP.mono (run_exec (env_of (List.mem_singleton_self _) hc hk) dOut out_ex (at_self s)) fun t A => ?_)
  have F1 := fr_of_at A
  have hd : t.gpr .rdi = s.gpr .rdi := by rw [A.gpr]
  have hw16 : ∀ d, d + 16 ≤ 16384 → InRegions t.wr (t.gpr .rdi + BitVec.ofNat 64 d) 16 := fun d hd' => by
    rw [hd, A.wr]
    by_cases h : d + 64 ≤ 16384
    · exact inside (d := 0) (hc.wr d h) (by decide) (by decide) |> fun h => by rwa [BitVec.add_zero] at h
    · have := inside (d := d - 16320) (n := 16) (hc.wr 16320 (by decide)) (by omega) (by decide)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16320 + (d - 16320) = d by omega] at this
  refine WP.mono (cpys_ok (by decide) _ t scatter_ok rfl hw16) fun u ⟨K, R, M⟩ => ?_
  have F2 : Fr zF t u := ⟨fun r _ _ => by rw [K.gpr], fun k _ _ => by rw [K.kreg], K.rd, K.wr, M.cover fun z hz => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    revert c; decide +kernel⟩
  have hu : u.gpr .rdi = t.gpr .rdi := by rw [K.gpr]
  have same (b k q : Nat) (hb : b + 2 < 9) (hq : 32 ≤ q)
      (hbk : ∀ i < 11, (32 * (q - 32) + 32 * slotRow i + 16 * (k / 2), RB + 64 * b + 16 * i) ∈ scatter 4032 7648) :
      Same (run duoC (msOf s) dOut).m b (k % 2) u q k := fun i hi => by
    have := cpy_word (R _ (hbk i hi)) (e := k % 2) (Nat.mod_lt _ (by decide))
    rw [← A.row _ (by omega) _ (by omega), ea_row, BitVec.add_assoc, ← BitVec.ofNat_add, hu, ← hd]
    refine Eq.trans ?_ (this.symm.trans ?_)
    · refine congrArg (fun n => t.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
    · refine congrArg (fun n => u.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
  obtain ⟨O1, O2, O3, O4, h, F, O5, O6, O7⟩ := out_ok hS
  refine ⟨(F1.mono (by decide)).trans F2, ⟨h, F,
    hdW_of_is (b := 0) (e := 0) (by decide) (by decide) (by decide) (same 0 0 158 (by decide) (by decide) (by decide +kernel)) O1,
    hdW_of_is (b := 0) (e := 1) (by decide) (by decide) (by decide) (same 0 1 158 (by decide) (by decide) (by decide +kernel)) O5,
    hdW_of_is (b := 3) (e := 0) (by decide) (by decide) (by decide) (same 3 2 158 (by decide) (by decide) (by decide +kernel)) O2,
    hdW_of_is (b := 3) (e := 1) (by decide) (by decide) (by decide) (same 3 3 158 (by decide) (by decide) (by decide +kernel)) O3,
    hdW_of_is (b := 6) (e := 0) (by decide) (by decide) (by decide) (same 6 0 271 (by decide) (by decide) (by decide +kernel)) O4,
    hdW_of_is (b := 6) (e := 1) (by decide) (by decide) (by decide) (same 6 1 271 (by decide) (by decide) (by decide +kernel)) O6, O7⟩,
    fun i hi k h2 h4 => ?_⟩
  have hf : ∀ z ∈ (scatter 4032 7648).map (fun c => (c.1, 16)), 7648 + 32 * i + 8 * k + 8 ≤ z.1 ∨ z.1 + z.2 ≤ 7648 + 32 * i + 8 * k :=
    scatter_far i hi k h4 h2
  rw [hd] at M
  refine Eq.trans (Mem.readW_congr fun x hx => M _ fun z hz' => ?_) (Mem.readW_congr fun x hx => F1.mem _ fun z hz' => ?_)
  · have := hf z hz'
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    omega
  · cases List.mem_singleton.1 hz'
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    simp only
    omega

/-- `n` doublings of the state in its slot. -/
theorem dbls_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS p} {s : State} (hc : DCtx zF s) (hS : SSlot S s)
    (hb : s.gpr .rbx = BitVec.ofNat 64 n) : WP isa (dblsCode 4032 7648) s fun t => Fr zF s t ∧ DSlots (S.dbls n) t ∧
      ∀ i < 11, ∀ k, 2 ≤ k → k < 4 → word t.mem (s.gpr .rdi) (7648 + 32 * i + 8 * k) = word s.mem (s.gpr .rdi) (7648 + 32 * i + 8 * k) := by
  have hr : (8000, 576) ∈ zF := by decide
  have mz : ∀ {s t : State}, Fr [(8000, 576)] s t → Fr zF s t := fun h => h.mono (by decide)
  refine WP.seq (WP.mono (masks_ok s) fun t ⟨F1, K1, m1, b1⟩ => ?_)
  have F1 : Fr zF s t := F1.mono fun _ h => absurd h List.not_mem_nil
  have hd := F1.gpr .rdi (by decide) (by decide)
  have mv {a : EntS} {x : Fin p} (H : HdW UW 0 11 s a x) (h32 : 32 ≤ a.b) : HdW UW 0 11 t a x :=
    hdW_mv (fun j _ => by rw [pl_slot rfl (by omega), pl_slot rfl (by omega), m1, hd]) (Int.le_refl _) (Int.le_refl _) H
  refine in_all hr (hc.fr (by decide) F1) K1 (S := S) ⟨mv hS.1 (by decide), mv hS.2.1 (by decide), mv hS.2.2.1 (by decide), mv hS.2.2.2 (by decide)⟩
    fun u F2 K2 b2 D2 => ?_
  have G2 := F1.trans (mz F2)
  refine WP.seq (WP.mono (loop_ok hr hn hn' (hc.fr (by decide) G2) K2 D2 (by rw [b2, b1, hb])) fun v ⟨F3, K3, D3⟩ => ?_)
  have G3 := G2.trans (mz F3)
  refine WP.mono (out_all hr (hc.fr (by decide) G3) K3 D3) fun w ⟨F4, E, P⟩ => ⟨G3.trans F4, E, fun i hi k h2 h4 => ?_⟩
  have hv := G3.gpr .rdi (by decide) (by decide)
  rw [hv] at P
  refine (P i hi k h2 h4).trans (Mem.readW_congr fun x hx => ?_)
  have hu := F1.gpr .rdi (by decide) (by decide)
  have hu2 := F2.gpr .rdi (by decide) (by decide)
  have far : ∀ z ∈ [(8000, 576)], VG.Proof.Mont.ofs (s.gpr .rdi) (s.gpr .rdi + BitVec.ofNat 64 (7648 + 32 * i + 8 * k) + BitVec.ofNat 64 x) < z.1 ∨
      z.1 + z.2 ≤ VG.Proof.Mont.ofs (s.gpr .rdi) (s.gpr .rdi + BitVec.ofNat 64 (7648 + 32 * i + 8 * k) + BitVec.ofNat 64 x) := fun z hz' => by
    cases List.mem_singleton.1 hz'
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    simp only
    omega
  rw [F3.mem _ (by rw [hu2, hu]; exact far), F2.mem _ (by rw [hu]; exact far), m1]

end VG.Proof.Fe48.X86_64.P521Duo
