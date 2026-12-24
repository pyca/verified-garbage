module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Group
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Proof.Weierstrass.Tree
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
import VerifiedGarbage.Proof.Framework.KernelRfl

-- separate module: its proofs build in parallel with `P384ChainRun`'s, which `P384ChainLoop` also imports

/-!
# P-384 on x86-64 with AVX512_IFMA: a column group's code, run

`grpCode` (`Impl/Fe48/X86_64/P384Group.lean`) runs its nine checked parts (`Proof/Fe48/X86_64/P384Group.lean`) with
a choice of table entries between each two (`gSel`, `Proof/Fe48/X86_64/P384Sel.lean`): each choice puts, in lane `l`
of place 0, the entry of part `j`'s table that the masks name, signed for `y`. What a group leaves is its atoms'
values, with the choices' atoms the chosen entries (`grp_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Group

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Proof.Weierstrass (Unch)
open VG.Impl.Fe48.X86_64.P384Group VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64
open VG.Impl.Fe48.X86_64.P384Sel VG.Proof.Fe48.X86_64.P384Sel

local notation "pp" => Spec.P384.p

theorem prodsG : ProdsS parG pp 8 8 U 7 14 0 zN sqrNI mulNI := prodsC (by decide)

theorem parL_G : ParL parG := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem ne_rax {r : Reg} (h : scr r = false) : r ≠ .rax := by rintro rfl; cases h

/-! ## What a group keeps -/

/-- What a group keeps: the general registers but the scratch ones, the regions, and memory but its working slots. -/
structure GV (s₀ s : State) : Prop where
  gpr : ∀ r, scr r = false → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Unch (s₀.gpr .rdi) zG s₀.mem s.mem

theorem GV.refl (s : State) : GV s s := ⟨fun _ _ => rfl, rfl, rfl, Unch.refl _ _ _⟩

theorem GV.trans {s₀ s₁ s₂ : State} (h : GV s₀ s₁) (h' : GV s₁ s₂) : GV s₀ s₂ := by
  refine ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr, ?_⟩
  have m' := h'.mem
  rw [h.gpr _ rfl] at m'
  exact (h.mem.trans m').mono fun w hw => by
    rcases List.mem_append.1 hw with hw | hw <;> exact hw

theorem GV.of_vs {s₀ s : State} (v : VsL parG s₀ s) : GV s₀ s := ⟨v.gpr, v.rd, v.wr, v.mem⟩

/-- A byte past the working slots. -/
theorem GV.byte {s₀ s : State} (h : GV s₀ s) {d : Nat} (hd : 3296 ≤ d) (hd' : d < 2 ^ 64) :
    s.mem (s.gpr .rdi + BitVec.ofNat 64 d) = s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 d) := by
  rw [h.gpr _ rfl]
  refine h.mem _ fun w hw => Or.inr ?_
  show w.1 + w.2 ≤ (s₀.gpr .rdi + BitVec.ofNat 64 d - s₀.gpr .rdi).toNat
  rw [Mem.sub_ofNat_toNat _ hd']
  simp only [zG, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem MaskOk.of_gv {s₀ s : State} (h : GV s₀ s) {mk : Nat} {f : Nat → Nat} (hm : MaskOk s₀ mk f) (hk : 3296 ≤ mk)
    (hk' : mk + 8 < 2 ^ 64) : MaskOk s mk f := fun i hi hi' l hl => by
  rw [h.byte (by omega) (by omega)]; exact hm i hi hi' l hl

/-! ## Elements -/

section
variable {m : Nat} [NeZero m]

/-- An element in slots, in a state with the same memory and `rdi`. -/
theorem hdS_slot {s t : State} (hm : t.mem = s.mem) (hd : t.gpr .rdi = s.gpr .rdi) {a : EntS} (ha : 32 ≤ a.b)
    {x : Fin m} (h : HdS U 0 8 s a x) : HdS U 0 8 t a x := by
  have e : ∀ j, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j => by
    rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  exact ⟨fun j hj => by rw [e]; exact h.bd j hj, by simp only [e]; exact h.val⟩

/-- Every element in slots. -/
def slotsOk (K : List EntS) : Bool := K.all fun a => decide (32 ≤ a.b)

theorem holdsS_slots {s t : State} (hm : t.mem = s.mem) (hd : t.gpr .rdi = s.gpr .rdi) {K : List EntS}
    (hK : slotsOk K = true) {x : Nat → Fin m} (h : HoldsS U 0 8 s K x) : HoldsS U 0 8 t K x := fun i hi => by
  refine hdS_slot hm hd ?_ (h i hi)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.1 hK _ (List.getElem_mem hi))

/-- Where `a` is in `K`. -/
def findK (K : List EntS) (a : EntS) : Nat := K.findIdx fun b => b.b == a.b && b.k == a.k && b.hi == a.hi && b.lo == a.lo

/-- `K` has `a`, whose value is atom `t`. -/
def entAt (K : List EntS) (S : List (List Tm)) (a : EntS) (t : Nat) : Bool :=
  decide (findK K a < K.length) && (K.getD (findK K a) .zero).b == a.b && (K.getD (findK K a) .zero).k == a.k &&
    (K.getD (findK K a) .zero).hi == a.hi && (K.getD (findK K a) .zero).lo == a.lo &&
    decide (S.getD (findK K a) [] = [⟨t, 1, false⟩])

theorem entAt_ok {s : State} {K : List EntS} {S : List (List Tm)} {env : Nat → Fin m}
    (hH : HoldsS U 0 8 s K fun i => evF env (S.getD i [])) {a : EntS} {t : Nat} (h : entAt K S a t = true) :
    HdS U 0 8 s a (env t) := by
  simp only [entAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e : K.getD (findK K a) .zero = a := by
    revert h2 h3 h4 h5; generalize K.getD (findK K a) .zero = q; intro h2 h3 h4 h5
    cases q; cases a; simp_all
  have := hH _ h1
  dsimp only at this
  rwa [e, h6, evF_atom] at this

/-- Part `j` of a table of eight entries at place `p0`, atoms `a0`, `a0 + 1`, …. -/
def tblOk (K : List EntS) (S : List (List Tm)) (p0 a0 j : Nat) (hi lo : Int) : Bool :=
  (List.range 8).all fun e => entAt K S ⟨p0 + 8 * e, j, hi, lo⟩ (4 * (a0 + e) + j)

theorem tblOk_ok {s : State} {K : List EntS} {S : List (List Tm)} {env : Nat → Fin m}
    (hH : HoldsS U 0 8 s K fun i => evF env (S.getD i [])) {p0 a0 j : Nat} {hi lo : Int} (h : tblOk K S p0 a0 j hi lo = true) :
    ∀ e < 8, HdS U 0 8 s ⟨p0 + 8 * e, j, hi, lo⟩ (env (4 * (a0 + e) + j)) := fun e he =>
  entAt_ok hH (List.all_eq_true.1 h e (List.mem_range.2 he))

/-- A choice's elements and atoms, in place 0. -/
def selK (h : Int) : List EntS := [⟨0, 0, h, 0⟩, ⟨0, 1, h, 0⟩, ⟨0, 2, h, 0⟩, ⟨0, 3, h, 0⟩]

def selS (A : Nat) : List (List Tm) := [[⟨4 * A, 1, false⟩], [⟨4 * A + 1, 1, false⟩], [⟨4 * A + 2, 1, false⟩], [⟨4 * A + 3, 1, false⟩]]

theorem lt4G {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

/-- The choice's elements, then the elements kept. -/
theorem holds_sel {u : State} {h : Int} {A : Nat} {env : Nat → Fin m}
    (hl : ∀ l < 4, HdS U 0 8 u ⟨0, l, h, 0⟩ (env (4 * A + l))) {Ke : List EntS} {Se : List (List Tm)}
    (hK : HoldsS U 0 8 u Ke fun i => evF env (Se.getD i [])) :
    HoldsS U 0 8 u (selK h ++ Ke) fun i => evF env ((selS A ++ Se).getD i []) := by
  have h1 : HoldsS U 0 8 u (selK h) fun i => env (4 * A + i) := fun i hi => by
    rcases lt4G hi with rfl | rfl | rfl | rfl
    · exact hl 0 (by decide)
    · exact hl 1 (by decide)
    · exact hl 2 (by decide)
    · exact hl 3 (by decide)
  refine (h1.mk hK).congr fun i _ => ?_
  by_cases hi : i < 4
  · simp only [show (selK h).length = 4 from rfl, hi, ↓reduceIte]
    rcases lt4G hi with rfl | rfl | rfl | rfl <;> exact (evF_atom env _).symm
  · simp only [show (selK h).length = 4 from rfl, hi, ↓reduceIte]
    have hl4 : (selS A).length ≤ i := by simp only [selS, List.length_cons, List.length_nil]; omega
    rw [List.getD_eq_getElem?_getD (l := selS A ++ Se), List.getElem?_append_right hl4]
    rfl

end

/-! ## The choices -/

/-- A read of up to 32 bytes in the working space. -/
theorem winRd {s : State} (hc : Ctx parG s) {d n : Nat} (hd : d + n ≤ 8192) (hn : n ≤ 32) :
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 d) n := by
  obtain ⟨r, hr, hcn⟩ := VG.CallLay.inRegions_sub (off := d - min d 8160) (l := n)
    (hc.win (min d 8160) (show min d 8160 + 32 ≤ 8192 by omega)) (by omega) (by decide)
  refine ⟨r, List.mem_append_right _ hr, ?_⟩
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show min d 8160 + (d - min d 8160) = d by omega] at hcn

theorem rdOk {s : State} (hc : Ctx parG s) {tb j : Nat} (htb : tb + 2048 ≤ 8192) (hj : j < 4) :
    RdOk s tb j (MKF + 8 * j) :=
  ⟨fun e he r hr => winRd hc (by omega) (by decide),
    fun i hi => winRd hc (by simp only [MKF]; omega) (by decide)⟩

theorem ctx_sel {s u : State} (hc : Ctx parG s) (hg : ∀ r, r ≠ .rax → u.gpr r = s.gpr r) (hm : u.mem = s.mem)
    (hd : u.rd = s.rd) (hw : u.wr = s.wr) : Ctx parG u :=
  VG.Proof.Fe48.X86_64.ctx_of_cst (fun _ => rfl) hc (hg _ (by decide)) (hg _ (by decide)) hd hw fun _ _ => by rw [hm]

section
variable {env : Nat → Fin pp}

/-- The choice of part `j`'s `x`: lane `l` is entry `f l`. -/
theorem selX_ok {s : State} (hc : Ctx parG s) {Ke : List EntS} {Se : List (List Tm)}
    (hH : HoldsS U 0 8 s Ke fun i => evF env (Se.getD i [])) (hK : slotsOk Ke = true) {j : Nat} (hj : j < 4)
    (ht : tblOk Ke Se (32 + 4096 / 32) 3 j 1 0 = true) {f : Nat → Nat} (hm : MaskOk s (MKF + 8 * j) f)
    (hf : ∀ l < 4, f l < 8) {A : Nat} (hA : ∀ l < 4, env (4 * A + l) = env (4 * (3 + f l) + j)) :
    WP isa (.block (gSel 0 j)) s fun u => GV s u ∧ Ctx parG u ∧
      HoldsS U 0 8 u (selK 1 ++ Ke) fun i => evF env ((selS A ++ Se).getD i []) := by
  simp only [gSel, ↓reduceIte]
  refine WP.mono (sel_ok (rdOk hc (by decide) hj) hm hf) fun u hu => ?_
  refine ⟨⟨fun r hr => hu.gpr r (ne_rax hr), hu.rd, hu.wr, fun x _ => by rw [hu.mem]⟩, ctx_sel hc hu.gpr hu.mem hu.rd hu.wr, ?_⟩
  refine holds_sel (fun l hl => ?_) (holdsS_slots hu.mem (hu.gpr _ (by decide)) hK hH)
  rw [hA l hl]
  exact sel_hd (by decide) hu (x := fun e => env (4 * (3 + e) + j)) (tblOk_ok hH ht) hf hl

/-- The choice of part `j`'s `±y`: lane `l` is entry `f l`, negated where bit `l` of the mask's last byte is clear. -/
theorem selY_ok {s : State} (hc : Ctx parG s) {Ke : List EntS} {Se : List (List Tm)}
    (hH : HoldsS U 0 8 s Ke fun i => evF env (Se.getD i [])) (hK : slotsOk Ke = true) {j : Nat} (hj : j < 4)
    (ht : tblOk Ke Se (32 + 6144 / 32) 11 j 1 0 = true)
    (hb : (List.range 4).all (fun l => entAt Ke Se ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true) (hb0 : ∀ l < 4, env (4 * 1 + l) = 0)
    {f : Nat → Nat} (hm : MaskOk s (MKF + 8 * j) f) (hf : ∀ l < 4, f l < 8) {A : Nat}
    (hA : ∀ l < 4, env (4 * A + l) = if (s.mem (s.gpr .rdi + BitVec.ofNat 64 (MKF + 8 * j + 7))).getLsbD l then
      env (4 * (11 + f l) + j) else -env (4 * (11 + f l) + j)) :
    WP isa (.block (gSel 1 j)) s fun u => GV s u ∧ Ctx parG u ∧
      HoldsS U 0 8 u (selK 2 ++ Ke) fun i => evF env ((selS A ++ Se).getD i []) := by
  simp only [gSel, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (rdOk hc (by decide) hj) hm hf) fun u1 hu => ?_
  have hc1 := ctx_sel hc hu.gpr hu.mem hu.rd hu.wr
  have r1 : u1.gpr .rdi = s.gpr .rdi := hu.gpr _ (by decide)
  refine WP.mono (selSign_ok (fun r hr => winRd hc1 (by omega) (Nat.le_refl 32))
    (winRd hc1 (by simp only [MKF]; omega) (by decide))) fun u2 ⟨g2, m2, d2, w2, l2, _⟩ => ?_
  have hm2 : u2.mem = s.mem := m2.trans hu.mem
  have hg2 : ∀ r, r ≠ .rax → u2.gpr r = s.gpr r := fun r hr => (g2 r hr).trans (hu.gpr r hr)
  refine ⟨⟨fun r hr => hg2 r (ne_rax hr), d2.trans hu.rd, w2.trans hu.wr, fun x _ => by rw [hm2]⟩,
    ctx_sel hc hg2 hm2 (d2.trans hu.rd) (w2.trans hu.wr), ?_⟩
  refine holds_sel (fun l hl => ?_) (holdsS_slots hm2 (hg2 _ (by decide)) hK hH)
  have hy := sel_hd (by decide) hu (x := fun e => env (4 * (11 + e) + j)) (tblOk_ok hH ht) hf hl
  have hB : HdS U 0 8 u1 ⟨142, l, 2, -1⟩ (0 : Fin pp) := by
    have := entAt_ok hH (List.all_eq_true.1 hb l (List.mem_range.2 hl))
    rw [hb0 l hl] at this
    exact hdS_slot hu.mem r1 (show 32 ≤ 142 by decide) this
  have hs := sign_hd (U := U) (by unfold U; decide) (a := 1) (c := 1) (d := 2) (by decide) (by decide) (by decide)
    (pB := 142) (mk := MKF + 8 * j) (by decide) hl l2 hy hB
  rw [hA l hl]
  rwa [hu.mem, r1] at hs

end

/-! ## The whole group -/

/-- One part of the code, from its checks. -/
theorem chunk_okG (env : Nat → Fin pp) {Kc Kn : List EntS} {Sc Sn : List (List Tm)} {l : List BlkL}
    {ids : List Nat} {Oc : List (Nat × List Tm × List Tm)} (r : RunL parG 8 7 14 0 16 zN Kc l Kn)
    (hn : numbered (l.map BlkL.blk) ids = true) (hs : symRun Sc (l.map BlkL.blk) ids = Sn)
    (ho : oblig Sc (l.map BlkL.blk) ids = Oc)
    (hok : ∀ q ∈ Oc, env q.1 = evF env q.2.1 * evF env q.2.2) {s₀ s : State} (g : GV s₀ s) (hc : Ctx parG s)
    (hk : KOk kFix s) (hH : HoldsS U 0 8 s Kc fun i => evF env (Sc.getD i [])) :
    WP isa (seqCL sqrNI mulNI l) s fun t => GV s₀ t ∧ Ctx parG t ∧ KOk kFix t ∧
      HoldsS U 0 8 t Kn fun i => evF env (Sn.getD i []) :=
  WP.mono (run_okL parL_G (by decide) (by decide) prodsG r hc hk hH fun i _ => by
    rw [seqX_sym env (l.map BlkL.blk) Sc ids hn (by rw [ho]; exact hok), hs])
    fun _ ⟨v, c, k, H⟩ => ⟨g.trans (GV.of_vs v), c, k, H⟩

theorem genv_at {m : Nat} [NeZero m] (I : GrpIn m) (a : Nat) {l : Nat} (hl : l < 4) : gEnv I (4 * a + l) = gVal I a l := by
  unfold gEnv; rw [show (4 * a + l) / 4 = a by omega, show (4 * a + l) % 4 = l by omega]

theorem lt8G {i : Nat} (h : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem gval_tx {m : Nat} [NeZero m] (I : GrpIn m) {e : Nat} (he : e < 8) (j : Nat) : gVal I (3 + e) j = I.tx e j := by
  rcases lt8G he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gval_ty {m : Nat} [NeZero m] (I : GrpIn m) {e : Nat} (he : e < 8) (j : Nat) : gVal I (11 + e) j = I.ty e j := by
  rcases lt8G he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What the choices take: part `j`'s masks name entry `F j l` for column `l`, and its last byte the signs. -/
structure GSel (I : GrpIn pp) (s₀ : State) (F : Nat → Nat → Nat) : Prop where
  mask : ∀ j < 4, MaskOk s₀ (MKF + 8 * j) (F j)
  lt : ∀ j < 4, ∀ l < 4, F j l < 8
  sx : ∀ j < 4, ∀ l < 4, I.sx j l = I.tx (F j l) j
  sy : ∀ j < 4, ∀ l < 4, I.sy j l = if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (MKF + 8 * j + 7))).getLsbD l then
    I.ty (F j l) j else -I.ty (F j l) j

theorem gselX {I : GrpIn pp} {s₀ s : State} {F : Nat → Nat → Nat} (G : GSel I s₀ F) (g : GV s₀ s) (hc : Ctx parG s)
    {Ke : List EntS} {Se : List (List Tm)} (hH : HoldsS U 0 8 s Ke fun i => evF (gEnv I) (Se.getD i []))
    (hK : slotsOk Ke = true) {j : Nat} (hj : j < 4) (ht : tblOk Ke Se (32 + 4096 / 32) 3 j 1 0 = true) {A : Nat}
    (hA : ∀ l < 4, gVal I A l = I.sx j l) :
    WP isa (.block (gSel 0 j)) s fun u => GV s₀ u ∧ Ctx parG u ∧
      HoldsS U 0 8 u (selK 1 ++ Ke) fun i => evF (gEnv I) ((selS A ++ Se).getD i []) :=
  WP.mono (selX_ok hc hH hK hj ht (MaskOk.of_gv g (G.mask j hj) (by simp only [MKF]; omega) (by simp only [MKF]; omega))
    (G.lt j hj) fun l hl => by
      rw [genv_at I A hl, genv_at I _ hj, hA l hl, G.sx j hj l hl, gval_tx I (G.lt j hj l hl)])
    fun _ ⟨g', c', H'⟩ => ⟨g.trans g', c', H'⟩

theorem gselY {I : GrpIn pp} {s₀ s : State} {F : Nat → Nat → Nat} (G : GSel I s₀ F) (g : GV s₀ s) (hc : Ctx parG s)
    {Ke : List EntS} {Se : List (List Tm)} (hH : HoldsS U 0 8 s Ke fun i => evF (gEnv I) (Se.getD i []))
    (hK : slotsOk Ke = true) {j : Nat} (hj : j < 4) (ht : tblOk Ke Se (32 + 6144 / 32) 11 j 1 0 = true)
    (hb : (List.range 4).all (fun l => entAt Ke Se ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true) {A : Nat}
    (hA : ∀ l < 4, gVal I A l = I.sy j l) :
    WP isa (.block (gSel 1 j)) s fun u => GV s₀ u ∧ Ctx parG u ∧
      HoldsS U 0 8 u (selK 2 ++ Ke) fun i => evF (gEnv I) ((selS A ++ Se).getD i []) :=
  WP.mono (selY_ok hc hH hK hj ht hb (fun l hl => by
      rw [genv_at I 1 hl]; rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl)
    (MaskOk.of_gv g (G.mask j hj) (by simp only [MKF]; omega) (by simp only [MKF]; omega))
    (G.lt j hj) fun l hl => by
      rw [genv_at I A hl, genv_at I _ hj, hA l hl, G.sy j hj l hl, gval_ty I (G.lt j hj l hl),
        g.byte (by simp only [MKF]; omega) (by simp only [MKF]; omega)])
    fun _ ⟨g', c', H'⟩ => ⟨g.trans g', c', H'⟩

theorem gC0_eq : gC0.inlineAll = seqCL sqrNI mulNI gL0 := by kernel_rfl

theorem gC1_eq : (.seq (.block (LanesK.stAt 1664)) gC1.inlineAll : Prog isa) = seqCL sqrNI mulNI gL1 := by
  kernel_rfl

theorem gC2_eq : (.seq (.block (LanesK.stAt 1920)) gC2.inlineAll : Prog isa) = seqCL sqrNI mulNI gL2 := by
  kernel_rfl

theorem gC3_eq : (.seq (.block (LanesK.stAt 2240)) gC3.inlineAll : Prog isa) = seqCL sqrNI mulNI gL3 := by
  kernel_rfl

theorem gC4_eq : (.seq (.block (LanesK.stAt 2496)) gC4.inlineAll : Prog isa) = seqCL sqrNI mulNI gL4 := by
  kernel_rfl

theorem gC5_eq : (.seq (.block (LanesK.stAt 384)) gC5.inlineAll : Prog isa) = seqCL sqrNI mulNI gL5 := by
  kernel_rfl

theorem gC6_eq : gC6.inlineAll = seqCL sqrNI mulNI gL6 := by kernel_rfl

theorem gC7_eq : (.seq (.block (LanesK.stAt 384)) gC7.inlineAll : Prog isa) = seqCL sqrNI mulNI gL7 := by
  kernel_rfl

theorem gC8_eq : gC8.inlineAll = seqCL sqrNI mulNI gL8 := by kernel_rfl

deriving instance DecidableEq for EntS

theorem gK1_eq : selK 1 ++ gKe0 = gK1 := by decide +kernel

theorem gS1_eq : selS 24 ++ gSe0 = gS1 := by decide +kernel

theorem gKe0_slots : slotsOk gKe0 = true := by decide +kernel

theorem gKe0_tbl : tblOk gKe0 gSe0 (32 + 4096 / 32) 3 0 1 0 = true := by decide +kernel

theorem gK2_eq : selK 1 ++ gKe1 = gK2 := by decide +kernel

theorem gS2_eq : selS 25 ++ gSe1 = gS2 := by decide +kernel

theorem gKe1_slots : slotsOk gKe1 = true := by decide +kernel

theorem gKe1_tbl : tblOk gKe1 gSe1 (32 + 4096 / 32) 3 1 1 0 = true := by decide +kernel

theorem gK3_eq : selK 1 ++ gKe2 = gK3 := by decide +kernel

theorem gS3_eq : selS 26 ++ gSe2 = gS3 := by decide +kernel

theorem gKe2_slots : slotsOk gKe2 = true := by decide +kernel

theorem gKe2_tbl : tblOk gKe2 gSe2 (32 + 4096 / 32) 3 2 1 0 = true := by decide +kernel

theorem gK4_eq : selK 1 ++ gKe3 = gK4 := by decide +kernel

theorem gS4_eq : selS 27 ++ gSe3 = gS4 := by decide +kernel

theorem gKe3_slots : slotsOk gKe3 = true := by decide +kernel

theorem gKe3_tbl : tblOk gKe3 gSe3 (32 + 4096 / 32) 3 3 1 0 = true := by decide +kernel

theorem gK5_eq : selK 2 ++ gKe4 = gK5 := by decide +kernel

theorem gS5_eq : selS 33 ++ gSe4 = gS5 := by decide +kernel

theorem gKe4_slots : slotsOk gKe4 = true := by decide +kernel

theorem gKe4_tbl : tblOk gKe4 gSe4 (32 + 6144 / 32) 11 0 1 0 = true := by decide +kernel

theorem gKe4_b : (List.range 4).all (fun l => entAt gKe4 gSe4 ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true := by
  decide +kernel

theorem gK6_eq : selK 2 ++ gKe5 = gK6 := by decide +kernel

theorem gS6_eq : selS 34 ++ gSe5 = gS6 := by decide +kernel

theorem gKe5_slots : slotsOk gKe5 = true := by decide +kernel

theorem gKe5_tbl : tblOk gKe5 gSe5 (32 + 6144 / 32) 11 1 1 0 = true := by decide +kernel

theorem gKe5_b : (List.range 4).all (fun l => entAt gKe5 gSe5 ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true := by
  decide +kernel

theorem gK7_eq : selK 2 ++ gKe6 = gK7 := by decide +kernel

theorem gS7_eq : selS 39 ++ gSe6 = gS7 := by decide +kernel

theorem gKe6_slots : slotsOk gKe6 = true := by decide +kernel

theorem gKe6_tbl : tblOk gKe6 gSe6 (32 + 6144 / 32) 11 2 1 0 = true := by decide +kernel

theorem gKe6_b : (List.range 4).all (fun l => entAt gKe6 gSe6 ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true := by
  decide +kernel

theorem gK8_eq : selK 2 ++ gKe7 = gK8 := by decide +kernel

theorem gS8_eq : selS 40 ++ gSe7 = gS8 := by decide +kernel

theorem gKe7_slots : slotsOk gKe7 = true := by decide +kernel

theorem gKe7_tbl : tblOk gKe7 gSe7 (32 + 6144 / 32) 11 3 1 0 = true := by decide +kernel

theorem gKe7_b : (List.range 4).all (fun l => entAt gKe7 gSe7 ⟨142, l, 2, -1⟩ (4 * 1 + l)) = true := by
  decide +kernel

/-- A group's code: from the tables, the scale and the chain's slot to the sum of four columns' chosen entries. -/
theorem grp_ok (I : GrpIn pp) {s₀ : State} {F : Nat → Nat → Nat} (G : GSel I s₀ F) (hc : Ctx parG s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ gK0 fun i => evF (gEnv I) (gS0.getD i [])) :
    WP isa grpCode.inlineAll s₀ fun s => GV s₀ s ∧ Ctx parG s ∧ KOk kFix s ∧
      HoldsS U 0 8 s gKe8 fun i => evF (gEnv I) (gSe8.getD i []) := by
  show WP isa (.seq gC0.inlineAll <| .seq (selSt 0 0 1664) <| .seq gC1.inlineAll <| .seq (selSt 0 1 1920) <|
    .seq gC2.inlineAll <| .seq (selSt 0 2 2240) <| .seq gC3.inlineAll <| .seq (selSt 0 3 2496) <|
    .seq gC4.inlineAll <| .seq (selSt 1 0 384) <| .seq gC5.inlineAll <| .seq (.block (gSel 1 1)) <|
    .seq gC6.inlineAll <| .seq (selSt 1 2 384) <| .seq gC7.inlineAll <| .seq (.block (gSel 1 3)) <|
    gC8.inlineAll) s₀ _
  rw [gC0_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run0 grp_num0 grp_sym0 grp_obl0 (grp_ok0 I) (GV.refl s₀) hc hk hH)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselX G g c H gKe0_slots (by decide) gKe0_tbl (A := 24)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK1_eq, gS1_eq] at H
  refine WP.seq_assoc ?_
  rw [gC1_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run1 grp_num1 grp_sym1 grp_obl1 (grp_ok1 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselX G g c H gKe1_slots (by decide) gKe1_tbl (A := 25)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK2_eq, gS2_eq] at H
  refine WP.seq_assoc ?_
  rw [gC2_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run2 grp_num2 grp_sym2 grp_obl2 (grp_ok2 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselX G g c H gKe2_slots (by decide) gKe2_tbl (A := 26)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK3_eq, gS3_eq] at H
  refine WP.seq_assoc ?_
  rw [gC3_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run3 grp_num3 grp_sym3 grp_obl3 (grp_ok3 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselX G g c H gKe3_slots (by decide) gKe3_tbl (A := 27)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK4_eq, gS4_eq] at H
  refine WP.seq_assoc ?_
  rw [gC4_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run4 grp_num4 grp_sym4 grp_obl4 (grp_ok4 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselY G g c H gKe4_slots (by decide) gKe4_tbl gKe4_b (A := 33)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK5_eq, gS5_eq] at H
  refine WP.seq_assoc ?_
  rw [gC5_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run5 grp_num5 grp_sym5 grp_obl5 (grp_ok5 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselY G g c H gKe5_slots (by decide) gKe5_tbl gKe5_b (A := 34)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK6_eq, gS6_eq] at H
  rw [gC6_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run6 grp_num6 grp_sym6 grp_obl6 (grp_ok6 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.of_seq_assoc ?_
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselY G g c H gKe6_slots (by decide) gKe6_tbl gKe6_b (A := 39)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK7_eq, gS7_eq] at H
  refine WP.seq_assoc ?_
  rw [gC7_eq]
  refine WP.seq (WP.mono (chunk_okG (gEnv I) grp_run7 grp_num7 grp_sym7 grp_obl7 (grp_ok7 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.seq (WP.mono (WP.kOkSel (by decide) k (gselY G g c H gKe7_slots (by decide) gKe7_tbl gKe7_b (A := 40)
    (fun l hl => by rcases lt4G hl with rfl | rfl | rfl | rfl <;> rfl))) fun s ⟨⟨g, c, H⟩, k⟩ => ?_)
  rw [gK8_eq, gS8_eq] at H
  rw [gC8_eq]
  exact chunk_okG (gEnv I) grp_run8 grp_num8 grp_sym8 grp_obl8 (grp_ok8 I) g c k H

/-! ## A column's sum -/

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

/-- `Scl` at a scale written another way. -/
theorem Scl.of_eqF {x n F G : Fe C} {Q : Point C} (h : Scl C x n F Q) (e : F = G) : Scl C x n G Q := e ▸ h

/-- A point at minus the scale is the reflection. -/
theorem Scl.neg {x n G : Fe C} {Q : Point C} (h : Scl C x n G (negPt Q)) : Scl C x n (-G) Q := by
  obtain ⟨hG, a, b, e, hx, hn⟩ := h
  cases Q with
  | infinity => cases e
  | affine x' y' =>
    simp only [negPt, Point.affine.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun h0 => hG (by grind), x', y', rfl, by rw [hx]; grind, by rw [hn]; grind⟩

/-- A pair's chord at the scale `F` from the leaves at `u`: minus their sum at `F = u q`, `q` the product of both
pairs' differences of `x`, `l` the other pair's. -/
theorem chord1_scl (hC : Law C) {xa ya xb yb u q l : Fe C} (hx : xa ≠ xb) (hq : u * q ≠ 0)
    (hl : (xb * (u * u) - xa * (u * u)) * l = q) :
    Scl C (chordF (xa * (u * u)) (ya * (u * u * u)) (xb * (u * u)) (yb * (u * u * u)) l (q * q) (q * q * q)).1
      (chordF (xa * (u * u)) (ya * (u * u * u)) (xb * (u * u)) (yb * (u * u * u)) l (q * q) (q * q * q)).2 (u * q)
      (negPt (Spec.Weierstrass.add (.affine xa ya) (.affine xb yb))) := by
  have h := chordF_scl hC (ya := ya) (yb := yb) (μ := 1) (F := u) (G := u * q) (l := l) (q2 := q * q) (q3 := q * q * q) hx hq
    (by grind) (by grind) (by rw [← hl]; grind)
  have e1 : ∀ y : Fe C, 1 * y * (u * u * u) = y * (u * u * u) := fun y => by grind
  rwa [e1, e1] at h

/-- The chord of two pairs' sums, at the scale `F`, gives their sum at `2 (Xb - Xa) F`. -/
theorem chord2_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {Xa Na Xb Nb F : Fe C} {P0 P1 : Point C}
    (hA : Scl C Xa Na F (negPt P0)) (hB : Scl C Xb Nb F (negPt P1)) (hx : afx P0 ≠ afx P1) :
    Scl C (chordF Xa Na Xb Nb 1 (4 * ((Xb - Xa) * (Xb - Xa))) (4 * ((Xb - Xa) * (Xb - Xa)) * (Xb - Xa))).1
      (chordF Xa Na Xb Nb 1 (4 * ((Xb - Xa) * (Xb - Xa))) (4 * ((Xb - Xa) * (Xb - Xa)) * (Xb - Xa))).2
      (2 * (Xb - Xa) * F) (Spec.Weierstrass.add P0 P1) := by
  obtain ⟨hF, a0, b0, e0, hXa, hNa⟩ := hA
  obtain ⟨_, a1, b1, e1, hXb, hNb⟩ := hB
  have p0 : P0 = .affine a0 (-b0) := by
    cases P0 with
    | infinity => cases e0
    | affine x y => simp only [negPt, Point.affine.injEq] at e0; obtain ⟨rfl, rfl⟩ := e0; congr; grind
  have p1 : P1 = .affine a1 (-b1) := by
    cases P1 with
    | infinity => cases e1
    | affine x y => simp only [negPt, Point.affine.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1; congr; grind
  subst p0 p1
  have hx' : a0 ≠ a1 := hx
  have hd : a1 - a0 ≠ 0 := fun h0 => hx' (by grind)
  have hh : a1 * (F * F) - a0 * (F * F) ≠ 0 := by
    have := hC.mul_ne_zero hd (hC.mul_ne_zero hF hF)
    intro h0; exact this (by grind)
  have hG : -(2 * (a1 * (F * F) - a0 * (F * F)) * F) ≠ 0 := by
    have := hC.mul_ne_zero (hC.mul_ne_zero h2 hh) hF
    intro h0; exact this (by grind)
  have na : ∀ b : Fe C, 2 * b * (F * F * F) = -2 * -b * (F * F * F) := fun b => by grind
  rw [hXa, hNa, hXb, hNb, na b0, na b1]
  have h := chordF_scl hC (xa := a0) (ya := -b0) (xb := a1) (yb := -b1) (μ := -2) (F := F) (l := 1)
    (G := -(2 * (a1 * (F * F) - a0 * (F * F)) * F)) (q2 := 4 * ((a1 * (F * F) - a0 * (F * F)) * (a1 * (F * F) - a0 * (F * F))))
    (q3 := 4 * ((a1 * (F * F) - a0 * (F * F)) * (a1 * (F * F) - a0 * (F * F))) * (a1 * (F * F) - a0 * (F * F)))
    hx' hG (by grind) (by grind) (by grind)
  exact Scl.of_eqF (Scl.neg h) (by grind)

/-- A column: four leaves at the scale `u`, two chords at `u q` and the chord of their sums, which is the sum of
the four at `Z`. -/
theorem col_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {x0 x1 x2 x3 y0 y1 y2 y3 u q Xa Na Xb Nb Xc Nc Z : Fe C}
    (hu : u ≠ 0) (h01 : x0 ≠ x1) (h23 : x2 ≠ x3)
    (hS : afx (Spec.Weierstrass.add (.affine x0 y0) (.affine x1 y1)) ≠ afx (Spec.Weierstrass.add (.affine x2 y2) (.affine x3 y3)))
    (hq : q = (x1 * (u * u) - x0 * (u * u)) * (x3 * (u * u) - x2 * (u * u)))
    (ha : chordF (x0 * (u * u)) (y0 * (u * u * u)) (x1 * (u * u)) (y1 * (u * u * u)) (x3 * (u * u) - x2 * (u * u))
      (q * q) (q * q * q) = (Xa, Na))
    (hb : chordF (x2 * (u * u)) (y2 * (u * u * u)) (x3 * (u * u)) (y3 * (u * u * u)) (x1 * (u * u) - x0 * (u * u))
      (q * q) (q * q * q) = (Xb, Nb))
    (hc : chordF Xa Na Xb Nb 1 (4 * ((Xb - Xa) * (Xb - Xa))) (4 * ((Xb - Xa) * (Xb - Xa)) * (Xb - Xa)) = (Xc, Nc))
    (hz : Z = 2 * ((Xb - Xa) * q) * u) :
    Scl C Xc Nc Z (Spec.Weierstrass.add (Spec.Weierstrass.add (.affine x0 y0) (.affine x1 y1))
      (Spec.Weierstrass.add (.affine x2 y2) (.affine x3 y3))) := by
  have d01 : x1 - x0 ≠ 0 := fun h0 => h01 (by grind)
  have d23 : x3 - x2 ≠ 0 := fun h0 => h23 (by grind)
  have huq : u * q ≠ 0 := by
    have := hC.mul_ne_zero hu (hC.mul_ne_zero (hC.mul_ne_zero d01 (hC.mul_ne_zero hu hu))
      (hC.mul_ne_zero d23 (hC.mul_ne_zero hu hu)))
    rw [hq]; intro h0; exact this (by grind)
  have A := chord1_scl hC h01 huq (ya := y0) (yb := y1) (l := x3 * (u * u) - x2 * (u * u)) (by rw [hq])
  have B := chord1_scl hC h23 huq (ya := y2) (yb := y3) (l := x1 * (u * u) - x0 * (u * u)) (by rw [hq]; grind)
  rw [ha] at A; rw [hb] at B
  have Cc := chord2_scl hC h2 A B hS
  rw [hc] at Cc
  exact Scl.of_eqF Cc (by rw [hz]; grind)

end

/-! ## A group's columns are sums of four points -/

theorem ofn1G {m : Nat} [NeZero m] : Fin.ofNat m 1 = 1 := rfl

theorem gSe8_out : ∀ l < 4, gSe8.getD (73 + l) [] = [⟨4 * 48 + l, 1, false⟩, ⟨4 * 47 + l, 1, true⟩, ⟨4 * 1 + l, 1, false⟩] ∧
    gSe8.getD (77 + l) [] = [⟨4 * 49 + l, 1, false⟩, ⟨4 * 50 + l, 1, false⟩] ∧
    gSe8.getD (81 + l) [] = [⟨4 * 52 + l, 1, false⟩] := by decide +kernel

/-- What the group leaves past its inputs: `X`, `N` and the scale of each column. -/
theorem grp_out {m : Nat} [NeZero m] (I : GrpIn m) {l : Nat} (hl : l < 4) :
    evF (gEnv I) (gSe8.getD (73 + l) []) = gL_Xc I l ∧ evF (gEnv I) (gSe8.getD (77 + l) []) = gL_Nc I l ∧
      evF (gEnv I) (gSe8.getD (81 + l) []) = gP_Z I l := by
  obtain ⟨e1, e2, e3⟩ := gSe8_out l hl
  have v47 : gVal I 47 l = gP_w2 I l := rfl
  have v48 : gVal I 48 l = gP_X2p I l := rfl
  have v49 : gVal I 49 l = gP_sNc I l := rfl
  have v50 : gVal I 50 l = gP_Nac I l := rfl
  have v52 : gVal I 52 l = gP_Z I l := rfl
  have v1 : gVal I 1 l = 0 := rfl
  simp only [e1, e2, e3, evF, Bool.cond_true, Bool.cond_false, genv_at I _ hl, v47, v48, v49, v50, v52, v1, gL_Xc, gL_Nc, ofn1G]
  refine ⟨?_, ?_, ?_⟩ <;> grind

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

theorem ofn2G {m : Nat} [NeZero m] : Fin.ofNat m 2 = 2 := rfl
theorem ofn3G {m : Nat} [NeZero m] : Fin.ofNat m 3 = 3 := rfl
theorem ofn4G {m : Nat} [NeZero m] : Fin.ofNat m 4 = 4 := rfl

/-- Column `l`: its four chosen entries are the points `(x j, y j)` at the scale `u`; what the group leaves is their
sum at the scale it leaves, where the pairs and the pairs' sums have distinct abscissas. -/
theorem grp_col (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (I : GrpIn C.p) {l : Nat} (hl : l < 4) {x y : Nat → Fe C}
    (hX : ∀ j < 4, I.sx j l = x j * (I.u 0 * I.u 0)) (hY : ∀ j < 4, I.sy j l = y j * (I.u 0 * I.u 0 * I.u 0))
    (hu : I.u 0 ≠ 0) (h01 : x 0 ≠ x 1) (h23 : x 2 ≠ x 3)
    (hS : afx (Spec.Weierstrass.add (.affine (x 0) (y 0)) (.affine (x 1) (y 1))) ≠
      afx (Spec.Weierstrass.add (.affine (x 2) (y 2)) (.affine (x 3) (y 3)))) :
    Scl C (evF (gEnv I) (gSe8.getD (73 + l) [])) (evF (gEnv I) (gSe8.getD (77 + l) []))
      (evF (gEnv I) (gSe8.getD (81 + l) []))
      (Spec.Weierstrass.add (Spec.Weierstrass.add (.affine (x 0) (y 0)) (.affine (x 1) (y 1)))
        (Spec.Weierstrass.add (.affine (x 2) (y 2)) (.affine (x 3) (y 3)))) := by
  obtain ⟨o1, o2, o3⟩ := grp_out I hl
  rw [o1, o2, o3]
  refine col_scl hC h2 hu h01 h23 hS (q := gP_q I l) (Xa := gL_Xa I l) (Na := gL_Na I l) (Xb := gL_Xb I l)
    (Nb := gL_Nb I l) ?_ ?_ ?_ ?_ ?_
  · rw [← hX 0 (by decide), ← hX 1 (by decide), ← hX 2 (by decide), ← hX 3 (by decide)]; rfl
  · rw [← hX 0 (by decide), ← hX 1 (by decide), ← hX 3 (by decide), ← hX 2 (by decide), ← hY 0 (by decide),
      ← hY 1 (by decide)]
    simp only [chordF, gL_Xa, gP_X0p, gP_s0, gP_w0, gL_sA, gL_hB, gP_q2, gL_Na, gP_sN0, gP_Na0, gL_nA, gP_q3,
      ofn2G, ofn3G, Prod.mk.injEq]
    constructor <;> grind
  · rw [← hX 0 (by decide), ← hX 1 (by decide), ← hX 3 (by decide), ← hX 2 (by decide), ← hY 2 (by decide),
      ← hY 3 (by decide)]
    simp only [chordF, gL_Xb, gP_X1p, gP_s1, gP_w1, gL_sB, gL_hA, gP_q2, gL_Nb, gP_sN1, gP_Na1, gL_nB, gP_q3,
      ofn2G, ofn3G, Prod.mk.injEq]
    constructor <;> grind
  · simp only [chordF, gL_Xc, gP_X2p, gP_w2, gP_r2, gL_Nc, gP_sNc, gP_Nac, gP_r3, gL_h2, ofn2G, ofn3G, ofn4G,
      Prod.mk.injEq]
    constructor <;> grind
  · simp only [gP_Z, gP_zq, gL_h2, ofn2G]

end

end VG.Proof.Fe48.X86_64.P384Group
