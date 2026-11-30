module

public import VerifiedGarbage.Proof.Ed448.X86_64.Window.Mask
public import VerifiedGarbage.Impl.Ed448.X86_64.Window
public import VerifiedGarbage.Proof.Ed448.Formulas
import VerifiedGarbage.Proof.X448.X86_64.Chain
import VerifiedGarbage.Proof.X448.X86_64.SqnMul
import VerifiedGarbage.Proof.X448.X86_64.AddSub
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! The projective table occupies a separate range of the existing scratch space. -/

@[expose] public section

namespace VG.Proof.Ed448.X86_64.Window

open VG VG.X86_64 VG.Impl.Ed448.X86_64 VG.Impl.Ed448.X86_64.Window VG.Proof.Ed448.X86_64
open VG.Proof.X448.X86_64 (Scr Index Env E F Keep Outside Outside2 off ofs clob copyOut_ok E_outside)
open VG.Impl.X448.X86_64 (slot copyOut W storesX)

def Frame (base : Addr) (m u : Mem) := Outside2 base 64 1584 TAB 3264 m u

structure KeepW (base : Addr) (s u : State) : Prop where
  gpr : ∀ r, r ∉ clob → u.gpr r = s.gpr r
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  mem : Frame base s.mem u.mem

theorem KeepW.refl (base : Addr) (s : State) : KeepW base s s :=
  ⟨fun _ _ => rfl, rfl, rfl, Outside2.refl _ _ _ _ _ _⟩

theorem KeepW.of_keep {base : Addr} {s u : State} (h : Keep base s u) : KeepW base s u :=
  ⟨h.gpr, h.rd, h.wr, h.mem.left _ _⟩

theorem KeepW.trans {base : Addr} {s u v : State} (h : KeepW base s u) (g : KeepW base u v) :
    KeepW base s v :=
  ⟨fun r hr => (g.gpr r hr).trans (h.gpr r hr), g.rd.trans h.rd, g.wr.trans h.wr, h.mem.trans g.mem⟩

theorem KeepW.scr {base : Addr} {s u : State} (h : KeepW base s u) (hs : Scr s base) : Scr u base :=
  ⟨(h.gpr _ (by decide)).trans hs.rdi, h.wr ▸ hs.wr, hs.nowrap⟩

theorem Bits.keepW {base : Addr} {o k : Nat} (ho : 2048 ≤ o) (hb : o + 460 ≤ TAB)
    {s u : State} (h : Bits base o k s) (f : KeepW base s u) : Bits base o k u := by
  intro t ht
  have hn : o - 1 + t < 2 ^ 64 := by simp only [TAB] at hb; omega_using [hb, ht]
  rw [f.mem _ (Or.inr (by rw [VG.Proof.X448.X86_64.ofs_off' base hn]; omega_using [ho]))
    (Or.inl (by rw [VG.Proof.X448.X86_64.ofs_off' base hn]; omega_using [ho, hb, ht]))]
  exact h t ht

def pointAt (m : Mem) (base : Addr) (o : Nat) : Spec.Ed448.Point :=
  ⟨F m base o, F m base (o + 64), F m base (o + 128)⟩

def tablePoint (m : Mem) (base : Addr) (i : Nat) : Spec.Ed448.Point :=
  pointAt m base (tabOffset i 0)

theorem pointAt_outside {base : Addr} {a n o : Nat} {m u : Mem} (h : Outside base a n m u)
    (ho : o + 184 ≤ 8192) (hs : o + 184 ≤ a ∨ a + n ≤ o) : pointAt u base o = pointAt m base o := by
  unfold pointAt F
  rw [h.fe (by omega_using [hs]) (by omega_using [ho]), h.fe (by omega_using [hs]) (by omega_using [ho]), h.fe (by omega_using [hs]) (by omega_using [ho])]

theorem tablePoint_keep {base : Addr} {s u : State} (h : Keep base s u) (i : Nat) (hi : i < 17) :
    tablePoint u.mem base i = tablePoint s.mem base i := by
  apply pointAt_outside h.mem <;> simp only [tabOffset, TAB] <;> omega_arith

/-- Store one field slot in the table, preserving all working slots. -/
theorem store_coord_ok {s : State} {base : Addr} (hs : Scr s base) {b o : Nat}
    (hx : s.gpr .rdx = BitVec.ofNat 64 b)
    (ho : TAB ≤ o) (he : b + o + 56 ≤ TAB + 3264) (j : Index) :
    WP isa (.block (Impl.X448.X86_64.loads (slot j.val) W ++ storesX .rdx o W)) s fun u =>
      KeepW base s u ∧ Outside base (b + o) 56 s.mem u.mem ∧ E u.mem base = E s.mem base ∧
      F u.mem base (b + o) = E s.mem base j ∧ u.gpr .rdx = s.gpr .rdx := by
  have hj := VG.Proof.X448.X86_64.slot_lt j
  simp only [Impl.X448.X86_64.ACC] at hj
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.X86_64.loads_ok hs (slot j.val) W (by decide) (by decide) (by simp only [W, List.length_cons, List.length_nil]; omega_using [hj]))
    fun v ⟨_, hv, kv⟩ => ?_
  refine WP.mono (VG.Proof.X448.X86_64.storesX_ok (hs.of_keeps kv (by decide)) (x := .rdx) (b := b) ((kv.1 _ (by decide)).trans hx) o W
    (by simp only [W, List.length_cons, List.length_nil, TAB] at *; omega_using [he]))
    fun u ⟨mu, ou, gu, ru, wu⟩ => ?_
  have ou' : Outside base (b + o) 56 s.mem u.mem := by rw [← kv.2.1]; exact ou
  refine ⟨⟨fun r hr => (gu r).trans (kv.1 r (fun h => hr ((show ∀ r ∈ W, r ∈ clob from by decide) r h))),
    ru.trans kv.2.2.1, wu.trans kv.2.2.2, (ou'.mono (by omega_using [ho]) he).right _ _⟩, ou', ?_, ?_,
    (gu _).trans (kv.1 _ (by decide))⟩
  · funext i
    apply E_outside ou' i
    have hi := VG.Proof.X448.X86_64.slot_lt i
    simp only [Impl.X448.X86_64.ACC] at hi
    left; simp only [TAB] at ho; omega_using [ho, hi]
  · unfold F E
    rw [show VG.Proof.X448.X86_64.fe u.mem base (b + o) = VG.Proof.X448.X86_64.fe s.mem base (slot j.val) from mu.trans hv]

/-- Store the accumulator at a public, fixed table index. -/
theorem store_ok {s : State} {base : Addr} (hs : Scr s base) (i : Nat) (hi : i < 17) :
    WP isa (.block (store i)) s fun u => KeepW base s u ∧
      Outside base (tabOffset i 0) 184 s.mem u.mem ∧ E u.mem base = E s.mem base ∧
      tablePoint u.mem base i = Proof.Ed448.pt (E s.mem base) 0 1 2 := by
  have ht : ∀ c, tabOffset i c = 192 * i + tabOffset 0 c := fun c => by simp only [tabOffset]; omega_using []
  rw [store, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.X86_64.mov32_ok s .rdx (BitVec.ofNat 32 (192 * i))) fun s0 ⟨d0, k0⟩ => ?_
  have hs0 : Scr s0 base := hs.of_keeps k0 (by decide)
  have kk0 : KeepW base s s0 := ⟨fun r hr => k0.1 r (fun h => hr (by
      simp only [List.mem_singleton] at h; subst h; decide)), k0.2.2.1, k0.2.2.2, by
    rw [k0.2.1]; exact Outside2.refl _ _ _ _ _ _⟩
  have x0 : s0.gpr .rdx = BitVec.ofNat 64 (192 * i) := by
    rw [d0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hi]
  rw [storeAt, WP.block_append_iff]
  refine WP.mono (store_coord_ok hs0 x0 (o := tabOffset 0 0) (by simp only [tabOffset]; omega_using [])
    (by simp only [tabOffset, TAB]; omega_using [hi]) 0) fun s1 ⟨k1', o1, e1, v1, x1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (store_coord_ok (k1'.scr hs0) (x1.trans x0) (o := tabOffset 0 1) (by simp only [tabOffset]; omega_using [])
    (by simp only [tabOffset, TAB]; omega_using [hi]) 1) fun s2 ⟨k2, o2, e2, v2, x2⟩ => ?_
  refine WP.mono (store_coord_ok (k2.scr (k1'.scr hs0)) (x2.trans (x1.trans x0)) (o := tabOffset 0 2)
    (by simp only [tabOffset]; omega_using [])
    (by simp only [tabOffset, TAB]; omega_using [hi]) 2) fun u ⟨ku, ou, eu, vu, _⟩ => ?_
  rw [← ht] at o1 v1 o2 v2 ou vu
  rw [k0.2.1] at o1 e1 v1
  have k1 := kk0.trans k1'
  refine ⟨(k1.trans k2).trans ku,
    ((o1.mono (by omega_using []) (by omega_using [])).trans (o2.mono (by simp only [tabOffset]; omega_using [])
      (by simp only [tabOffset]; omega_using []))).trans
      (ou.mono (by simp only [tabOffset]; omega_using []) (by simp only [tabOffset]; omega_using [])),
    eu.trans (e2.trans e1), ?_⟩
  have hx : F u.mem base (tabOffset i 0) = F s1.mem base (tabOffset i 0) := by
    unfold F
    rw [ou.fe (by simp only [tabOffset]; omega_using []) (by simp only [tabOffset, TAB]; omega_using [hi]),
      o2.fe (by simp only [tabOffset]; omega_using []) (by simp only [tabOffset, TAB]; omega_using [hi])]
  have hy : F u.mem base (tabOffset i 1) = F s2.mem base (tabOffset i 1) := by
    unfold F
    rw [ou.fe (by simp only [tabOffset]; omega_using []) (by simp only [tabOffset, TAB]; omega_using [hi])]
  change (⟨F u.mem base (tabOffset i 0), F u.mem base (tabOffset i 1),
    F u.mem base (tabOffset i 2)⟩ : Spec.Ed448.Point) = _
  rw [hx, hy, v1, v2, vu, e2, e1]; rfl

end VG.Proof.Ed448.X86_64.Window
