module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Seg
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

-- separate module: the eight-lane comb's proof is a chain of modules (`P521Comb8Seg`, `Front`, `Mid`, `Out`, `Run`), so that a change rebuilds only the modules after it

/-!
# The P-521 comb of eight lanes: its front

The constants, each half's copies of them (`init8_ok`), and leaves 0 to 8 (`front8_ok`): leaf `q` at `leafD q`, with
digits `4 q` and `44 + 4 q` on.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Fe48.X86_64.Halves (At Fr hview hmem hs)
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Proof.Fe48.X86_64.P521.HComb (LeafAt kwN cwN HEnt HTab Far24 HTab.next24 init_ok iW)
open VG.Impl.Fe48.X86_64.P521.HComb (c0)
open VG.Impl.Fe48.X86_64.P521Comb8 (mv toHalves CS4 KT4 leaves)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

section Init
variable {base : Addr}

/-- The copies `toHalves n a v` makes. -/
def cpH (n a v : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => [(a + 32 * j, 2 * v + 64 * j), (a + 32 * j, 2 * v + 64 * j + 32)]

theorem toHalves_eq (n a v : Nat) : toHalves n a v = (cpH n a v).flatMap fun x => mv x.1 x.2 := by
  simp only [toHalves, cpH, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem cpH_mem {n a v j h : Nat} (hj : j < n) (hh : h < 2) : (a + 32 * j, 2 * v + 64 * j + 32 * h) ∈ cpH n a v := by
  simp only [cpH, List.mem_flatMap, List.mem_range]
  refine ⟨j, hj, ?_⟩
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> simp

/-- Each half's view of copies of `4 n` words from `a`. -/
theorem view_cp {m m0 : Mem} {n a v : Nat} (hv : v % 32 = 0) (hn : v + 32 * n ≤ W8)
    (hc : ∀ j < n, ∀ h < 2, ∀ k < 4, word m base (2 * v + 64 * j + 32 * h + 8 * k) = word m0 base (a + 32 * j + 8 * k)) :
    ∀ h < 2, ∀ i < 4 * n, word (hmem base W8 h m) base (v + 8 * i) = word m0 base (a + 8 * i) := fun h hh i hi => by
  rw [hmem_word (by omega) (by omega) (by decide)]
  have e : hs h (v + 8 * i) = 2 * v + 64 * (i / 4) + 32 * h + 8 * (i % 4) := by unfold hs; omega
  rw [e, hc (i / 4) (by omega) h hh (i % 4) (by omega), show a + 32 * (i / 4) + 8 * (i % 4) = a + 8 * i by omega]

/-- What the copies write. -/
def cpW : List (Nat × Nat) := [(7808, 1664)]

def cpAll : List (Nat × Nat) := cpH 11 CS4 P521Half.CS ++ cpH 15 KT4 P521Half.KT

theorem cpAll_ok : (∀ x ∈ cpAll, x.1 + 32 ≤ 24576 ∧ x.2 + 32 ≤ 24576) ∧
    cpAll.Pairwise (fun x y => (x.2 + 32 ≤ y.2 ∨ y.2 + 32 ≤ x.2) ∧ (x.2 + 32 ≤ y.1 ∨ y.1 + 32 ≤ x.2)) ∧
    (∀ x ∈ cpAll, x.1 + 32 ≤ 7808 ∨ 9472 ≤ x.1) ∧ ∀ w ∈ cpAll.map (fun x => (x.2, 32)), ∃ w' ∈ cpW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  decide +kernel

theorem movs8_ok (s : State) (D n : Nat) (i1 : (BitVec.ofNat 32 D).signExtend 64 = BitVec.ofNat 64 D) :
    WP isa (.block [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 D)), .mov32 .r13 (.imm (BitVec.ofNat 32 n))]) s
      fun t => (t.gpr .r15 = s.gpr .rdi + BitVec.ofNat 64 D ∧ t.gpr .r13 = (BitVec.ofNat 32 n).setWidth 64 ∧ t.mem = s.mem) ∧
        KeepRegs [.r15, .r13] s t := by
  refine wpk _ ?_ rfl
  xrun [i1]

theorem init8_ok {s : State} (hs : Scr s base 8192) (hS : Scr s base 24576) :
    WP isa (.block P521Comb8.init) s fun t => CR base t ∧ t.gpr .rbx = 0 ∧ t.gpr .r15 = off base 3328 ∧
      t.gpr .r13 = BitVec.ofNat 64 2 ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx, .r15, .r13] s t ∧
      Unch base (iW ++ [(CS4, 352), (KT4, 480)] ++ cpW) s.mem t.mem ∧
      wordsVal t.mem base 3024 10 = wordsVal s.mem base 2296 9 + c0 ∧
      (∀ x ∈ cpAll, ∀ k < 4, word t.mem base (x.2 + 8 * k) = word t.mem base (x.1 + 8 * k)) ∧
      (∀ j < 44, word t.mem base (CS4 + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) ∧
      (∀ j < 60, word t.mem base (KT4 + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) := by
  have nw := hS.nowrap
  unfold P521Comb8.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (init_ok hs) fun a ⟨ca, _, ba, ka, ua, va⟩ => ?_
  rw [WP.block_append_iff, setConst_eq]
  refine WP.mono (constSteps_ok (hs.of_keepRegs ka (by decide)) 44 (by decide)) fun b ⟨⟨wb, _⟩, kb, Ob⟩ => ?_
  rw [WP.block_append_iff, setConst_eq]
  refine WP.mono (constSteps_ok ((hS.of_keepRegs ka (by decide)).of_keepRegs kb (by decide)) 60 (by decide))
    fun c ⟨⟨wc, _⟩, kc, Oc⟩ => ?_
  rw [toHalves_eq, toHalves_eq, ← List.append_assoc, ← List.flatMap_append, WP.block_append_iff]
  have Sc : Scr c base 24576 := ((hS.of_keepRegs ka (by decide)).of_keepRegs kb (by decide)).of_keepRegs kc (by decide)
  obtain ⟨o1, o3, o5, o4⟩ := cpAll_ok
  refine WP.mono (mvs_ok cpAll c Sc o1 o3) fun e ⟨⟨eg, erd, ewr, _, _⟩, Ue, We⟩ => ?_
  have ke : KeepRegs [] c e := ⟨fun r _ => by rw [eg], erd, ewr⟩
  have Uce : Unch base cpW c.mem e.mem := Ue.cover o4
  refine WP.mono (movs8_ok e (2 * 1664) 2 (by decide)) fun d ⟨⟨d15, d13, dm⟩, kd⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx, .r15, .r13] s d :=
    ((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (ke.mono (by decide))).trans
      (kd.mono (by decide))
  have Ubc : Unch base [(CS4, 352), (KT4, 480)] a.mem c.mem := by
    exact Ob.unch.trans Oc.unch |>.mono fun w hw => by
      simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl <;> simp
  have Ucd : Unch base cpW c.mem d.mem := by rw [dm]; exact Uce
  have hcw : ∀ j < 44, word c.mem base (CS4 + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j)) := fun j hj => by
    have hw0 : ∀ w ∈ [(KT4, 8 * 60)], CS4 + 8 * j + 8 ≤ w.1 ∨ w.1 + w.2 ≤ CS4 + 8 * j := by
      intro w hw; simp only [List.mem_singleton] at hw; subst hw; unfold CS4 KT4 P521C6.SC P521Tree.KT; omega
    rw [Oc.unch.word hw0 (by unfold CS4 P521C6.SC; omega)]
    exact wb j hj
  have hcd : ∀ {o : Nat}, o + 8 ≤ 7808 ∨ 9472 ≤ o → o + 8 ≤ 24576 → word d.mem base o = word c.mem base o :=
    fun {o} ho ho' => Ucd.word (fun w hw => by simp only [cpW, List.mem_singleton] at hw; subst hw; dsimp only; omega)
      (by omega)
  refine ⟨?_, ?_, ?_, ?_, K, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact ca.next (rs := [.rax, .r15, .r13]) ((((kb.mono (by decide)).trans (kc.mono (by decide))).trans
      (ke.mono (by decide))).trans (kd.mono (by decide))) (by decide) (Ubc.trans Ucd) (by decide)
  · rw [kd.gpr _ (by decide), ke.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide), ba]
  · rw [d15, ke.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide), hs.rdi]
  · rw [d13]; rfl
  · exact (ua.trans Ubc).trans Ucd
  · rw [(Ubc.trans Ucd).wordsVal (by decide) (by have := hs.nowrap; omega)]; exact va
  · intro x hx k hk
    have := o1 x hx
    have := o5 x hx
    rw [dm, We x hx k hk, ← dm, hcd (by omega) (by omega)]
  · rw [hcd (by unfold CS4 P521C6.SC; omega) (by unfold CS4 P521C6.SC; omega)]; exact hcw j hj
  · rw [hcd (by unfold KT4 P521Tree.KT; omega) (by unfold KT4 P521Tree.KT; omega)]; exact wc j hj

end Init

/-! ## Leaves 0 to 8 -/

section Front
variable {base T : Addr}

/-- Where leaf `q` is. -/
def leafD (q : Nat) : Nat := if q < 2 then 3328 + 1408 * q else 11136 + 1408 * (q - 2)

/-- What the front writes. -/
def frW8 : List (Nat × Nat) := [(2560, 272), (2880, 144), (3024, 80), (3104, 88), (3328, 21248)]

theorem cp_view {m mt : Mem} (hU : Unch base (eW ++ [(3328, 1408 * 2)] ++ (eW ++ [(11136, 1408 * 7)])) mt m)
    (hcp : ∀ x ∈ cpAll, ∀ k < 4, word mt base (x.2 + 8 * k) = word mt base (x.1 + 8 * k))
    (hcw : ∀ j < 44, word mt base (CS4 + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j)))
    (hkw : ∀ j < 60, word mt base (KT4 + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) :
    (∀ h < 2, ∀ j < 44, word (hmem base W8 h m) base (P521Half.CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) ∧
    (∀ h < 2, ∀ j < 60, word (hmem base W8 h m) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) := by
  have hd : ∀ {o : Nat}, 7808 ≤ o → o + 8 ≤ 9472 → word m base o = word mt base o := fun {o} h1 h2 =>
    hU.word (fun w hw => by
      simp only [eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ((rfl | rfl) | rfl) | ((rfl | rfl) | rfl) <;> (dsimp only; omega)) (by omega)
  refine ⟨fun h hh j hj => ?_, fun h hh j hj => ?_⟩
  · refine (view_cp (m0 := mt) (n := 11) (a := CS4) (by decide) (by decide) (fun j hj h hh k hk => ?_) h hh j hj).trans
      (hcw j hj)
    have hx := hcp _ (List.mem_append_left _ (cpH_mem hj hh)) k hk
    rw [hd (by unfold P521Half.CS; omega) (by unfold P521Half.CS; omega)]
    exact hx
  · refine (view_cp (m0 := mt) (n := 15) (a := KT4) (by decide) (by decide) (fun j hj h hh k hk => ?_) h hh j hj).trans
      (hkw j hj)
    have hx := hcp _ (List.mem_append_right _ (cpH_mem hj hh)) k hk
    rw [hd (by unfold P521Half.KT; omega) (by unfold P521Half.KT; omega)]
    exact hx

theorem front8_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hs : Scr s base 8192) (hS : Scr s base 24576)
    (hF : Far24 base T 202752) (hT : HTab base T xy s) {B : Nat} (hB : wordsVal s.mem base 2296 9 + c0 = B) :
    WP isa (.seq (.block P521Comb8.init) (.seq leaves.inlineAll (.seq (.block P521Comb8.mid) leaves.inlineAll))) s
      fun d => CR base d ∧ HEnt base T xy B d ∧ Scr d base 24576 ∧ d.gpr .rbx = BitVec.ofNat 64 36 ∧
      (∀ q < 9, LeafAt8 xy B base d.mem (leafD q) (4 * q)) ∧
      (∀ h < 2, ∀ j < 44, word (hmem base W8 h d.mem) base (P521Half.CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) ∧
      (∀ h < 2, ∀ j < 60, word (hmem base W8 h d.mem) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) ∧
      KeepRegs (.rbx :: .r15 :: .r13 :: .r10 :: eR) s d ∧ Unch base frW8 s.mem d.mem ∧ d.syms = s.syms := by
  have nw := hS.nowrap
  refine WP.seq (WP.mono_syms (init8_ok hs hS) fun a ⟨ca, ab, a15, a13, ka, Ua, va, cpa, csa, kta⟩ sa => ?_)
  have hta : HEnt base T xy B a :=
    ⟨HTab.next24 hT hF ka Ua (by decide) sa, by rw [va, hB]⟩
  have Sa : Scr a base 24576 := hS.of_keepRegs ka (by decide)
  have I0 : LoopI8 (base := base) (T := T) xy B 0 3328 2 a 0 a :=
    ⟨ca, hta, Sa, by rw [ab]; rfl, by rw [a15], by rw [a13], ⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
      Unch.refl _ _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  refine WP.seq (WP.mono (leaves_ok hF (by decide) (by decide) (fun q hq => by
    unfold LeafOk; omega) I0) fun b hb => ?_)
  refine WP.seq (WP.mono_syms (movs8_ok b (2 * 5568) 7 (by decide)) fun c ⟨⟨c15, c13, cm⟩, kc⟩ sc => ?_)
  have hc15 : c.gpr .r15 = off base (11136 + 1408 * 0) := by rw [c15, hb.scr.rdi]
  have I1 : LoopI8 (base := base) (T := T) xy B 8 11136 7 c 0 c :=
    ⟨hb.cr.next kc (by decide) (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw),
      ⟨HTab.next24 hb.ent.tab hF kc (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw) sc,
        by rw [cm]; exact hb.ent.dg⟩,
      hb.scr.of_keepRegs kc (by decide), by rw [kc.gpr _ (by decide), hb.rbx], hc15, by rw [c13]; rfl,
      ⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  refine WP.mono (leaves_ok hF (by decide) (by decide) (fun q hq => by unfold LeafOk; omega) I1) fun d hd => ?_
  have Ubd : Unch base (eW ++ [(11136, 1408 * 7)]) b.mem d.mem := by rw [← cm]; exact hd.unch
  have Uad : Unch base (eW ++ [(3328, 1408 * 2)] ++ (eW ++ [(11136, 1408 * 7)])) a.mem d.mem := hb.unch.trans Ubd
  obtain ⟨hcw, hkw⟩ := cp_view Uad cpa csa kta
  refine ⟨hd.cr, hd.ent, hd.scr, by rw [hd.rbx], fun q hq => ?_, hcw, hkw, ?_, ?_, ?_⟩
  · by_cases h2 : q < 2
    · have := (hb.leaves q h2).unch Ubd (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> (dsimp only; omega)
        · rw [List.mem_singleton.1 hw]; dsimp only; omega) (by omega)
      rwa [show 0 + 4 * q = 4 * q by omega, show 3328 + 1408 * q = leafD q by simp only [leafD, h2, ↓reduceIte]] at this
    · have := hd.leaves (q - 2) (by omega)
      rwa [show 11136 + 1408 * (q - 2) = leafD q by simp only [leafD, h2, ↓reduceIte],
        show 8 + 4 * (q - 2) = 4 * q by omega] at this
  · exact (((ka.mono (by decide)).trans (hb.keep.mono (by decide))).trans (kc.mono (by decide))).trans (hd.keep.mono (by decide))
  · exact (Ua.trans Uad).cover (by decide)
  · rw [hd.syms, sc, hb.syms, sa]

end Front

end VG.Proof.Fe48.X86_64.P521Comb8
