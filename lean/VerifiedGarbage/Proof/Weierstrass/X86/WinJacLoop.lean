module

public import VerifiedGarbage.Impl.Weierstrass.X86.CachedJac
public import VerifiedGarbage.Impl.Weierstrass.X86.WinJac
public import VerifiedGarbage.Proof.Weierstrass.Jac
public import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.Window5
public import VerifiedGarbage.Proof.Weierstrass.X86.Fprog
public import VerifiedGarbage.Proof.Weierstrass.X86.NafAdjust
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombDigit
public import VerifiedGarbage.Proof.Weierstrass.X86.WinJacBuildState
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86.JacAdd
import VerifiedGarbage.Proof.Weierstrass.X86.JacState
import VerifiedGarbage.Proof.Weierstrass.X86.TCombJSelect
import VerifiedGarbage.Proof.Weierstrass.X86.TCombOne


/-! ### `Weierstrass.X86.WinJacCoZField`, which only this module used -/

section

/-! Co-Z table arithmetic in the existing x86 scratch layout. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

/-- DBLU on numbered slots (`tblσ`). -/
def dbluN : List FOp :=
  [.mul 0 18 18, .mul 1 19 19, .mul 2 1 1, .mul 3 18 1, .add 3 3 3, .add 3 3 3, .sub 4 0 20,
   .add 5 4 4, .add 4 5 4, .mul 12 4 4, .sub 12 12 3, .sub 12 12 3, .sub 5 3 12, .mul 13 4 5,
   .add 2 2 2, .add 2 2 2, .add 2 2 2, .sub 13 13 2, .add 14 19 19, .mul 15 14 14, .mul 16 15 14]

/-- ZADDU on numbered slots (`tblσ`). -/
def zadduN : List FOp :=
  [.sub 0 9 12, .mul 1 0 0, .mul 14 14 0, .mul 9 9 1, .mul 3 12 1, .sub 4 10 13, .mul 5 4 4,
   .sub 2 9 3, .mul 10 10 2, .sub 12 5 9, .sub 12 12 3, .sub 13 9 12, .mul 13 4 13, .sub 13 13 10,
   .mul 15 15 1, .mul 16 15 14]

/-- DBLU from `P = (x, y, 1)`: `T = 2 P` with its powers, and `(t3, t2)` is
`P` scaled by `T`'s `Z`. -/
theorem dbluN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) (h20 : e 20 = 1) :
    (runOps dbluN e 12, runOps dbluN e 13, runOps dbluN e 14) = dblJF (e 18) (e 19) 1 ∧
      runOps dbluN e 15 = runOps dbluN e 14 * runOps dbluN e 14 ∧
      runOps dbluN e 16 = runOps dbluN e 15 * runOps dbluN e 14 ∧
      runOps dbluN e 3 * (1 * 1) = e 18 * (runOps dbluN e 14 * runOps dbluN e 14) ∧
      runOps dbluN e 2 * (1 * 1 * 1) =
        e 19 * (runOps dbluN e 14 * runOps dbluN e 14 * runOps dbluN e 14) := by
  simp only [dbluN, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply,
    Nat.reduceEqDiff, ↓reduceIte, h20, dblJF, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, trivial, trivial, ?_, ?_⟩ <;> grind

/-- ZADDU of `D = (X1, Y1)` and `T = (X2, Y2)` sharing `Z`, with `T`'s powers. -/
theorem zadduN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    ((runOps zadduN e 12, runOps zadduN e 13, runOps zadduN e 14), (runOps zadduN e 9, runOps zadduN e 10)) =
        zadduF (e 9) (e 10) (e 12) (e 13) (e 14) ∧
      (e 15 = e 14 * e 14 → runOps zadduN e 15 = runOps zadduN e 14 * runOps zadduN e 14) ∧
      runOps zadduN e 16 = runOps zadduN e 15 * runOps zadduN e 14 := by
  simp only [zadduN, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply,
    Nat.reduceEqDiff, ↓reduceIte, zadduF]
  refine ⟨?_, fun h => ?_, ?_⟩ <;> first | trivial | grind

/-- Co-Z numbered slots use the existing work-list order, then the affine input. -/
def coσ (K : JacWinCfg) (i : Nat) : Nat :=
  (work K ++ [K.P.x,K.P.y,K.P.z]).getD i K.P.x

theorem coP_readonly {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    ∀ x∈[K.P.x,K.P.y,K.P.z],x∉work K := by
  intro x hx
  exact hL.readonly x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [ro])

/-- Run a numbered co-Z formula without making a second scratch layout. -/
theorem coProg_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) {N : List FOp}
    (hout : ∀ op∈N,op.out<18)
    {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p (·∈slots K) V E s)
    (hr : readsOk (N.map (FOp.rename (coσ K))) V=true) :
    WP isa (fprog K.F (N.map (FOp.rename (coσ K)))) s fun t =>
      ProgKeep K.M base wk (work K) s t ∧
      Inv K.M base size C.p (·∈slots K)
        (validAfter (N.map (FOp.rename (coσ K))) V)
        (runOps (N.map (FOp.rename (coσ K))) E) t ∧
      (∀ i,runOps (N.map (FOp.rename (coσ K))) E (coσ K i)=
        runOps N (fun j => E (coσ K j)) i) := by
  obtain hp := coP_readonly hL
  obtain hinj : ∀ op∈N,∀ y,coσ K y=coσ K op.out → y=op.out := fun op ho y =>
    getD_append_inj hL.nd hp (hp _ (List.mem_cons_self ..)) (hout op ho) y
  obtain hmem : ∀ i,coσ K i∈slots K := by
    intro i
    obtain hx := getD_append_mem (W:=work K) (List.mem_cons_self (a:=K.P.x) (l:=[K.P.y,K.P.z])) i
    rcases List.mem_append.mp hx with h|h
    · exact List.mem_append_right _ h
    · apply List.mem_append_left
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h <;> simp only [coσ,h] <;> simp [ro]
  obtain hS : ∀ op∈N.map (FOp.rename (coσ K)),∀ x∈op.out::op.ins,x∈slots K := by
    intro op ho
    obtain ⟨op',_,rfl⟩ := List.mem_map.mp ho
    cases op' <;> simp only [FOp.rename,FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] <;>
      rintro x (rfl|rfl|rfl) <;> exact hmem _
  refine WP.mono (fprog_ok hL.lay hW hm _ (hi.depth hL.dep0.symm) hS hr) fun t ⟨kt,it⟩ =>
    ⟨kt.mono ?_,it.depth hL.dep0,?_⟩
  · intro x hx
    obtain ⟨op,ho,rfl⟩ := List.mem_map.mp hx
    obtain ⟨op',ho',rfl⟩ := List.mem_map.mp ho
    rw [FOp.out_rename]
    unfold coσ
    rw [getD_append_left (by simpa only [work,temps,List.length_append,List.length_cons,List.length_nil] using hout op' ho')]
    exact List.getElem_mem _
  · exact fun i => congrFun (runOps_rename (coσ K) N E hinj) i

theorem dblu_eq (K : JacWinCfg) : K.dbluOps=dbluN.map (FOp.rename (coσ K)) := rfl

theorem zaddu_eq (K : JacWinCfg) : K.zadduOps=zadduN.map (FOp.rename (coσ K)) := rfl

theorem dbluN_out : ∀ op∈dbluN,op.out<18 := by decide
theorem zadduN_out : ∀ op∈zadduN,op.out<18 := by decide
theorem dbluN_reads : readsOk dbluN [18,19,20]=true := by decide
theorem zadduN_reads : readsOk zadduN [9,10,12,13,14,15]=true := by decide

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ### `Weierstrass.X86.WinJacBuildInit`, which only this module used -/

section

/-! Initialize the cached table point from an affine input. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

private theorem coord_mem (K : JacWinCfg) {c : Nat} (hc : c<5) : K.T+32*c∈work K := by
  have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega_arith
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [work,JacWinCfg.E,JacWinCfg.z2,JacWinCfg.z3]

/-- Copy affine XYZ and use its unit Z for both cached powers. -/
theorem build_copy_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {s : State} (hI : Inv K.M base size C.p (·∈slots K) (ro K) (tmv C K.M.n base s) s)
    {P : Point C} (hJ : InvJ C (tmv C K.M.n base s K.P.x) (tmv C K.M.n base s K.P.y)
      (tmv C K.M.n base s K.P.z) P) (hz : tmv C K.M.n base s K.P.z=1) (hC : Law C) :
    WP isa (.block (copyPt 4 K.E K.P++copy 8 K.z2 K.P.z++copy 8 K.z3 K.P.z)) s fun t =>
      Cached C base t (fun c => K.T+32*c) P ∧ Frame K C base size wk s t := by
  have cs (c : Nat) (hc : c<5) : K.T+32*c∈slots K := List.mem_append_right _ (coord_mem K hc)
  obtain px : K.P.x∈ro K := by simp [ro]
  obtain py : K.P.y∈ro K := by simp [ro]
  obtain pz : K.P.z∈ro K := by simp [ro]
  have sep (x : Nat) (hx : x∈ro K) (c : Nat) (hc : c<5) : x≠K.T+32*c :=
    fun he => hL.readonly x hx (he ▸ coord_mem K hc)
  obtain spy : K.P.y≠K.T := by simpa using sep K.P.y py 0 (by decide)
  obtain spz := sep K.P.z pz
  obtain spz0 : K.P.z≠K.T := by simpa using spz 0 (by decide)
  simp only [copyPt,List.append_assoc]
  rw [WP.block_append_iff]
  obtain n8 : 2*K.M.n=8 := by rw [hL.n]
  obtain step := copyField_ok hL.lay hW hI (cs 0 (by decide)) px
  simp only [n8,Nat.reduceMul,Nat.add_zero] at step
  refine WP.mono step
    fun a ⟨ka,ia⟩ => ?_
  rw [WP.block_append_iff]
  obtain step := copyField_ok hL.lay hW ia (cs 1 (by decide)) (List.mem_cons_of_mem _ py)
  simp only [n8,Nat.reduceMul] at step
  refine WP.mono step fun b ⟨kb,ib⟩ => ?_
  rw [WP.block_append_iff]
  obtain step := copyField_ok hL.lay hW ib (cs 2 (by decide)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ pz))
  simp only [n8,Nat.reduceMul] at step
  refine WP.mono step fun c ⟨kc,ic⟩ => ?_
  rw [WP.block_append_iff]
  obtain step := copyField_ok hL.lay hW ic (cs 3 (by decide)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ pz)))
  simp only [n8,Nat.reduceMul] at step
  refine WP.mono step fun d ⟨kd,id⟩ => ?_
  obtain step := copyField_ok hL.lay hW id (cs 4 (by decide)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ pz))))
  simp only [n8,Nat.reduceMul] at step
  refine WP.mono step
    fun t ⟨kt,it⟩ => ?_
  obtain hs : ∀ x∈[K.E.x,K.E.y,K.E.z,K.z2,K.z3],x∈work K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [work]
  obtain kk : ProgKeep K.M base wk [K.E.x,K.E.y,K.E.z,K.z2,K.z3] s t :=
    (progKeep_of_op ka (by simp [JacWinCfg.E])).trans
      ((progKeep_of_op kb (by simp [JacWinCfg.E])).trans
        ((progKeep_of_op kc (by simp [JacWinCfg.E])).trans
          ((progKeep_of_op kd (by simp [JacWinCfg.z2])).trans (progKeep_of_op kt (by simp [JacWinCfg.z3])))))
  refine ⟨?_,(Frame.refl hI.scr hI.mod).field hL hW kk hs⟩
  apply Cached.of_inv hL.n it
  · intro c hc
    have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega_arith
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp
  all_goals
    simp only [JacWinCfg.E,JacWinCfg.z2,JacWinCfg.z3,Fun.update_apply]
    simp only [spy,spz0,spz 1 (by decide),spz 2 (by decide),spz 3 (by decide),ite_false]
    simp (disch := omega_arith) only [ite_eq_right,ite_true]
  · exact hJ
  · rw [hz]; exact hC.one_ne_zero
  · rw [hz]; grind
  · rw [hz]; grind

/-- The first packed entry is the input point, with no field multiplications. -/
theorem build_init_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {s : State} (hI : Inv K.M base size C.p (·∈slots K) (ro K) (tmv C K.M.n base s) s)
    {P : Point C} (hJ : InvJ C (tmv C K.M.n base s K.P.x) (tmv C K.M.n base s K.P.y)
      (tmv C K.M.n base s K.P.z) P) (hz : tmv C K.M.n base s K.P.z=1) (hC : Law C) :
    WP isa (.block (copyPt 4 K.E K.P++copy 8 K.z2 K.P.z++copy 8 K.z3 K.P.z++
      ([.mov .esi (.imm 1)] : List Instr)++K.storeEntry)) s (BuildInv K C base size wk P s 1) := by
  rw [WP.block_append_iff,WP.block_append_iff]
  refine WP.mono (build_copy_ok hL hW hI hJ hz hC) fun a ⟨pa,fa⟩ => ?_
  refine WP.mono (mov_counter_ok a 1) fun b ⟨cb,kb⟩ => ?_
  apply build_store_ok hL hW (fa.keeps kb) (m:=0) (by decide) cb
  · intro m h1 hm; omega_arith
  · rw [show 0+1=1 from rfl,mul_one_pt]
    exact pa.congr fun _ _ => by rw [kb.2.1]

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ### `Weierstrass.X86.WinJacDouble`, which only this module used -/

section

/-! In-place doubling for the secret-scalar Jacobian window loop. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

def dblN : List FOp := dblJMul ⟨9,10,0,1,2,3,4,5⟩ ⟨6,7,8⟩ ⟨6,7,8⟩
def dblσ (S : RcbSlots) (p : Pt) (i : Nat) : Nat := (rcbW S p).getD i S.a

theorem dbl_eq (S : RcbSlots) (p : Pt) : dblJMul S p p = dblN.map (FOp.rename (dblσ S p)) := rfl

theorem dblN_out : ∀ op∈dblN,op.out<9 := by decide

theorem dblN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblN e 6,runOps dblN e 7,runOps dblN e 8)=dblJF (e 6) (e 7) (e 8) := by
  simp only [dblN, dblJMul, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply, Nat.reduceEqDiff,
    ↓reduceIte, dblJF, Prod.mk.injEq]
  constructor
  · grind
  constructor <;> grind

theorem dbl_run {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {p : Pt}
    (hN : (rcbW S p).Nodup) (ha : S.a∉rcbW S p) (e : Nat → F) :
    (runOps (dblJMul S p p) e p.x,runOps (dblJMul S p p) e p.y,
      runOps (dblJMul S p p) e p.z)=dblJF (e p.x) (e p.y) (e p.z) := by
  rw [dbl_eq]
  have inj {w : Nat} (hw : w<9) (y : Nat) (he : dblσ S p y=dblσ S p w) : y=w :=
    getD_append_inj (R:=[]) hN (by simp) ha hw y (by simpa only [List.append_nil,dblσ] using he)
  obtain he := runOps_rename (dblσ S p) dblN e (fun op hop => inj (dblN_out op hop))
  exact (congr (congrArg Prod.mk (congrFun he 6))
    (congr (congrArg Prod.mk (congrFun he 7)) (congrFun he 8))).trans (dblN_run (fun i => e (dblσ S p i)))

theorem dbl_field_ok {K : JacWinCfg} {base : Addr} {size wk : Nat} {C : Curve} {Sl : Nat → Prop}
    (hL : Lay K.M size Sl) (hW : WkOk K.F K.M C.p size wk Sl)
    (hm : UnitMod C.p (2^(64*K.M.n)))
    {p : Pt} (hN : (rcbW K.S p).Nodup) (hA : K.S.a∉rcbW K.S p)
    (hSl : ∀ x∈rcbW K.S p,Sl x) {V : List Nat} {E : Nat → Fe C} {s : State}
    (hI : Inv K.M base size C.p Sl V E s) (hV : ∀ x∈[p.x,p.y,p.z],x∈V) (h0 : Mont.mulDepth K.F = 0) :
    WP isa (K.dbl p) s fun t => ProgKeep K.M base wk (rcbW K.S p) s t ∧
      Inv K.M base size C.p Sl ([p.x,p.y,p.z]++V) (runOps (dblJMul K.S p p) E) t ∧
      (runOps (dblJMul K.S p p) E p.x,runOps (dblJMul K.S p p) E p.y,
        runOps (dblJMul K.S p p) E p.z)=dblJF (E p.x) (E p.y) (E p.z) := by
  obtain hs : ∀ op∈dblJMul K.S p p,∀ x∈op.out::op.ins,Sl x := by
    intro op hop x hx
    simp only [dblJMul,List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
      rcases hx with rfl|rfl|rfl <;> exact hSl _ (by simp [rcbW])
  obtain hr : readsOk (dblJMul K.S p p) V=true := by
    rw [dbl_eq]
    exact readsOk_mono (readsOk_rename (dblσ K.S p)
      (show readsOk dblN [6,7,8]=true by decide)) hV
  refine WP.mono (fprog_ok hL hW hm _ (hI.depth h0.symm) hs hr) fun t ⟨kt,it⟩ => ⟨kt.mono ?_,(it.depth h0).sub ?_,?_⟩
  · intro x hx
    obtain ⟨op,hop,rfl⟩ := List.mem_map.mp hx
    simp only [dblJMul,List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [FOp.out,rcbW]
  · intro x hx
    rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx|hx
    · right
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [dblJMul,FOp.out]
    · exact Or.inl hx
  · exact dbl_run hN hA E

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ## `WinJacCoZState` -/

@[expose] public section

section

/-! The shared-Z table invariant and its transfer to memory. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

/-- The affine base point in coordinates sharing the current table entry's Z. -/
structure SharedZ (K : JacWinCfg) (C : Curve) (base : Addr) (P : Point C) (s : State) : Prop where
  lt : ∀ x∈[K.D.x,K.D.y],wordsVal s.mem base x K.M.n<C.p
  point : InvJ C (tmv C K.M.n base s K.D.x) (tmv C K.M.n base s K.D.y)
    (tmv C K.M.n base s K.E.z) P

structure CoBuildInv (K : JacWinCfg) (C : Curve) (base : Addr) (size wk : Nat)
    (P : Point C) (s₀ : State) (m : Nat) (s : State) : Prop where
  inv : BuildInv K C base size wk P s₀ m s
  shared : SharedZ K C base P s

/-- Saving an entry changes neither the live entry nor its shared-Z base point. -/
theorem SharedZ.store {K : JacWinCfg} {C : Curve} {base : Addr} {size wk m : Nat}
    (hL : Layout K size wk) {s t : State} (hs : Scr s base size)
    (hu : Unch base (storeW K m) s.mem t.mem) {P : Point C} (h : SharedZ K C base P s) :
    SharedZ K C base P t := by
  obtain ex := store_slot hL hs (show K.D.x∈slots K by simp [slots,work]) hu
  obtain ey := store_slot hL hs (show K.D.y∈slots K by simp [slots,work]) hu
  obtain ez := store_slot hL hs (show K.E.z∈slots K by simp [slots,work]) hu
  refine ⟨?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · rw [ex]; exact h.lt _ (by simp)
    · rw [ey]; exact h.lt _ (by simp)
  · simpa only [tmv,ex,ey,ez] using h.point

variable {C : Curve}

theorem zaddu_x (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn17 : 17 ≤ C.n) {m : Nat} (h2 : 2 ≤ m) (h15 : m ≤ 15) {X1 Y1 X2 Y2 Z : Fe C}
    (h1 : InvJ C X1 Y1 Z P) (hm : InvJ C X2 Y2 Z (mul m P)) (hz : Z ≠ 0) : X1 - X2 ≠ 0 := by
  intro hx
  obtain ⟨ne1, ne2⟩ := Window5.tbl_noexc hC hO hP hP0 hn17 h2 h15
  obtain hx' : X1 * (Z * Z) - X2 * (Z * Z) = 0 := by
    obtain e : X1 * (Z * Z) - X2 * (Z * Z) = (X1 - X2) * (Z * Z) := by grind
    rw [e, hx]; grind
  by_cases hy : Y1 * Z * (Z * Z) - Y2 * Z * (Z * Z) = 0
  · exact ne1 (hm.same hC h1 hz hz hx' hy)
  · exact ne2 (hm.opposite hC (hC.onCurve_mul hP m) hP h1 hz hz hx' hy)

theorem co_valid {K : JacWinCfg} {N : List FOp} {V : List Nat} {i : Nat}
    (hi : i∈N.map FOp.out) : coσ K i∈validAfter (N.map (FOp.rename (coσ K))) V := by
  rw [mem_validAfter]
  right
  obtain ⟨op,ho,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨FOp.rename (coσ K) op,List.mem_map.mpr ⟨op,ho,rfl⟩,FOp.out_rename _ _⟩

theorem co_cached {K : JacWinCfg} {C : Curve} {base : Addr} {size : Nat} {Sl : Nat → Prop}
    (hn : K.M.n=4) {N : List FOp} {V : List Nat} {E r : Nat → Fe C} {t : State}
    (hi : Inv K.M base size C.p Sl (validAfter (N.map (FOp.rename (coσ K))) V) E t)
    (hv : ∀ i,E (coσ K i)=r i) (hout : ∀ i,12≤i → i≤16 → i∈N.map FOp.out)
    {Q : Point C} (hj : InvJ C (r 12) (r 13) (r 14) Q)
    (hz : r 14≠0) (h2 : r 15=r 14*r 14) (h3 : r 16=r 15*r 14) :
    Cached C base t (fun c => K.T+32*c) Q := by
  obtain e12 : E K.E.x=r 12 := hv 12
  obtain e13 : E K.E.y=r 13 := hv 13
  obtain e14 : E K.E.z=r 14 := hv 14
  obtain e15 : E K.z2=r 15 := hv 15
  obtain e16 : E K.z3=r 16 := hv 16
  apply Cached.of_inv hn hi
  · intro c hc
    have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega_arith
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact co_valid (hout 12 (by decide) (by decide))
    · exact co_valid (hout 13 (by decide) (by decide))
    · exact co_valid (hout 14 (by decide) (by decide))
    · exact co_valid (hout 15 (by decide) (by decide))
    · exact co_valid (hout 16 (by decide) (by decide))
  · rwa [e12,e13,e14]
  · rwa [e14]
  · rwa [e15,e14]
  · rwa [e16,e15,e14]

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZAdd` -/

section

/-! ZADDU advances the table while retaining a base point with the sum's Z. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem zaddu_point_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk m : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    (hn : 17≤C.n) {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    (h2 : 2≤m) (h15 : m≤15) {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p (·∈slots K) V E s)
    (hV : ∀ x∈[K.D.x,K.D.y,K.E.x,K.E.y,K.E.z,K.z2],x∈V)
    (hD : InvJ C (E K.D.x) (E K.D.y) (E K.E.z) P)
    (hT : InvJ C (E K.E.x) (E K.E.y) (E K.E.z) (mul m P))
    (hz : E K.E.z≠0) (hpow : E K.z2=E K.E.z*E K.E.z) :
    WP isa (fprog K.F K.zadduOps) s fun t =>
      ProgKeep K.M base wk (work K) s t ∧
      Cached C base t (fun c => K.T+32*c) (mul (m+1) P) ∧ SharedZ K C base P t := by
  obtain hr : readsOk (zadduN.map (FOp.rename (coσ K))) V=true :=
    readsOk_mono (readsOk_rename (coσ K) zadduN_reads) fun x hx => hV x (by
      simpa only [List.map_cons,List.map_nil,coσ,work,temps,List.cons_append,List.nil_append,
        List.getD_cons_zero,List.getD_cons_succ] using hx)
  rw [zaddu_eq]
  refine WP.mono (coProg_ok hL hW hm zadduN_out hi hr) fun t ⟨kt,it,hv⟩ => ?_
  obtain ⟨jt,hz2,hz3⟩ := zadduN_run (fun i => E (coσ K i))
  generalize runOps zadduN (fun i => E (coσ K i))=r at hv jt hz2 hz3
  obtain hx := zaddu_x hC hO hP hP0 hn h2 h15 hD hT hz
  obtain js := InvJ.zaddu hC ha hP (hC.onCurve_mul hP m) hD hT hz hx
  have jt' : ((r 12,r 13,r 14),(r 9,r 10))=zadduF (E K.D.x) (E K.D.y)
      (E K.E.x) (E K.E.y) (E K.E.z) := jt
  rw [←jt'] at js
  obtain he : Spec.Weierstrass.add (mul m P) P=mul (m+1) P :=
    (congrArg (Spec.Weierstrass.add (mul m P)) (mul_one_pt P).symm).trans (hC.add_mul_mul hP m 1)
  rw [he] at js
  obtain z : r 14≠0 := fun h => Window5.mul_ne_infinity hO hP hP0 (m:=m+1)
    (by omega_arith) (by omega_arith) ((js.1.z_zero_iff hC).mp h)
  have value (i : Nat) (ho : i∈zadduN.map FOp.out) : tmv C K.M.n base t (coσ K i)=r i :=
    (it.val _ (co_valid ho)).trans (hv i)
  refine ⟨kt,co_cached hL.n it hv (by
    obtain hb : ∀ i<17,12≤i → i∈zadduN.map FOp.out := by decide
    exact fun i h12 h16 => hb i (by omega_arith) h12) js.1 z (hz2 hpow) hz3,?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact it.lt _ (co_valid (i:=9) (by decide))
    · exact it.lt _ (co_valid (i:=10) (by decide))
  · have v9 : tmv C K.M.n base t K.D.x=r 9 := value 9 (by decide)
    obtain v10 : tmv C K.M.n base t K.D.y=r 10 := value 10 (by decide)
    obtain v14 : tmv C K.M.n base t K.E.z=r 14 := value 14 (by decide)
    rw [v9,v10,v14]
    exact js.2

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZDouble` -/

section

/-! DBLU constructs the second entry and the rescaled base point. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem dblu_point_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    (hn : 17≤C.n) {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p (·∈slots K) V E s)
    (hV : ∀ x∈[K.P.x,K.P.y,K.P.z],x∈V)
    (hj : InvJ C (E K.P.x) (E K.P.y) 1 P) (hz : E K.P.z=1) :
    WP isa (fprog K.F K.dbluOps) s fun t =>
      ProgKeep K.M base wk (work K) s t ∧
      Cached C base t (fun c => K.T+32*c) (mul 2 P) ∧
      wordsVal t.mem base K.S.t2 K.M.n<C.p ∧ wordsVal t.mem base K.S.t3 K.M.n<C.p ∧
      InvJ C (tmv C K.M.n base t K.S.t3) (tmv C K.M.n base t K.S.t2)
        (tmv C K.M.n base t K.E.z) P := by
  obtain hr : readsOk (dbluN.map (FOp.rename (coσ K))) V=true :=
    readsOk_mono (readsOk_rename (coσ K) dbluN_reads) fun x hx => hV x (by
      simpa only [List.map_cons,List.map_nil,coσ,work,temps,List.cons_append,List.nil_append,
        List.getD_cons_zero,List.getD_cons_succ] using hx)
  rw [dblu_eq]
  refine WP.mono (coProg_ok hL hW hm dbluN_out hi hr) fun t ⟨kt,it,hv⟩ => ?_
  have hz' : E (coσ K 20)=1 := hz
  obtain ⟨jt,h2,h3,hx,hy⟩ := dbluN_run (fun i => E (coσ K i)) hz'
  generalize runOps dbluN (fun i => E (coσ K i))=r at hv jt h2 h3 hx hy
  have jp : InvJ C (E (coσ K 18)) (E (coσ K 19)) 1 P := hj
  obtain j2 := InvJ.dbl' hC ha hP jp jt
  obtain he : Spec.Weierstrass.add P P=mul 2 P := by
    simpa only [mul_one_pt] using hC.add_mul_mul hP 1 1
  rw [he] at j2
  obtain z : r 14≠0 := fun h => Window5.mul_ne_infinity hO hP hP0 (m:=2)
    (by decide) (by omega_arith) ((j2.z_zero_iff hC).mp h)
  obtain jd : InvJ C (r 3) (r 2) (r 14) P := jp.rescale hC z hC.one_ne_zero hx hy (by grind)
  have value (i : Nat) (ho : i∈dbluN.map FOp.out) : tmv C K.M.n base t (coσ K i)=r i :=
    (it.val _ (co_valid ho)).trans (hv i)
  refine ⟨kt,co_cached hL.n it hv (by
    obtain hb : ∀ i<17,12≤i → i∈dbluN.map FOp.out := by decide
    exact fun i h12 h16 => hb i (by omega_arith) h12) j2 z h2 h3,
    it.lt _ (co_valid (i:=2) (by decide)),it.lt _ (co_valid (i:=3) (by decide)),?_⟩
  obtain v3 : tmv C K.M.n base t K.S.t3=r 3 := value 3 (by decide)
  obtain v2 : tmv C K.M.n base t K.S.t2=r 2 := value 2 (by decide)
  obtain v14 : tmv C K.M.n base t K.E.z=r 14 := value 14 (by decide)
  rw [v3,v2,v14]
  exact jd

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZCopy` -/

section

/-! Copy the base point produced by DBLU into the shared-Z slots. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem co_ne {K : JacWinCfg} {size wk i j : Nat} (hL : Layout K size wk)
    (hj : j<18) (hne : i≠j) : coσ K i≠coσ K j := by
  intro he
  obtain hp := coP_readonly hL
  exact hne (getD_append_inj hL.nd hp (hp _ (List.mem_cons_self ..)) hj i he)

theorem copy_shared_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p (·∈slots K) (K.S.t2::K.S.t3::live K) E s) :
    WP isa (.block (copy 8 K.D.x K.S.t3++copy 8 K.D.y K.S.t2)) s fun t => ∃ E',
      ProgKeep K.M base wk [K.D.x,K.D.y] s t ∧
      Inv K.M base size C.p (·∈slots K) (K.D.y::K.D.x::K.S.t2::K.S.t3::live K) E' t ∧
      E' K.D.x=E K.S.t3 ∧ E' K.D.y=E K.S.t2 ∧ ∀ x∈live K,E' x=E x := by
  obtain dxy : K.D.x≠K.D.y := co_ne hL (i:=9) (j:=10) (by decide) (by decide)
  obtain tdx : K.S.t2≠K.D.x := co_ne hL (i:=2) (j:=9) (by decide) (by decide)
  have sep (x : Nat) (hx : x∈live K) : x≠K.D.x ∧ x≠K.D.y := by
    rcases List.mem_append.mp hx with hx|hx
    · constructor <;> intro he <;> apply hL.readonly x hx <;> rw [he] <;> simp [work]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      all_goals constructor
      all_goals first
        | exact co_ne hL (i:=12) (j:=9) (by decide) (by decide)
        | exact co_ne hL (i:=12) (j:=10) (by decide) (by decide)
        | exact co_ne hL (i:=13) (j:=9) (by decide) (by decide)
        | exact co_ne hL (i:=13) (j:=10) (by decide) (by decide)
        | exact co_ne hL (i:=14) (j:=9) (by decide) (by decide)
        | exact co_ne hL (i:=14) (j:=10) (by decide) (by decide)
        | exact co_ne hL (i:=15) (j:=9) (by decide) (by decide)
        | exact co_ne hL (i:=15) (j:=10) (by decide) (by decide)
        | exact co_ne hL (i:=16) (j:=9) (by decide) (by decide)
        | exact co_ne hL (i:=16) (j:=10) (by decide) (by decide)
  rw [WP.block_append_iff]
  obtain n8 : 2*K.M.n=8 := by rw [hL.n]
  obtain first := copyField_ok hL.lay hW hi (o:=K.D.x) (by simp [slots,work])
    (a:=K.S.t3) (by simp)
  rw [n8] at first
  refine WP.mono first fun a ⟨ka,ia⟩ => ?_
  obtain second := copyField_ok hL.lay hW ia (o:=K.D.y) (by simp [slots,work])
    (a:=K.S.t2) (by simp)
  rw [n8] at second
  refine WP.mono second fun t ⟨kt,it⟩ => ⟨_,
    (progKeep_of_op ka (by simp)).trans (progKeep_of_op kt (by simp)),it,?_,?_,?_⟩
  · simp only [Fun.update_apply,dxy,ite_false,ite_true]
  · simp only [Fun.update_apply,tdx,ite_false,ite_true]
  · intro x hx
    simp only [Fun.update_apply,(sep x hx).1,(sep x hx).2,ite_false]

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZStore` -/

section

/-! Preserve the shared-Z invariant through public counters and table stores. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem SharedZ.keeps {K : JacWinCfg} {C : Curve} {base : Addr} {P : Point C} {s t : State}
    (h : SharedZ K C base P s) (hk : CKeeps [.esi] s t) : SharedZ K C base P t := by
  refine ⟨?_,?_⟩
  · intro x hx
    rw [hk.2.1]; exact h.lt x hx
  · simpa only [tmv,hk.2.1] using h.point

theorem co_store_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk m : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {s₀ s : State} (h : Frame K C base size wk s₀ s) (hm : m<16)
    (hb : s.gpr .esi=BitVec.ofNat 32 (m+1)) {P : Point C}
    (ht : Table K C base P m s)
    (hp : Cached C base s (fun c => K.T+32*c) (mul (m+1) P))
    (hd : SharedZ K C base P s) :
    WP isa (.block K.storeEntry) s (CoBuildInv K C base size wk P s₀ (m+1)) := by
  obtain hT : K.T+160≤K.tbl := by
    have := hL.low K.z3 (by simp [slots,work])
    simp only [JacWinCfg.z3] at this
    omega_arith
  refine WP.mono (store_table_ok h.scr hm hb hL.table hT ht hp)
    fun t ⟨ht,hu,hk⟩ => ⟨⟨h.store hL hW hm hu hk,ht,hp.store hL h.scr hu,
      (hk.gpr _ (by decide)).trans hb⟩,hd.store hL h.scr hu⟩

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZInit` -/

section

/-! Store the second multiple and seed the shared-Z table loop. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem co_init_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    (hn : 17≤C.n) {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    {s₀ s : State} (h : BuildInv K C base size wk P s₀ 1 s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hJP : InvJ C (tmv C K.M.n base s₀ K.P.x) (tmv C K.M.n base s₀ K.P.y) 1 P)
    (hPz : tmv C K.M.n base s₀ K.P.z=1) :
    WP isa (.seq (fprog K.F K.dbluOps)
      (.seq (.block (copy 8 K.D.x K.S.t3++copy 8 K.D.y K.S.t2))
        (.block (([.mov .esi (.imm 2)] : List Instr)++K.storeEntry)))) s
      (CoBuildInv K C base size wk P s₀ 2) := by
  obtain hi := h.frame.inv_cached hL hW hro h.point
  have tv (x : Nat) (hx : x∈ro K) : tmv C K.M.n base s x=tmv C K.M.n base s₀ x := by
    unfold tmv
    rw [h.frame.ro hL hW hx]
  apply WP.seq
  refine WP.mono (dblu_point_ok hL hW hm hC ha hO hn hP hP0 hi
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> simp [live,ro])
    (by rw [tv _ (by simp [ro]),tv _ (by simp [ro])]; exact hJP)
    (by rw [tv _ (by simp [ro])]; exact hPz)) fun a ⟨ka,pa,ta2,ta3,ja⟩ => ?_
  obtain fa := h.frame.field hL hW ka (fun _ hx => hx)
  obtain tableA := h.table.field_keep hL h.frame.scr ka (fun _ hx => hx) (by decide)
  obtain ia := fa.inv_cached hL hW hro pa
  obtain ia' : Inv K.M base size C.p (·∈slots K) (K.S.t2::K.S.t3::live K)
      (tmv C K.M.n base a) a := by
    refine ⟨ia.scr,ia.mod,?_,?_,fun _ _ => rfl⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · simp [slots,work,temps]
      · simp [slots,work,temps]
      · exact ia.sl x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact ta2
      · exact ta3
      · exact ia.lt x hx
  apply WP.seq
  refine WP.mono (copy_shared_ok hL hW ia') fun b ⟨e,kb,ib,dx,dy,ev⟩ => ?_
  obtain wb : ∀ x∈[K.D.x,K.D.y],x∈work K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [work]
  obtain fb := fa.field hL hW kb wb
  obtain tableB := tableA.field_keep hL fa.scr kb wb (by decide)
  have ev4 (x : Nat) (hx : x∈live K) : e x=tmv C 4 base a x := by
    rw [ev x hx,hL.n]
  obtain pb : Cached C base b (fun c => K.T+32*c) (mul 2 P) := by
    apply Cached.of_inv hL.n ib
    · intro c hc
      have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega_arith
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [live,JacWinCfg.E,JacWinCfg.z2,JacWinCfg.z3]
    · rw [ev4 _ (by simp [live]),ev4 _ (by simp [live]),ev4 _ (by simp [live])]
      exact pa.jac
    · rw [ev4 _ (by simp [live])]; exact pa.z
    · rw [ev4 _ (by simp [live]),ev4 _ (by simp [live])]; exact pa.z2
    · rw [ev4 _ (by simp [live]),ev4 _ (by simp [live]),ev4 _ (by simp [live])]; exact pa.z3
  obtain sb : SharedZ K C base P b := by
    refine ⟨?_,?_⟩
    · intro x hx
      apply ib.lt x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp
    · have vx : tmv C K.M.n base b K.D.x=e K.D.x := ib.val _ (by simp)
      obtain vy : tmv C K.M.n base b K.D.y=e K.D.y := ib.val _ (by simp)
      obtain vz : tmv C K.M.n base b K.E.z=e K.E.z := ib.val _ (by simp [live])
      rw [vx,vy,vz,dx,dy,ev _ (by simp [live])]
      exact ja
  rw [WP.block_append_iff]
  refine WP.mono (mov_counter_ok b 2) fun t ⟨ct,kt⟩ => ?_
  apply co_store_ok hL hW (fb.keeps kt) (m:=1) (by decide) ct
  · intro m h1 hm
    exact (tableB m h1 hm).congr fun _ _ => by rw [kt.2.1]
  · exact pb.congr fun _ _ => by rw [kt.2.1]
  · exact sb.keeps kt

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCounter` -/

section

/-! Public counters used by the cached-point table loop. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem inc_counter_ok {s : State} {m : Nat} (hc : s.gpr .esi=BitVec.ofNat 32 m) :
    WP isa (.block [.alu .add .esi (.imm 1)]) s fun t =>
      t.gpr .esi=BitVec.ofNat 32 (m+1) ∧ CKeeps [.esi] s t := by
  obtain he : BitVec.ofNat 32 m+(1 : BitVec 32)=BitVec.ofNat 32 (m+1) := by
    change BitVec.ofNat 32 m+BitVec.ofNat 32 1=_
    rw [BitVec.ofNat_add]
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,execAlu,readSrc,
    Option.bind_some,RegUpd.gpr_setReg,RegUpd.gpr_arithFlags,
    ite_true,hc,he,Option.some.injEq,exists_eq_left']
  refine ⟨trivial,fun r hr => ?_,rfl,rfl,rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_arithFlags,RegUpd.gpr_setReg,hr,ite_false]

theorem cmp_counter_ok {s : State} {m : Nat} (hm : m≤16) (hc : s.gpr .esi=BitVec.ofNat 32 m) :
    WP isa (.block [.alu .cmp .esi (.imm 16)]) s fun t =>
      t.zf=some (decide (m=16)) ∧ CKeeps [.esi] s t ∧ t.gpr .esi=BitVec.ofNat 32 m := by
  obtain he : (BitVec.ofNat 32 m-(16 : BitVec 32)==0)=decide (m=16) := by
    by_cases h : m=16
    · subst m; rfl
    · rw [decide_eq_false h,beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at this
      have h16 : (16 : BitVec 32).toNat=16 := rfl
      have h0 : (0 : BitVec 32).toNat=0 := rfl
      omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,execAlu,readSrc,
    Option.bind_some,RegUpd.gpr_arithFlags,RegUpd.zf_arithFlags,hc,
    Option.some.injEq,exists_eq_left']
  refine ⟨?_,⟨fun _ _ => rfl,rfl,rfl,rfl⟩,trivial⟩
  exact he

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacCoZStep` -/

section

/-! One public shared-Z table-construction iteration. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem co_step_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk m : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    (hn : 17≤C.n) {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    (h2 : 2≤m) (h15 : m≤15) {s₀ s : State} (h : CoBuildInv K C base size wk P s₀ m s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p) :
    WP isa K.buildStep s fun t => CoBuildInv K C base size wk P s₀ (m+1) t ∧
      t.zf=some (decide (m+1=16)) := by
  unfold JacWinCfg.buildStep
  apply WP.seq
  refine WP.mono (inc_counter_ok h.inv.counter) fun a ⟨ca,ka⟩ => ?_
  obtain fa := h.inv.frame.keeps ka
  obtain pa := h.inv.point.congr (p:=fun c => K.T+32*c) fun _ _ => by rw [ka.2.1]
  obtain da := h.shared.keeps ka
  obtain ia := fa.inv_cached hL hW hro pa
  obtain ia' : Inv K.M base size C.p (·∈slots K) (K.D.x::K.D.y::live K)
      (tmv C K.M.n base a) a := by
    refine ⟨ia.scr,ia.mod,?_,?_,fun _ _ => rfl⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · simp [slots,work]
      · simp [slots,work]
      · exact ia.sl x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact da.lt _ (by simp)
      · exact da.lt _ (by simp)
      · exact ia.lt x hx
  obtain ja : InvJ C (tmv C K.M.n base a K.E.x) (tmv C K.M.n base a K.E.y)
      (tmv C K.M.n base a K.E.z) (mul m P) := by
    simpa only [hL.n,JacWinCfg.E,Nat.reduceMul,Nat.add_zero] using pa.jac
  obtain za : tmv C K.M.n base a K.E.z≠0 := by
    simpa only [hL.n,JacWinCfg.E,Nat.reduceMul] using pa.z
  obtain z2a : tmv C K.M.n base a K.z2=tmv C K.M.n base a K.E.z*tmv C K.M.n base a K.E.z := by
    simpa only [hL.n,JacWinCfg.E,JacWinCfg.z2,Nat.reduceMul] using pa.z2
  apply WP.seq
  refine WP.mono (zaddu_point_ok hL hW hm hC ha hO hn hP hP0 h2 h15 ia'
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [live]) da.point ja za z2a)
    fun b ⟨kb,pb,db⟩ => ?_
  obtain fb := fa.field hL hW kb (fun _ hx => hx)
  obtain ta : Table K C base P m a := fun i h1 hm => (h.inv.table i h1 hm).congr fun _ _ => by rw [ka.2.1]
  obtain tb := ta.field_keep hL fa.scr kb (fun _ hx => hx) (by omega_arith)
  rw [WP.block_append_iff]
  refine WP.mono (co_store_ok hL hW fb (by omega_arith) ((kb.gpr _ (by decide)).trans ca) tb pb db)
    fun c hc => ?_
  refine WP.mono (cmp_counter_ok (by omega_arith) hc.inv.counter) fun t ⟨zt,kt,ct⟩ => ?_
  refine ⟨⟨⟨hc.inv.frame.keeps kt,?_,?_,ct⟩,hc.shared.keeps kt⟩,zt⟩
  · intro i h1 hm
    exact (hc.inv.table i h1 hm).congr fun _ _ => by rw [kt.2.1]
  · exact hc.inv.point.congr fun _ _ => by rw [kt.2.1]

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacBuild` -/

section

/-! Construct all sixteen cached multiples for the secret-scalar window. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem build_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    (hn : 17≤C.n) {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    {s : State} (hI : Inv K.M base size C.p (·∈slots K) (ro K) (tmv C K.M.n base s) s)
    (hJ : InvJ C (tmv C K.M.n base s K.P.x) (tmv C K.M.n base s K.P.y)
      (tmv C K.M.n base s K.P.z) P) (hz : tmv C K.M.n base s K.P.z=1) :
    WP isa K.build s (BuildInv K C base size wk P s 16) := by
  unfold JacWinCfg.build
  apply WP.seq
  refine WP.mono (build_init_ok hL hW hI hJ hz hC) fun a ia => ?_
  obtain jp : InvJ C (tmv C K.M.n base s K.P.x) (tmv C K.M.n base s K.P.y) 1 P := by
    simpa only [hz] using hJ
  apply WP.assoc
  apply WP.assoc
  apply WP.seq
  refine WP.mono (WP.assoc' (co_init_ok hL hW hm hC ha hO hn hP hP0 ia hI.lt jp hz)) fun b ib => ?_
  refine WP.loop (M:=isa)
    (fun j t => 1≤j ∧ j≤14 ∧ CoBuildInv K C base size wk P s (16-j) t)
    (fun j u ⟨hj,hj14,hu⟩ => ?_) 14 b ⟨by decide,by decide,ib⟩
  refine WP.mono (co_step_ok hL hW hm hC ha hO hn hP hP0 (by omega_arith) (by omega_arith) hu hI.lt)
    fun t ⟨it,zt⟩ => ?_
  by_cases he : j=1
  · subst j
    refine Or.inl ⟨?_,it.inv⟩
    change Option.map Bool.not t.zf=some false
    rw [zt]; rfl
  · refine Or.inr ⟨?_,j-1,by omega_arith,by omega_arith,by omega_arith,?_⟩
    · change Option.map Bool.not t.zf=some true
      rw [zt,decide_eq_false (by omega_arith)]
      rfl
    · rw [show 16-(j-1)=16-j+1 from by omega_arith]
      exact it

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacAccum` -/

section

/-! The accumulator keeps canonical fields even for scalars later rejected by ECDH. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

structure Accum (K : JacWinCfg) (C : Curve) (base : Addr) (size wk : Nat)
    (P : Point C) (k : Nat) (s₀ : State) (e : Nat) (s : State) : Prop where
  frame : Frame K C base size wk s₀ s
  table : Table K C base P 16 s
  lt : ∀ x∈[K.R.x,K.R.y,K.R.z],wordsVal s.mem base x K.M.n<C.p
  point : k<C.n → InvJ C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y)
    (tmv C K.M.n base s K.R.z) (mul e P)

theorem Accum.keeps {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    {P : Point C} {s₀ s t : State} (h : Accum K C base size wk P k s₀ e s) (hk : CKeeps [.esi] s t) :
    Accum K C base size wk P k s₀ e t := by
  refine ⟨h.frame.keeps hk,?_,?_,?_⟩
  · intro m h1 hm; exact (h.table m h1 hm).congr fun _ _ => by rw [hk.2.1]
  · rw [hk.2.1]; exact h.lt
  · simpa only [tmv,hk.2.1] using h.point

theorem rcb_R_work (K : JacWinCfg) : ∀ x∈rcbW K.S K.R,x∈work K := by
  intro x hx
  simp only [rcbW,work,temps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  grind

theorem rcb_R_nd {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    (rcbW K.S K.R).Nodup := by
  apply List.Nodup.sublist (l₂:=work K) _ hL.nd
  simp only [rcbW,work,temps,List.cons_append,List.nil_append]
  repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons

theorem Accum.inv {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    {P : Point C} {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p) :
    Inv K.M base size C.p (·∈slots K) (ro K++[K.R.x,K.R.y,K.R.z]) (tmv C K.M.n base s) s := by
  refine ⟨h.frame.scr,h.frame.mod,?_,?_,fun _ _ => rfl⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_append_left _ hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [slots,work]
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [h.frame.ro hL hW hx]; exact hro x hx
    · exact h.lt x hx

theorem Accum.preserve {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    {P : Point C} {s₀ s t : State} (h : Accum K C base size wk P k s₀ e s)
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {W : List Nat} (hk : ProgKeep K.M base wk W s t) (hw : ∀ x∈W,x∈work K)
    (hd : ∀ x∈[K.R.x,K.R.y,K.R.z],x∉W) : Accum K C base size wk P k s₀ e t := by
  obtain hs : ∀ x∈[K.R.x,K.R.y,K.R.z],x∈slots K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [slots,work]
  refine ⟨h.frame.field hL hW hk hw,h.table.field_keep hL h.frame.scr hk hw (by decide),?_,?_⟩
  · intro x hx
    rw [hk.slot hL.lay hW h.frame.scr (fun x hx => List.mem_append_right _ (hw x hx)) (hs x hx) (hd x hx)]
    exact h.lt x hx
  · intro hvalid
    exact hk.invJ hL.lay hW h.frame.scr (fun x hx => List.mem_append_right _ (hw x hx)) hs hd (h.point hvalid)

theorem double_accum_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C)
    {P : Point C} (hP : onCurve C P=true) {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p) :
    WP isa (K.dbl K.R) s fun t => Accum K C base size wk P k s₀ (2*e) t ∧
      ProgKeep K.M base wk (rcbW K.S K.R) s t := by
  obtain hi := h.inv hL hW hro
  refine WP.mono (dbl_field_ok hL.lay hW hm (rcb_R_nd hL)
    (fun hx => hL.readonly K.S.a (by simp [ro]) (rcb_R_work K _ hx))
    (fun x hx => List.mem_append_right _ (rcb_R_work K x hx)) hi
    (fun _ hx => List.mem_append_right _ hx) hL.dep0) fun t ⟨kt,it,et⟩ => ?_
  refine ⟨⟨h.frame.field hL hW kt (rcb_R_work K),h.table.field_keep hL h.frame.scr kt (rcb_R_work K)
    (by decide),fun x hx => it.lt x (List.mem_append_left _ hx),?_⟩,kt⟩
  intro hk
  obtain jt := InvJ.dbl' hC ha (hC.onCurve_mul hP e) (h.point hk) et
  rw [hC.add_mul_mul hP,show e+e=2*e by omega_arith] at jt
  exact it.point_tmv (fun _ hx => List.mem_append_left _ hx) jt

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacChoose` -/

section

/-! Branchless field selection in the arithmetic environment. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem choose_field_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr}
    {size wk m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {o a b : Nat} (ho : Sl o) (ha : a∈V) (hb : b∈V)
    (c : Bool) (hc : s.gpr .ecx=bmask c) :
    WP isa (.block (sel (2*M.n) o a b)) s fun t =>
      ProgKeep M base wk [o] s t ∧
      Inv M base size m Sl (o::V) (Fun.update E o (if c then E b else E a)) t := by
  have sep (x : Nat) (hx : x∈V) : o≤x ∨ x+8*M.n≤o := by
    by_cases he : o=x
    · exact Or.inl (Nat.le_of_eq he)
    · have := hL.apart o x ho (hI.sl x hx) he
      omega_arith
  refine WP.mono (selWords_ok hI.scr c hc (hL.le o ho) (hL.le a (hI.sl a ha))
    (hL.le b (hI.sl b hb)) (sep a ha) (sep b hb)) fun t ⟨et,kt,ot⟩ => ?_
  obtain hk : ProgKeep M base wk [o] s t := ⟨fun r hr => kt.gpr r (fun he => hr (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp [clob])),kt.rd,kt.wr,Outs.of_outside ot (by simp [progW])⟩
  refine ⟨hk,hI.update hL hW ho hk ?_ ?_⟩
  · rw [et]; cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact hI.lt a ha
    · exact hI.lt b hb
  · rw [et]; cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact hI.val a ha
    · exact hI.val b hb

theorem keep_of_ckeeps {M : Mod} {base : Addr} {wk : Nat} {s t : State}
    (hk : CKeeps clob s t) : ProgKeep M base wk [] s t :=
  ⟨hk.1,hk.2.2.1,hk.2.2.2,fun _ _ => congrFun hk.2.1 _⟩

theorem value_after {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr}
    {size wk m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl)
    {V V' W : List Nat} {E E' : Nat → Fin m} {s t : State}
    (hi : Inv M base size m Sl V E s) (ht : Inv M base size m Sl V' E' t)
    (hk : ProgKeep M base wk W s t) (hw : ∀ x∈W,Sl x)
    {x : Nat} (hx : x∈V) (hx' : x∈V') (hn : x∉W) : E' x=E x := by
  rw [←ht.val x hx',hk.slot hL hW hi.scr hw (hi.sl x hx) hn,hi.val x hx]

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacDoubleLoop` -/

section

/-! Five doublings, with their public counter in the high bits of ESI. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem double_counter_ok {s : State} {j n : Nat} (hj : j<52) (h1 : 1≤n) (h5 : n≤5)
    (hc : s.gpr .esi=BitVec.ofNat 32 (j+4096*n)) :
    WP isa (.block [.alu .sub .esi (.imm 4096),.alu .cmp .esi (.imm 4096)]) s fun t =>
      t.gpr .esi=BitVec.ofNat 32 (j+4096*(n-1)) ∧ t.cf=some (decide (n=1)) ∧ CKeeps [.esi] s t := by
  obtain he : BitVec.ofNat 32 (j+4096*n)-(4096 : BitVec 32)=BitVec.ofNat 32 (j+4096*(n-1)) := by
    change BitVec.ofNat 32 (j+4096*n)-BitVec.ofNat 32 4096=_
    rw [BitVec.ofNat_sub_ofNat_of_le (j+4096*n) 4096 (by decide) (by omega_arith)]
    exact congrArg (BitVec.ofNat 32) (show j+4096*n-4096=j+4096*(n-1) by omega_arith)
  crun [hc,he,RegUpd.cf_arithFlags]
  refine ⟨?_,fun r hr => ?_,rfl,rfl,rfl⟩
  · congr 1
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j+4096*(n-1)<2^32 by omega_arith)]
    obtain heq : j+4096*(n-1)<4096 ↔ n=1 := by omega_arith
    change (j+4096*(n-1)<4096)=(n=1)
    exact propext heq
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_arithFlags,RegUpd.gpr_setReg,hr,ite_false]

theorem double_step_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e j n : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C)
    {P : Point C} (hP : onCurve C P=true) {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hj : j<52) (h1 : 1≤n) (h5 : n≤5) (hc : s.gpr .esi=BitVec.ofNat 32 (j+4096*n)) :
    WP isa K.dblStep s fun t => Accum K C base size wk P k s₀ (2*e) t ∧
      t.gpr .esi=BitVec.ofNat 32 (j+4096*(n-1)) ∧ t.cf=some (decide (n=1)) := by
  unfold JacWinCfg.dblStep
  apply WP.seq
  refine WP.mono (double_accum_ok hL hW hm hC ha hP h hro) fun a ⟨ha,ka⟩ => ?_
  refine WP.mono (double_counter_ok hj h1 h5 ((ka.gpr _ (by decide)).trans hc))
    fun t ⟨ct,ft,kt⟩ => ⟨ha.keeps kt,ct,ft⟩

theorem double_init_counter_ok {s : State} {j : Nat} (hc : s.gpr .esi=BitVec.ofNat 32 j) :
    WP isa (.block [.alu .add .esi (.imm 20480)]) s fun t =>
      t.gpr .esi=BitVec.ofNat 32 (j+4096*5) ∧ CKeeps [.esi] s t := by
  obtain he : BitVec.ofNat 32 j+(20480 : BitVec 32)=BitVec.ofNat 32 (j+4096*5) := by
    rw [BitVec.ofNat_add]; rfl
  crun [hc,he]
  refine ⟨fun r hr => ?_,rfl,rfl,rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_arithFlags,RegUpd.gpr_setReg,hr,ite_false]

theorem doubles_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C)
    {P : Point C} (hP : onCurve C P=true) {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hj : j<52) (hc : s.gpr .esi=BitVec.ofNat 32 j) :
    WP isa K.dbls s fun t => Accum K C base size wk P k s₀ (32*e) t ∧ t.gpr .esi=BitVec.ofNat 32 j := by
  unfold JacWinCfg.dbls
  apply WP.seq
  refine WP.mono (double_init_counter_ok hc) fun a ⟨ca,ka⟩ => ?_
  refine WP.loop (M:=isa)
    (fun n t => 1≤n ∧ n≤5 ∧ Accum K C base size wk P k s₀ (2^(5-n)*e) t ∧
      t.gpr .esi=BitVec.ofNat 32 (j+4096*n)) (fun n u ⟨h1,h5,hu,cu⟩ => ?_) 5 a
    ⟨by decide,by decide,by simpa using h.keeps ka,ca⟩
  refine WP.mono (double_step_ok hL hW hm hC ha hP hu hro hj h1 h5 cu) fun t ⟨ht,ct,ft⟩ => ?_
  by_cases he : n=1
  · subst n
    refine Or.inl ⟨?_,?_,?_⟩
    · change Option.map Bool.not t.cf=some false
      rw [ft]; rfl
    · simpa only [Nat.reduceSub,Nat.reducePow,←Nat.mul_assoc,Nat.reduceMul] using ht
    · simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] using ct
  · refine Or.inr ⟨?_,n-1,by omega_arith,by omega_arith,by omega_arith,?_,ct⟩
    · change Option.map Bool.not t.cf=some true
      rw [ft,decide_eq_false he]; rfl
    · have hp : 5-(n-1)=(5-n)+1 := by omega_arith
      simpa only [hp,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm] using ht

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacEntry` -/

section

/-! Cached entries include the all-zero triple selected for magnitude zero. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

def coords (K : JacWinCfg) : List Nat := [K.E.x,K.E.y,K.E.z,K.z2,K.z3]

structure Entry (K : JacWinCfg) (C : Curve) (base : Addr) (Q : Point C) (s : State) : Prop where
  lt : ∀ x∈coords K,wordsVal s.mem base x K.M.n<C.p
  jac : InvJ C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q
  z2 : tmv C K.M.n base s K.z2=tmv C K.M.n base s K.E.z*tmv C K.M.n base s K.E.z
  z3 : tmv C K.M.n base s K.z3=tmv C K.M.n base s K.z2*tmv C K.M.n base s K.E.z

theorem Entry.of_inv {K : JacWinCfg} {C : Curve} {base : Addr} {size : Nat}
    {Sl : Nat → Prop} {V : List Nat} {E : Nat → Fe C} {s : State}
    (hI : Inv K.M base size C.p Sl V E s) (hv : ∀ x∈coords K,x∈V)
    {Q : Point C} (hj : InvJ C (E K.E.x) (E K.E.y) (E K.E.z) Q)
    (h2 : E K.z2=E K.E.z*E K.E.z) (h3 : E K.z3=E K.z2*E K.E.z) : Entry K C base Q s := by
  have ev (x : Nat) (hx : x∈coords K) : tmv C K.M.n base s x=E x := hI.val x (hv x hx)
  refine ⟨fun x hx => hI.lt x (hv x hx),?_,?_,?_⟩
  · rw [ev _ (by simp [coords]),ev _ (by simp [coords]),ev _ (by simp [coords])]; exact hj
  · rw [ev _ (by simp [coords]),ev _ (by simp [coords])]; exact h2
  · rw [ev _ (by simp [coords]),ev _ (by simp [coords]),ev _ (by simp [coords])]; exact h3

theorem coords_work (K : JacWinCfg) : ∀ x∈coords K,x∈work K := by
  intro x hx
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [work]

theorem Cached.entry {K : JacWinCfg} {C : Curve} {base : Addr} {s : State} {Q : Point C}
    (hn : K.M.n=4) (h : Cached C base s (fun c => K.T+32*c) Q) : Entry K C base Q s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rw [hn]
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact h.lt 0 (by decide)
    · exact h.lt 1 (by decide)
    · exact h.lt 2 (by decide)
    · exact h.lt 3 (by decide)
    · exact h.lt 4 (by decide)
  · rw [hn]; exact h.jac
  · rw [hn]; exact h.z2
  · rw [hn]; exact h.z3

theorem selected_keep {K : JacWinCfg} {base : Addr} {size wk : Nat} {s t : State} (hn : K.M.n=4)
    (hsz : 8192≤size) (hu : Unch base [(K.T,160),(size,2^64-size)] s.mem t.mem)
    (hk : KeepRegs [.ecx,.edx] s t) :
    ProgKeep K.M base wk (coords K) s t := by
  refine ⟨fun r hr => hk.gpr r (fun he => hr (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp [clob])),hk.rd,hk.wr,?_⟩
  intro x hx
  refine hu x fun w hw => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  swap
  · have := hx Mont.outW (List.mem_append_right _ (by simp))
    dsimp only [Mont.outW] at this ⊢
    have hl := (x-base).isLt
    simp only [ofs] at this ⊢
    omega_arith
  dsimp only
  have hc (o : Nat) (ho : o∈coords K) := hx (o,8*K.M.n)
    (List.mem_append_left _ (List.mem_map.mpr ⟨o,ho,rfl⟩))
  obtain h0 := hc K.E.x (by simp [coords])
  obtain h1 := hc K.E.y (by simp [coords])
  obtain h2 := hc K.E.z (by simp [coords])
  obtain h3 := hc K.z2 (by simp [coords])
  obtain h4 := hc K.z3 (by simp [coords])
  simp only [hn,JacWinCfg.E,JacWinCfg.z2,JacWinCfg.z3] at h0 h1 h2 h3 h4
  omega_arith

theorem select_entry_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk a : Nat}
    (hL : Layout K size wk) {s : State} (hs : Scr s base size) (ha : a≤16)
    (hb : s.gpr .ebx=BitVec.ofNat 32 a) {P : Point C} (ht : Table K C base P 16 s) :
    WP isa K.selectP s fun t => Entry K C base (mul a P) t ∧
      ProgKeep K.M base wk (coords K) s t := by
  obtain hT : K.T+160≤K.tbl := by
    have := hL.low K.z3 (by simp [slots,work])
    simp only [JacWinCfg.z3] at this
    omega_arith
  refine WP.mono (select_ok hs ha hb hL.table (by have := hL.table; omega_arith) hT)
    fun t ⟨et,ot,kt⟩ => ⟨?_,selected_keep hL.n hL.size_ge ot kt⟩
  by_cases h1 : 1≤a
  · exact ((ht a h1 ha).congr (fun c hc => by simpa only [h1,ite_true] using et c hc)).entry hL.n
  · have az : a=0 := by omega_arith
    subst a
    have ev (c : Nat) (hc : c<5) : wordsVal t.mem base (K.T+32*c) 4=0 := by
      simpa only [show ¬1≤0 by decide,ite_false] using et c hc
    have ez (c : Nat) (hc : c<5) : tmv C 4 base t (K.T+32*c)=0 := by
      unfold tmv; rw [ev c hc]; exact toM_zero _ _
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rw [hL.n]
      simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact (ev 0 (by decide)).symm ▸ Nat.pos_of_ne_zero (NeZero.ne C.p)
      · exact (ev 1 (by decide)).symm ▸ Nat.pos_of_ne_zero (NeZero.ne C.p)
      · exact (ev 2 (by decide)).symm ▸ Nat.pos_of_ne_zero (NeZero.ne C.p)
      · exact (ev 3 (by decide)).symm ▸ Nat.pos_of_ne_zero (NeZero.ne C.p)
      · exact (ev 4 (by decide)).symm ▸ Nat.pos_of_ne_zero (NeZero.ne C.p)
    · rw [hL.n,Window5.mul_zero_pt]
      exact Or.inl ⟨rfl,ez 2 (by decide)⟩
    · rw [hL.n,show K.z2=K.T+32*3 from rfl,show K.E.z=K.T+32*2 from rfl,
        ez 3 (by decide),ez 2 (by decide)]
      grind
    · rw [hL.n,show K.z3=K.T+32*4 from rfl,show K.z2=K.T+32*3 from rfl,
        show K.E.z=K.T+32*2 from rfl,ez 4 (by decide),ez 3 (by decide),ez 2 (by decide)]
      grind

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacEntryState` -/

section

/-! Preserve the accumulator while selecting and signing a table entry. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem entry_nd {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    (coords K++[K.neg]).Nodup := by
  apply List.Nodup.sublist (l₂:=work K) _ hL.nd
  simp only [coords,work,temps,List.cons_append,List.nil_append]
  repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons

theorem entry_apart_R {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    ∀ x∈[K.R.x,K.R.y,K.R.z],x∉coords K++[K.neg] := by
  obtain hn : ([K.R.x,K.R.y,K.R.z]++coords K++[K.neg]).Nodup := by
    apply List.Nodup.sublist (l₂:=work K) _ hL.nd
    simp only [coords,work,temps,List.cons_append,List.nil_append]
    repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
  rw [List.append_assoc,List.nodup_append] at hn
  exact fun x hx hy => hn.2.2 x hx x hy rfl

theorem Accum.inv_entry {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    {P Q : Point C} {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p) (he : Entry K C base Q s) :
    Inv K.M base size C.p (·∈slots K) ((ro K++[K.R.x,K.R.y,K.R.z])++coords K) (tmv C K.M.n base s) s := by
  obtain hi := h.inv hL hW hro
  refine ⟨hi.scr,hi.mod,?_,?_,fun _ _ => rfl⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hi.sl x hx
    · exact List.mem_append_right _ (coords_work K x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hi.lt x hx
    · exact he.lt x hx

theorem Frame.inv_entry {K : JacWinCfg} {C : Curve} {base : Addr} {size wk : Nat}
    {Q : Point C} {s₀ s : State} (h : Frame K C base size wk s₀ s)
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hro : ∀ x∈JWin.ro K,wordsVal s₀.mem base x K.M.n<C.p) (he : Entry K C base Q s) :
    Inv K.M base size C.p (·∈slots K) (JWin.ro K++coords K) (tmv C K.M.n base s) s := by
  refine ⟨h.scr,h.mod,?_,?_,fun _ _ => rfl⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (coords_work K x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [h.ro hL hW hx]; exact hro x hx
    · exact he.lt x hx

end VG.Proof.Weierstrass.X86.JWin

end

/-! ### `Weierstrass.X86.WinJacNeg`, which only this module used -/

section

/-! Conditional Y negation without changing the cached powers of Z. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem neg_fields_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk v j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) {Q : Point C} {s₀ s : State}
    (h : Frame K C base size wk s₀ s) (he : Entry K C base Q s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hz : tmv C K.M.n base s₀ K.zero=0) (hj : j<52) (hc : s.gpr .esi=BitVec.ofNat 32 j)
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if v.testBit i then 1 else 0) :
    WP isa K.tc.negY s fun t => Entry K C base (if Window5.nib v j<16 then negPt Q else Q) t ∧
      ProgKeep K.M base wk [K.neg,K.E.y] s t ∧
      t.gpr .esi=BitVec.ofNat 32 j := by
  obtain hi := h.inv_entry hL hW hro he
  obtain hw : ∀ x∈[K.neg,K.E.y],x∈work K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [work]
  obtain ez : tmv C K.M.n base s K.zero=0 := by
    unfold tmv at hz ⊢
    rw [h.ro hL hW (by simp [ro])]; exact hz
  obtain hy : K.E.y∈ro K++coords K := by simp [coords]
  obtain hv0 : K.zero∈ro K++coords K := by simp [ro]
  obtain hn := entry_nd hL
  simp only [coords,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,not_or,List.nodup_nil,and_true] at hn
  obtain hs : ∀ x∈(FOp.sub K.neg K.zero K.E.y).out::(FOp.sub K.neg K.zero K.E.y).ins,x∈slots K := by
    intro x hx
    simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [slots,ro,work]
  unfold TCombCfg.negY
  apply WP.seq
  refine WP.mono (fop_ok hL.lay hW hm (hi.depth hL.dep0.symm) hs (by
    intro x hx
    simp only [FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact hv0
    · exact hy)) fun a ⟨ka,ia⟩ => ?_
  replace ia := ia.depth hL.dep0
  obtain kaw : ProgKeep K.M base wk [K.neg,K.E.y] s a := ka.mono (by simp [FOp.out])
  obtain aa := h.field hL hW kaw hw
  obtain bs : ∀ i<260,a.mem (off base (K.bits+i))=if v.testBit i then 1 else 0 := by
    intro i hi; rw [aa.bits hL hi]; exact hb i hi
  obtain hbs : K.bits+260≤size := by have := hL.bits; have := hL.table; omega_arith
  rw [WP.block_append_iff]
  refine WP.mono (signMask_ok K.tc aa.scr (k:=v) (N:=260)
    (by change 1≤5; decide) (by change 5<2^31; decide) (by change 5*j+5≤260; omega_using [hj]) hbs
    ((ka.gpr _ (by decide)).trans hc) bs) fun b ⟨cb,kb⟩ => ?_
  obtain ib := ia.of_keeps kb (by decide)
  obtain kbk : ProgKeep K.M base wk [K.neg,K.E.y] a b := (keep_of_ckeeps (kb.mono (by decide))).mono (by simp)
  refine WP.mono (choose_field_ok hL.lay hW ib (o:=K.E.y) (by simp [slots,work])
    (a:=K.E.y) (List.mem_cons_of_mem _ hy) (b:=K.neg) (by simp [FOp.out])
    (decide (Window5.nib v j<16)) (by simpa only [JacWinCfg.tc,Window5.combWin_five] using cb))
    fun t ⟨kt,it⟩ => ?_
  obtain kk := kaw.trans (kbk.trans (kt.mono (by simp)))
  refine ⟨?_,kk,(kk.gpr _ (by decide)).trans hc⟩
  apply Entry.of_inv it
  · intro x hx
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  all_goals
    simp only [FOp.run,Fun.update_apply,ez]
    simp (disch := nd_find hn) only [ite_eq_right,ite_true]
  · have esub : 0-tmv C K.M.n base s K.E.y = -tmv C K.M.n base s K.E.y := by grind
    by_cases hsign : Window5.nib v j<16
    · simpa only [hsign,decide_true,ite_true,esub] using he.jac.negY
    · simpa only [hsign,decide_false,Bool.false_eq_true,ite_false] using he.jac
  · exact he.z2
  · exact he.z3

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ### `Weierstrass.X86.WinJacChoosePoint`, which only this module used -/

section

/-! ### `Weierstrass.X86.CachedJacField`, which only this module used -/

section

/-! The cached header and tail compute the same Jacobian addition formula. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.CachedJac
open VG VG.Impl.Weierstrass VG.Impl.Weierstrass.X86

def headN : List FOp :=
  [.mul 0 13 13,.mul 2 11 17,.mul 3 14 0,.mul 4 12 18,
   .mul 5 15 13,.mul 5 5 0,.sub 3 3 2,.sub 5 5 4]

def rename (n : Nat) (S : RcbSlots) (p q o : Pt) (dst i : Nat) : Nat :=
  if i=17 then dst else if i=18 then dst+8*n else rcbσ S p q o i

theorem rename_inj {n : Nat} {S : RcbSlots} {p q o : Pt} {dst : Nat}
    (hA : RcbApart S p q o) (h2 : dst∉rcbW S o) (h3 : dst+8*n∉rcbW S o)
    {w : Nat} (hw : w<9) (y : Nat) (he : rename n S p q o dst y=rename n S p q o dst w) : y=w := by
  obtain hn17 : w≠17 := by omega_using [hw]
  obtain hn18 : w≠18 := by omega_using [hw]
  simp only [rename,hn17,hn18,ite_false] at he
  split at he
  · exact False.elim (h2 (he.symm ▸ rcbσ_out S p q o hw))
  · split at he
    · exact False.elim (h3 (he.symm ▸ rcbσ_out S p q o hw))
    · exact hA.inj hw y he

theorem head_eq (n : Nat) (S : RcbSlots) (p q o : Pt) (dst : Nat) :
    Impl.Weierstrass.X86.CachedJac.head n S p q dst=headN.map (FOp.rename (rename n S p q o dst)) := rfl

theorem tail_eq (n : Nat) (S : RcbSlots) (p q o : Pt) (dst : Nat) :
    jacTail S p q o=jacTailN.map (FOp.rename (rename n S p q o dst)) := rfl

theorem rename_out (n : Nat) (S : RcbSlots) (p q o : Pt) (dst i : Nat) (hi : i<9) :
    rename n S p q o dst i∈rcbW S o := by
  simp only [rename,show i≠17 from by omega_using [hi],show i≠18 from by omega_using [hi],ite_false]
  exact rcbσ_out S p q o hi

theorem rename_mem (n : Nat) (S : RcbSlots) (p q o : Pt) (dst i : Nat) :
    rename n S p q o dst i∈(rcbW S o++rcbR S p q)++[dst,dst+8*n] := by
  unfold rename
  split
  · simp
  · split
    · simp
    · exact List.mem_append_left _ (rcbσ_mem S p q o i)

theorem slots {n : Nat} {N : List FOp} {S : RcbSlots} {p q o : Pt} {dst : Nat} :
    ∀ op∈N.map (FOp.rename (rename n S p q o dst)),∀ x∈op.out::op.ins,
      x∈(rcbW S o++rcbR S p q)++[dst,dst+8*n] := by
  intro op hop
  obtain ⟨op',_,rfl⟩ := List.mem_map.mp hop
  cases op' <;> simp only [FOp.rename,FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,
    or_false] <;> rintro x (rfl|rfl|rfl) <;> exact rename_mem ..

theorem out {n : Nat} {N : List FOp} (hN : ∀ op∈N,op.out<9) {S : RcbSlots} {p q o : Pt} {dst : Nat}
    {op : FOp} (hop : op∈N.map (FOp.rename (rename n S p q o dst))) : op.out∈rcbW S o := by
  obtain ⟨op',hop',rfl⟩ := List.mem_map.mp hop
  rw [FOp.out_rename]
  exact rename_out n S p q o dst _ (hN op' hop')

theorem full_values {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F)
    (h2 : E 17=E 16*E 16) (h3 : E 18=E 17*E 16) :
    (runOps (headN++jacTailN) E 6,runOps (headN++jacTailN) E 7,runOps (headN++jacTailN) E 8)=
      jacAddF (E 11) (E 12) (E 13) (E 14) (E 15) (E 16) := by
  simp only [headN,jacTailN,jacTail,List.cons_append,List.nil_append,
    runOps,List.foldl_cons,List.foldl_nil,FOp.run,Fun.update_apply,↓reduceIte,Nat.reduceEqDiff]
  simp only [h3,h2,jacAddF,Prod.mk.injEq]
  constructor
  · grind
  constructor <;> grind

theorem full_run {F : Type _} [Lean.Grind.CommRing F] {n : Nat} {S : RcbSlots} {p q o : Pt} {dst : Nat}
    (hA : RcbApart S p q o) (h2a : dst∉rcbW S o) (h3a : dst+8*n∉rcbW S o)
    (E : Nat → F) (h2 : E dst=E q.z*E q.z) (h3 : E (dst+8*n)=E dst*E q.z) :
    let ops := Impl.Weierstrass.X86.CachedJac.head n S p q dst++jacTail S p q o
    (runOps ops E o.x,runOps ops E o.y,runOps ops E o.z)=
      jacAddF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) := by
  dsimp only
  rw [head_eq n S p q o dst,tail_eq n S p q o dst,←List.map_append]
  obtain he := runOps_rename (rename n S p q o dst) (headN++jacTailN) E
    (fun op hop => rename_inj hA h2a h3a
      ((show ∀ op∈headN++jacTailN,op.out<9 by decide) op hop))
  exact (congr (congrArg Prod.mk (congrFun he 6))
    (congr (congrArg Prod.mk (congrFun he 7)) (congrFun he 8))).trans
      (full_values (fun i => E (rename n S p q o dst i)) h2 h3)

end VG.Proof.Weierstrass.X86.CachedJac

end

end

/-! ## `WinJacAdd` -/

@[expose] public section

section

/-! The secret-scalar loop's cached-power Jacobian addition. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86

theorem cadd_ok {K : JacWinCfg} {base : Addr} {size wk m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay K.M size Sl) (hW : WkOk K.F K.M m size wk Sl)
    (hm : UnitMod m (2^(64*K.M.n))) (hA : RcbApart K.S K.R K.E K.D)
    (h2a : K.z2∉rcbW K.S K.D) (h3a : K.z3∉rcbW K.S K.D)
    (hSl : ∀ x∈(rcbW K.S K.D++rcbR K.S K.R K.E)++[K.z2,K.z3],Sl x)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv K.M base size m Sl V E s)
    (hV : ∀ x∈rcbR K.S K.R K.E++[K.z2,K.z3],x∈V)
    (h2 : E K.z2=E K.E.z*E K.E.z) (h3 : E K.z3=E K.z2*E K.E.z) (h0 : Mont.mulDepth K.F = 0) :
    WP isa (fprog K.F K.addOps) s fun t =>
      ProgKeep K.M base wk (rcbW K.S K.D) s t ∧
      Inv K.M base size m Sl ([K.D.x,K.D.y,K.D.z]++V) (runOps K.addOps E) t ∧
      (runOps K.addOps E K.D.x,runOps K.addOps E K.D.y,runOps K.addOps E K.D.z)=
        jacAddF (E K.R.x) (E K.R.y) (E K.R.z) (E K.E.x) (E K.E.y) (E K.E.z) := by
  obtain e3 : K.z2+8*4=K.z3 := by simp only [JacWinCfg.z2,JacWinCfg.z3,Nat.add_assoc]
  obtain eqops : K.addOps=(CachedJac.headN++jacTailN).map
      (FOp.rename (CachedJac.rename 4 K.S K.R K.E K.D K.z2)) := by
    rw [JacWinCfg.addOps,JacWinCfg.addHead,CachedJac.head_eq 4 K.S K.R K.E K.D K.z2,
      CachedJac.tail_eq 4 K.S K.R K.E K.D K.z2,List.map_append]
  obtain hr : readsOk K.addOps V=true := by
    rw [eqops]
    refine readsOk_mono (readsOk_rename (CachedJac.rename 4 K.S K.R K.E K.D K.z2)
      (show readsOk (CachedJac.headN++jacTailN) [9,10,11,12,13,14,15,16,17,18]=true by decide)) ?_
    simpa [CachedJac.rename,rcbσ,rcbW,rcbR,e3] using hV
  obtain hs : ∀ op∈K.addOps,∀ x∈op.out::op.ins,Sl x := by
    rw [eqops]
    intro op hop x hx
    apply hSl x
    simpa only [e3] using CachedJac.slots op hop x hx
  refine WP.mono (fprog_ok hL hW hm _ (hI.depth h0.symm) hs hr) fun t ⟨kt,it⟩ => ⟨kt.mono ?_,(it.depth h0).sub ?_,?_⟩
  · intro x hx
    obtain ⟨op,hop,rfl⟩ := List.mem_map.mp hx
    rw [eqops] at hop
    exact CachedJac.out (show ∀ op∈CachedJac.headN++jacTailN,op.out<9 by decide) hop
  · intro x hx
    rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx|hx
    · right
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [JacWinCfg.addOps,jacTail,FOp.out]
    · exact Or.inl hx
  · exact CachedJac.full_run hA h2a (by rw [e3]; exact h3a) E h2 (by rw [e3]; exact h3)

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacAddLayout` -/

section

/-! Separate the accumulator, selected point, and addition output. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem rcb_D_work (K : JacWinCfg) : ∀ x∈rcbW K.S K.D,x∈work K := by
  intro x hx
  simp only [rcbW,work,temps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  grind

theorem add_apart {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    RcbApart K.S K.R K.E K.D ∧ K.z2∉rcbW K.S K.D ∧ K.z3∉rcbW K.S K.D := by
  have nd := hL.nd
  obtain ar := hL.readonly K.S.a (by simp [ro])
  obtain br := hL.readonly K.S.b3 (by simp [ro])
  simp only [work,temps,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at nd ar br
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    simp only [rcbW,rcbR,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,forall_eq_or_imp,forall_eq] <;> grind

theorem point_nd {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk)
    {p : Pt} (hp : p=K.R ∨ p=K.D ∨ p=K.E) : (jacCoords p).Nodup := by
  rcases hp with rfl|rfl|rfl
  all_goals
    apply List.Nodup.sublist (l₂:=work K) _ hL.nd
    simp only [jacCoords,work,temps,List.cons_append,List.nil_append]
    repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons

theorem points_apart {K : JacWinCfg} {size wk : Nat} (hL : Layout K size wk) :
    (∀ x∈jacCoords K.D,∀ y∈jacCoords K.E,x≠y) ∧
    (∀ x∈jacCoords K.R,∀ y∈jacCoords K.D,x≠y) := by
  have hn := hL.nd
  simp only [work,temps,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at hn
  constructor <;> simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] <;> grind

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacChoosePoint` -/

section

/-! Branchless point selection, with canonical fields and its memory environment. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem choose_point_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr}
    {size wk m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {o a : Pt} (ho : (jacCoords o).Nodup)
    (hd : ∀ x∈jacCoords o,∀ y∈jacCoords a,x≠y)
    (hv : ∀ x∈jacCoords o++jacCoords a,x∈V) (c : Bool) (hc : s.gpr .ecx=bmask c) :
    WP isa (.block (selPt M.n o a o)) s fun t => ∃ E',
      ProgKeep M base wk (jacCoords o) s t ∧
      Inv M base size m Sl (jacCoords o++V) E' t ∧
      (E' o.x,E' o.y,E' o.z)=(if c then (E o.x,E o.y,E o.z) else (E a.x,E a.y,E a.z)) := by
  have os (x : Nat) (hx : x∈jacCoords o) : Sl x := hI.sl x (hv x (List.mem_append_left _ hx))
  have as (x : Nat) (hx : x∈jacCoords a) : Sl x := hI.sl x (hv x (List.mem_append_right _ hx))
  have ho' := ho
  simp only [jacCoords,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ho'
  obtain hin : ∀ x∈[o.x,o.y,o.z,a.x,a.y,a.z],x+8*M.n≤size := by
    intro x hx; exact hL.le x (hI.sl x (hv x hx))
  obtain hoo := And.intro (hL.apart o.x o.y (os _ (by simp [jacCoords])) (os _ (by simp [jacCoords])) ho'.1.1)
    (And.intro (hL.apart o.x o.z (os _ (by simp [jacCoords])) (os _ (by simp [jacCoords])) ho'.1.2)
      (hL.apart o.y o.z (os _ (by simp [jacCoords])) (os _ (by simp [jacCoords])) ho'.2.1))
  refine WP.mono (selPtKeep_ok hI.scr c hc hin hoo
    (fun x hx y hy => hL.apart x y (os x hx) (as y hy) (hd x hx y hy))) fun t ⟨ex,ey,ez,kt,ut⟩ => ?_
  obtain hk : ProgKeep M base wk (jacCoords o) s t := by
    refine ⟨fun r hr => kt.gpr r (fun he => hr (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> simp [clob])),kt.rd,kt.wr,?_⟩
    intro x hx
    apply ut x
    · exact hx (o.x,8*M.n) (by simp [progW,jacCoords])
    · exact hx (o.y,8*M.n) (by simp [progW,jacCoords])
    · exact hx (o.z,8*M.n) (by simp [progW,jacCoords])
  obtain hl : ∀ x∈jacCoords o,wordsVal t.mem base x M.n<m := by
    intro x hx
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · rw [ex]; cases c <;> exact hI.lt _ (hv _ (by simp [jacCoords]))
    · rw [ey]; cases c <;> exact hI.lt _ (hv _ (by simp [jacCoords]))
    · rw [ez]; cases c <;> exact hI.lt _ (hv _ (by simp [jacCoords]))
  refine ⟨_,hk,hI.of_progKeep hL hW hk os hl,?_⟩
  rw [ex,ey,ez]
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    rw [hI.val _ (hv _ (by simp [jacCoords])),hI.val _ (hv _ (by simp [jacCoords])),
      hI.val _ (hv _ (by simp [jacCoords]))]

theorem nz_field_ok {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hm : UnitMod m (2^(64*M.n))) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hi : Inv M base size m Sl V E s) {z : Nat} (hz : z∈V) :
    WP isa (.block (nzMask M.n z)) s fun t =>
      t.gpr .ecx=bmask (decide (E z≠0)) ∧ Inv M base size m Sl V E t ∧ ProgKeep M base wk [] s t := by
  refine WP.mono (nzMask_ok hi.scr hi.mod.n0 (hL.le z (hi.sl z hz))) fun t ⟨ct,kt⟩ =>
    ⟨?_,hi.of_keeps kt (by decide),keep_of_ckeeps (kt.mono (by decide))⟩
  obtain he := toM_eq_zero_iff hm (hi.lt z hz)
  rw [hi.val z hz] at he
  exact ct.trans (congrArg bmask (decide_eq_decide.mpr (not_congr he.symm)))

end VG.Proof.Weierstrass.X86.JWin

end

end

end

/-! ### `Weierstrass.X86.WinJacAddMath`, which only this module used -/

section

/-! The two branchless selections make each nonexceptional window addition total. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG Spec.Weierstrass

def addResult {C : Curve} (a : Nat) (R E : Fe C × Fe C × Fe C) : Fe C × Fe C × Fe C :=
  if a=0 then R else if R.2.2=0 then E else jacAddF R.1 R.2.1 R.2.2 E.1 E.2.1 E.2.2

theorem winPt_ne {C : Curve} (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P=true)
    (hP0 : P≠.infinity) (hn : 17≤C.n) {v j : Nat} (ha : magH 16 (Window5.nib v j)≠0) :
    Window5.winPt C P v j≠.infinity := by
  obtain hb : magH 16 (Window5.nib v j)≤16 := magH_le (Nat.mod_lt _ (by decide))
  obtain hm := Window5.mul_ne_infinity hO hP hP0 (by omega_using [ha] : 1≤magH 16 (Window5.nib v j)) (by omega_using [hn, hb])
  rw [Window5.winPt_mag]
  split
  · cases hp : mul (magH 16 (Window5.nib v j)) P with
    | infinity => exact False.elim (hm hp)
    | affine x y => intro he; cases he
  · exact hm

theorem add_result_ok {C : Curve} (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity)
    (hn17 : C.n%32=17) (hn64 : 64≤C.n) {k J j : Nat} (hk : k<C.n) (hj : j<J)
    {R E : Fe C × Fe C × Fe C}
    (hR : InvJ C R.1 R.2.1 R.2.2 (mul (32*Window5.winE (k+16*Window5.geom J) J (j+1)) P))
    (hE : InvJ C E.1 E.2.1 E.2.2 (Window5.winPt C P (k+16*Window5.geom J) j)) :
    let t := addResult (magH 16 (Window5.nib (k+16*Window5.geom J) j)) R E
    InvJ C t.1 t.2.1 t.2.2 (mul (Window5.winE (k+16*Window5.geom J) J j) P) := by
  obtain he := Window5.win_add hC hP (k:=k+16*Window5.geom J) (Nat.le_add_left _ _) hj
  dsimp only [addResult]
  split
  next hz =>
    rw [Window5.winPt_zero hz] at he
    obtain he' : mul (32*Window5.winE (k+16*Window5.geom J) J (j+1)) P =
        mul (Window5.winE (k+16*Window5.geom J) J j) P := by
      cases hp : mul (32*Window5.winE (k+16*Window5.geom J) J (j+1)) P <;>
        simpa only [hp,Spec.Weierstrass.add] using he
    rw [←he']; exact hR
  next hz =>
    split
    next rz =>
      rw [(hR.z_zero_iff hC).mp rz] at he
      rw [←he]; exact hE
    next rz =>
      obtain ez : E.2.2≠0 := fun he => winPt_ne hO hP hP0 (by omega_using [hn17]) hz ((hE.z_zero_iff hC).mp he)
      obtain he1 : 1≤Window5.winE (k+16*Window5.geom J) J (j+1) := by
        by_contra he1
        obtain he0 : Window5.winE (k+16*Window5.geom J) J (j+1)=0 := by omega_using [he1]
        apply rz
        apply (hR.z_zero_iff hC).mpr
        rw [he0,Nat.mul_zero,Window5.mul_zero_pt]
      obtain noexc := Window5.loop_noexc hC hO hP hP0 (Nat.le_of_eq hn17.symm) hn64 hk hj he1
      obtain hp := hC.onCurve_mul hP (32*Window5.winE (k+16*Window5.geom J) J (j+1))
      obtain hq := Window5.onCurve_winPt hC hP (k+16*Window5.geom J) j
      obtain hh : E.1*(R.2.2*R.2.2)-R.1*(E.2.2*E.2.2)≠0 := by
        intro hh
        by_cases hy : E.2.1*R.2.2*(R.2.2*R.2.2)-R.2.1*E.2.2*(E.2.2*E.2.2)=0
        · exact noexc.1 (hR.same hC hE rz ez hh hy)
        · exact noexc.2 (hR.opposite hC hp hq hE rz ez hh hy)
      rw [←he]
      exact hR.add_ne hC ha hp hq hE rz ez hh

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ### `Weierstrass.X86.WinJacFinish`, which only this module used -/

section

/-! One final conversion from Jacobian to homogeneous coordinates. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86
  VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem finish_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k e : Nat}
    (hL : Layout K size wk) (hAcc : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (hOne : K.one<C.p)
    (hOneM : toM C.p (2^(64*K.M.n)) K.one=1)
    {P : Point C} {s₀ s : State} (h : Accum K C base size wk P k s₀ e s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hz : wordsVal s₀.mem base K.zero K.M.n=0) :
    WP isa K.finish s fun t =>
      ProgKeep K.M base wk (work K) s t ∧ ModOkW K.M size C.p t.mem base ∧
      (∀ x∈jacCoords K.R,wordsVal t.mem base x K.M.n<C.p) ∧
      (k<C.n → Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y)
        (tmv C K.M.n base t K.R.z) (mul e P)) := by
  obtain hi := h.inv hL hAcc hro
  obtain vr0 : ∀ x∈jacCoords K.R,x∈ro K++[K.R.x,K.R.y,K.R.z] := fun _ hx => List.mem_append_right _ hx
  obtain zero : wordsVal s.mem base K.zero K.M.n=0 := by
    rw [h.frame.ro hL hAcc (by simp [ro])]; exact hz
  obtain wr : ∀ x∈jacCoords K.R,x∈work K := by
    intro x hx; simp only [jacCoords,work,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; grind
  obtain sl : ∀ x∈jacCoords K.R,x∈slots K := fun x hx => List.mem_append_right _ (wr x hx)
  obtain lt := fun x hx => hi.lt x (vr0 x hx)
  have hn := hL.nd
  simp only [work,temps,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at hn
  obtain hxy : K.R.x≠K.R.y := by grind
  obtain hzy : K.R.z≠K.R.y := by grind
  obtain hpn := wordsVal_lt s.mem base K.M.mo K.M.n
  rw [hi.mod.val] at hpn
  obtain hzero : K.zero∈slots K := List.mem_append_left _ (by simp [ro])
  obtain hy0 := hL.lay.apart K.R.y K.zero (sl _ (by simp [jacCoords])) hzero
    (fun he => hL.readonly K.zero (by simp [ro]) (he ▸ wr _ (by simp [jacCoords])))
  unfold JacWinCfg.finish
  apply WP.seq
  refine WP.mono (outFix_ok K.tc hi.scr (by change 1≤K.M.n; rw [hL.n]; decide)
    (Nat.lt_trans hOne hpn) (hL.lay.le _ (sl K.R.y (by simp [jacCoords])))
    (hL.lay.le _ (sl K.R.z (by simp [jacCoords]))) (hL.lay.le _ hzero) hy0 zero)
    fun a ⟨ya,ka,oa⟩ => ?_
  simp only [JacWinCfg.tc] at ya oa
  obtain pa : ProgKeep K.M base wk [K.R.y] s a :=
    ⟨fun r hr => ka.gpr r (fun he => hr (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> simp [clob])),ka.rd,ka.wr,
      Outs.of_outside oa (by simp [progW])⟩
  obtain la : wordsVal a.mem base K.R.y K.M.n<C.p := by
    rw [ya]
    by_cases hz : wordsVal s.mem base K.R.z K.M.n=0
    · simpa only [hz,↓reduceIte] using hOne
    · simpa only [hz,↓reduceIte] using lt K.R.y (by simp [jacCoords])
  obtain ey : toM C.p (2^(64*K.M.n)) (wordsVal a.mem base K.R.y K.M.n)=
      if tmv C K.M.n base s K.R.z=0 then 1 else tmv C K.M.n base s K.R.y := by
    rw [ya]
    by_cases hz : wordsVal s.mem base K.R.z K.M.n=0
    · have hz' : tmv C K.M.n base s K.R.z=0 := by unfold tmv; rw [hz,toM_zero]
      simp only [hz,hz',↓reduceIte]; exact hOneM
    · have hz' : tmv C K.M.n base s K.R.z≠0 := fun he =>
        hz ((toM_eq_zero_iff hm (lt _ (by simp [jacCoords]))).mp he)
      simp only [hz,hz',↓reduceIte]
  let E := Fun.update (tmv C K.M.n base s) K.R.y
    (if tmv C K.M.n base s K.R.z=0 then 1 else tmv C K.M.n base s K.R.y)
  obtain ia : Inv K.M base size C.p (·∈slots K) (jacCoords K.R) E a :=
    (hi.update hL.lay hAcc (sl _ (by simp [jacCoords])) pa la ey).sub
      (fun x hx => List.mem_cons_of_mem _ (vr0 x hx))
  obtain opsSl : ∀ op∈K.tc.outOps,∀ x∈op.out::op.ins,x∈slots K := by
    intro op hop x hx
    apply List.mem_append_right
    simp only [TCombCfg.outOps,JacWinCfg.tc,List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|rfl|rfl <;>
      simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
      rcases hx with rfl|rfl|rfl <;> simp [work,temps]
  refine WP.mono (fprog_ok hL.lay hAcc hm K.tc.outOps (ia.depth hL.dep0.symm) opsSl
    (by simp [readsOk,TCombCfg.outOps,JacWinCfg.tc,jacCoords,FOp.ins,FOp.out])) fun t ⟨pt,it⟩ => ?_
  replace it := it.depth hL.dep0
  obtain vr : ∀ x∈jacCoords K.R,x∈validAfter K.tc.outOps (jacCoords K.R) :=
    fun x hx => (mem_validAfter _ _).mpr (Or.inl hx)
  refine ⟨(pa.mono (by intro x hx; rw [List.mem_singleton.mp hx]; exact wr _ (by simp [jacCoords]))).trans
    (pt.mono (by
      intro x hx
      simp only [TCombCfg.outOps,JacWinCfg.tc,FOp.out,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [work,temps])),it.mod,fun x hx => it.lt x (vr x hx),?_⟩
  intro hk
  obtain ev : ∀ x∈jacCoords K.R,tmv C K.M.n base t x=runOps K.tc.outOps E x :=
    fun x hx => it.val x (vr x hx)
  rw [ev _ (by simp [jacCoords]),ev _ (by simp [jacCoords]),ev _ (by simp [jacCoords])]
  obtain hxt : K.R.x≠K.S.t0 := by grind
  obtain hzt : K.R.z≠K.S.t0 := by grind
  obtain hxz : K.R.x≠K.R.z := by grind
  obtain hyt : K.R.y≠K.S.t0 := by grind
  simp only [TCombCfg.outOps,JacWinCfg.tc,runOps,List.foldl_cons,List.foldl_nil,FOp.run,Fun.update_apply,
    hxt,hzt,hxz,hyt,hzy.symm,hxz.symm,hxt.symm,hxy.symm,ite_true,ite_false]
  simp only [E,Fun.update_of_ne hxy,Fun.update_of_ne hzy,Fun.update_self]
  exact InvJ.out hC (h.point hk)

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ### `Weierstrass.X86.WinJacRead`, which only this module used -/

section

/-! Read a signed-window magnitude and scan both packed tables. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem read_fields_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk v j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    {P : Point C} {s₀ s : State} (h : Frame K C base size wk s₀ s)
    (ht : Table K C base P 16 s)
    (hj : j<52) (hc : s.gpr .esi=BitVec.ofNat 32 j)
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if v.testBit i then 1 else 0) :
    WP isa K.digitSelect s fun t =>
      Entry K C base (mul (magH 16 (Window5.nib v j)) P) t ∧
      ProgKeep K.M base wk (coords K) s t ∧ t.gpr .esi=BitVec.ofNat 32 j := by
  obtain hs : K.bits+260≤size := by have := hL.bits; have := hL.table; omega_arith
  obtain bits : ∀ i<260,s.mem (off base (K.bits+i))=if v.testBit i then 1 else 0 := by
    intro i hi; rw [h.bits hL hi]; exact hb i hi
  unfold JacWinCfg.digitSelect
  refine WP.seq (WP.mono (digit_ok K.tc h.scr (k:=v) (N:=260) (by change 1≤5; decide) (by change 5<9; decide)
    (by change 5*j+5≤260; omega_using [hj]) hs hc bits) fun a ⟨_,ma,ka⟩ => ?_)
  obtain kp : ProgKeep K.M base wk [] s a := keep_of_ckeeps (ka.mono (by decide))
  obtain ac := h.field hL hW kp (by simp)
  obtain ea : a.gpr .ebx=BitVec.ofNat 32 (magH 16 (Window5.nib v j)) := by
    simpa only [JacWinCfg.tc,TCombCfg.H,Window5.combWin_five] using ma
  obtain mag : magH 16 (Window5.nib v j)≤16 := magH_le (by
    have := Nat.mod_lt (v/32^j) (show 0<32 by decide)
    change Window5.nib v j<2*16
    exact this)
  refine WP.mono (select_entry_ok hL ac.scr mag ea (ht.field_keep hL h.scr kp (by simp) (by decide))) fun t ⟨pt,kt⟩ => ?_
  refine ⟨pt,(kp.mono (by simp)).trans kt,?_⟩
  exact (kt.gpr _ (by decide)).trans ((ka.1 _ (by decide)).trans hc)

end VG.Proof.Weierstrass.X86.JWin

end

end

/-! ## `WinJacFirst` -/

@[expose] public section

section

/-! Seed the accumulator from the top signed digit, avoiding five doublings. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem first_value {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P=true)
    {v J : Nat} (hJ : 1≤J) (hlo : 16*Window5.geom J≤v) (hhi : v<32^J) :
    Window5.winPt C P v (J-1)=mul (Window5.winE v J (J-1)) P := by
  obtain he := Window5.win_add hC hP hlo (show J-1<J by omega_arith)
  rw [show J-1+1=J by omega_arith,Window5.winE_top hhi,Nat.mul_zero,Window5.mul_zero_pt] at he
  exact he

theorem first_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k v : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) {P : Point C} (hP : onCurve C P=true)
    {s₀ s : State} (hf : Frame K C base size wk s₀ s) (ht : Table K C base P 16 s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hz : tmv C K.M.n base s₀ K.zero=0)
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if v.testBit i then 1 else 0)
    (hlo : 16*Window5.geom K.J≤v) (hhi : v<32^K.J) :
    WP isa K.first s fun t => Accum K C base size wk P k s₀ (Window5.winE v K.J (K.J-1)) t ∧
      t.gpr .esi=BitVec.ofNat 32 (K.J-1) := by
  unfold JacWinCfg.first
  refine WP.seq (WP.mono (mov_counter_ok s (K.J-1)) fun a ⟨ca,ka⟩ => ?_)
  apply WP.seq
  obtain fa := hf.keeps ka
  obtain ta : Table K C base P 16 a := fun m h1 hm => (ht m h1 hm).congr fun _ _ => by rw [ka.2.1]
  obtain hj : K.J-1<52 := by have := hL.J; omega_arith
  refine WP.mono (read_fields_ok hL hW fa ta hj ca hb) fun b ⟨pb,kb,cb⟩ => ?_
  obtain fb := fa.field hL hW kb (coords_work K)
  obtain tb := ta.field_keep hL fa.scr kb (coords_work K) (by decide)
  apply WP.seq
  refine WP.mono (neg_fields_ok hL hW hm fb pb hro hz hj cb hb) fun c ⟨pc,kc,cc⟩ => ?_
  obtain nw : ∀ x∈[K.neg,K.E.y],x∈work K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [work]
  obtain fc := fb.field hL hW kc nw
  obtain tc := tb.field_keep hL fb.scr kc nw (by decide)
  obtain ic := fc.inv_entry hL hW hro pc
  obtain hn : (jacCoords K.R).Nodup := by
    apply List.Nodup.sublist (l₂:=rcbW K.S K.R) _ (rcb_R_nd hL)
    simp only [jacCoords,rcbW]
    repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
  obtain rwk : ∀ x∈jacCoords K.R,x∈work K := by
    intro x hx
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [work]
  obtain ev : ∀ x∈jacCoords K.E,x∈ro K++coords K := by
    intro x hx
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [coords]
  obtain sep : ∀ x∈jacCoords K.E,∀ y∈jacCoords K.R,x≠y := by
    intro x hx y hy he
    apply entry_apart_R hL y hy
    rw [←he]
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [coords]
  rw [←hL.n]
  refine WP.mono (copyPointFields_ok hL.lay hW hn sep
    (fun x hx => List.mem_append_right _ (rwk x hx)) ic ev) fun t ⟨et,kt,it,vt⟩ => ?_
  refine ⟨⟨fc.field hL hW kt rwk,tc.field_keep hL fc.scr kt rwk (by decide),
    fun x hx => it.lt x (List.mem_append_left _ hx),?_⟩,(kt.gpr _ (by decide)).trans cc⟩
  intro _
  apply it.point_tmv (fun _ hx => List.mem_append_left _ hx)
  simp only [Prod.mk.injEq] at vt
  rw [vt.1,vt.2.1,vt.2.2]
  have jp := pc.jac
  obtain he : (if Window5.nib v (K.J-1)<16 then negPt (mul (magH 16 (Window5.nib v (K.J-1))) P)
      else mul (magH 16 (Window5.nib v (K.J-1))) P)=Window5.winPt C P v (K.J-1) := by
    simpa using (Window5.winPt_mag P v (K.J-1)).symm
  rw [he,first_value hC hP (by have := hL.J; omega_arith) hlo hhi] at jp
  exact jp

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacRepair` -/

section

/-! Branchless corrections for a zero accumulator or zero signed digit. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem repair_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk v j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv K.M base size C.p (·∈slots K) V E s)
    (hv : ∀ x∈jacCoords K.R++jacCoords K.D++jacCoords K.E,x∈V)
    (hj : j<52) (hc : s.gpr .esi=BitVec.ofNat 32 j)
    (hb : ∀ i<260,s.mem (off base (K.bits+i))=if v.testBit i then 1 else 0) :
    WP isa (.block (nzMask 4 K.R.z++selPt 4 K.D K.E K.D++K.tc.digit++eqMask 0++selPt 4 K.R K.D K.R))
      s fun t => ∃ E', ProgKeep K.M base wk (jacCoords K.D++jacCoords K.R) s t ∧
      Inv K.M base size C.p (·∈slots K) (jacCoords K.R++(jacCoords K.D++V)) E' t ∧
      (E' K.R.x,E' K.R.y,E' K.R.z)=
        (if magH 16 (Window5.nib v j)=0 then (E K.R.x,E K.R.y,E K.R.z)
         else if E K.R.z=0 then (E K.E.x,E K.E.y,E K.E.z) else (E K.D.x,E K.D.y,E K.D.z)) := by
  obtain vr : ∀ x∈jacCoords K.R,x∈V := fun x hx => hv x (List.mem_append_left _ (List.mem_append_left _ hx))
  obtain vd : ∀ x∈jacCoords K.D,x∈V := fun x hx => hv x (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ve : ∀ x∈jacCoords K.E,x∈V := fun x hx => hv x (List.mem_append_right _ hx)
  obtain dw : ∀ x∈jacCoords K.D,x∈work K := by
    intro x hx
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [work]
  obtain rwk : ∀ x∈jacCoords K.R,x∈work K := by
    intro x hx
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [work]
  rw [List.append_assoc,List.append_assoc,List.append_assoc,WP.block_append_iff]
  obtain hmz := nz_field_ok (wk:=wk) hL.lay hm hi (vr K.R.z (by simp [jacCoords]))
  rw [hL.n] at hmz
  refine WP.mono hmz fun a ⟨ca,ia,ka⟩ => ?_
  rw [WP.block_append_iff,←hL.n]
  refine WP.mono (choose_point_ok hL.lay hW ia (point_nd hL (Or.inr (Or.inl rfl))) (points_apart hL).1
    (fun x hx => (List.mem_append.mp hx).elim (vd x) (ve x))
    (decide (E K.R.z≠0)) ca) fun b ⟨eb,kb,ib,ebd⟩ => ?_
  obtain kab : ProgKeep K.M base wk (jacCoords K.D) s b := (ka.mono (by simp)).trans kb
  obtain fb := (Frame.refl hi.scr hi.mod).field hL hW kab dw
  obtain bs : ∀ i<260,b.mem (off base (K.bits+i))=if v.testBit i then 1 else 0 := by
    intro i hi; rw [fb.bits hL hi]; exact hb i hi
  obtain hbs : K.bits+260≤size := by have := hL.bits; have := hL.table; omega_arith
  obtain cb : b.gpr .esi=BitVec.ofNat 32 j := (kab.gpr _ (by decide)).trans hc
  have er (x : Nat) (hx : x∈jacCoords K.R) : eb x=E x :=
    value_after hL.lay hW hi ib kab (fun x hx => List.mem_append_right _ (dw x hx))
      (vr x hx) (List.mem_append_right _ (vr x hx)) (fun hd => (points_apart hL).2 x hx x hd rfl)
  rw [WP.block_append_iff]
  refine WP.mono (digit_ok K.tc ib.scr (k:=v) (N:=260) (by change 1≤5; decide) (by change 5<9; decide)
    (by change 5*j+5≤260; omega_arith) hbs cb bs) fun c ⟨_,mc,kc⟩ => ?_
  obtain cm : c.gpr .ebx=BitVec.ofNat 32 (magH 16 (Window5.nib v j)) := by
    simpa only [JacWinCfg.tc,TCombCfg.H,Window5.combWin_five] using mc
  obtain mag : magH 16 (Window5.nib v j)≤16 := magH_le (Nat.mod_lt _ (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (eqMask_ok c (by decide) (by omega_arith) cm) fun d ⟨cd,kd,_⟩ => ?_
  obtain kcd : CKeeps clob b d := (kc.mono (by decide)).trans (kd.mono (by decide))
  obtain id := ib.of_keeps kcd (by decide)
  refine WP.mono (choose_point_ok hL.lay hW id (point_nd hL (Or.inl rfl)) (points_apart hL).2
    (fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_right _ (vr x hx))
      (fun hx => List.mem_append_left _ hx)) (decide (magH 16 (Window5.nib v j)=0)) cd)
    fun t ⟨et,kt,it,etr⟩ => ?_
  obtain kk : ProgKeep K.M base wk (jacCoords K.D++jacCoords K.R) s t :=
    (kab.mono (fun _ hx => List.mem_append_left _ hx)).trans
      (((keep_of_ckeeps kcd).mono (by simp)).trans (kt.mono (fun _ hx => List.mem_append_right _ hx)))
  refine ⟨et,kk,it,?_⟩
  rw [etr,er _ (by simp [jacCoords]),er _ (by simp [jacCoords]),er _ (by simp [jacCoords]),ebd]
  by_cases hz : magH 16 (Window5.nib v j)=0
  · simp only [hz,decide_true,ite_true]
  · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
    by_cases he : E K.R.z=0 <;> simp [he]

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacAddStep` -/

section

/-! Cached addition and both branchless corrections for one signed digit. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem add_step_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity) (hn17 : C.n%32=17) (hn64 : 64≤C.n)
    {s₀ s : State} (h : Accum K C base size wk P k s₀
      (32*Window5.winE (k+16*Window5.geom K.J) K.J (j+1)) s)
    (he : Entry K C base (Window5.winPt C P (k+16*Window5.geom K.J) j) s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p) (hj : j<K.J)
    (hc : s.gpr .esi=BitVec.ofNat 32 j)
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if (k+16*Window5.geom K.J).testBit i then 1 else 0) :
    WP isa (.seq (fprog K.F K.addOps) (.block
      (nzMask 4 K.R.z++selPt 4 K.D K.E K.D++K.tc.digit++eqMask 0++selPt 4 K.R K.D K.R))) s fun t =>
      Accum K C base size wk P k s₀ (Window5.winE (k+16*Window5.geom K.J) K.J j) t ∧
      t.gpr .esi=BitVec.ofNat 32 j := by
  obtain hi := h.inv_entry hL hW hro he
  obtain hA := add_apart hL
  obtain sl : ∀ x∈(rcbW K.S K.D++rcbR K.S K.R K.E)++[K.z2,K.z3],x∈slots K := by
    intro x hx
    simp only [rcbW,rcbR,slots,ro,work,temps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  obtain hv : ∀ x∈rcbR K.S K.R K.E++[K.z2,K.z3],x∈(ro K++[K.R.x,K.R.y,K.R.z])++coords K := by
    intro x hx
    simp only [rcbR,ro,coords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  apply WP.seq
  refine WP.mono (cadd_ok hL.lay hW hm hA.1 hA.2.1 hA.2.2 sl hi hv he.z2 he.z3 hL.dep0)
    fun a ⟨ka,ia,da⟩ => ?_
  obtain fa := h.frame.field hL hW ka (rcb_D_work K)
  obtain ba : ∀ i<260,a.mem (off base (K.bits+i))=if (k+16*Window5.geom K.J).testBit i then 1 else 0 := by
    intro i hi; rw [fa.bits hL hi]; exact hb i hi
  have read (x : Nat) (hx : x∈rcbR K.S K.R K.E) :
      runOps K.addOps (tmv C K.M.n base s) x=tmv C K.M.n base s x :=
    value_after hL.lay hW hi ia ka (fun x hx => List.mem_append_right _ (rcb_D_work K x hx))
      (hv x (List.mem_append_left _ hx))
      (List.mem_append_right _ (hv x (List.mem_append_left _ hx))) (hA.1.apart x hx)
  obtain va : ∀ x∈jacCoords K.R++jacCoords K.D++jacCoords K.E,
      x∈[K.D.x,K.D.y,K.D.z]++((ro K++[K.R.x,K.R.y,K.R.z])++coords K) := by
    intro x hx
    simp only [jacCoords,coords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  refine WP.mono (repair_ok hL hW hm ia va (by have := hL.J; omega_arith)
    ((ka.gpr _ (by decide)).trans hc) ba) fun t ⟨et,kt,it,vt⟩ => ?_
  obtain kw : ∀ x∈jacCoords K.D++jacCoords K.R,x∈work K := by
    intro x hx
    simp only [jacCoords,work,temps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    grind
  refine ⟨⟨fa.field hL hW kt kw,
    (h.table.field_keep hL h.frame.scr ka (rcb_D_work K) (by decide)).field_keep hL ia.scr kt kw (by decide),
    fun x hx => it.lt x (List.mem_append_left _ hx),?_⟩,
    (kt.gpr _ (by decide)).trans ((ka.gpr _ (by decide)).trans hc)⟩
  intro hk
  apply it.point_tmv (fun _ hx => List.mem_append_left _ hx)
  change (fun q : Fe C × Fe C × Fe C => InvJ C q.1 q.2.1 q.2.2
    (mul (Window5.winE (k+16*Window5.geom K.J) K.J j) P)) (et K.R.x,et K.R.y,et K.R.z)
  rw [vt,read _ (by simp [rcbR]),read _ (by simp [rcbR]),read _ (by simp [rcbR]),
    read _ (by simp [rcbR]),read _ (by simp [rcbR]),read _ (by simp [rcbR]),da]
  exact add_result_ok hC ha hO hP hP0 hn17 hn64 hk hj (h.point hk) he.jac

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacStep` -/

section

/-! One full signed-window iteration. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem dec_counter_ok {s : State} {j : Nat} (hc : s.gpr .esi=BitVec.ofNat 32 (j+1)) :
    WP isa (.block [.alu .sub .esi (.imm 1)]) s fun t =>
      t.gpr .esi=BitVec.ofNat 32 j ∧ CKeeps [.esi] s t := by
  obtain he : BitVec.ofNat 32 (j+1)-(1 : BitVec 32)=BitVec.ofNat 32 j := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  crun [hc,he]
  refine ⟨fun r hr => ?_,rfl,rfl,rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_arithFlags,RegUpd.gpr_setReg,hr,ite_false]

theorem test_counter_ok {s : State} {j : Nat} (hj : j<52) (hc : s.gpr .esi=BitVec.ofNat 32 j) :
    WP isa (.block [.alu .test .esi (.reg .esi)]) s fun t =>
      t.zf=some (decide (j=0)) ∧ CKeeps [.esi] s t ∧ t.gpr .esi=BitVec.ofNat 32 j := by
  obtain he : (BitVec.ofNat 32 j==(0 : BitVec 32))=decide (j=0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      have hz : (0 : BitVec 32).toNat=0 := rfl
      omega_arith
    · intro h; subst j; rfl
  crun [hc,BitVec.and_self,RegUpd.zf_arithFlags,he]
  exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem step_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k j : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity) (hn17 : C.n%32=17) (hn64 : 64≤C.n)
    {s₀ s : State} (h : Accum K C base size wk P k s₀
      (Window5.winE (k+16*Window5.geom K.J) K.J (j+1)) s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hz : tmv C K.M.n base s₀ K.zero=0) (hj : j<K.J)
    (hc : s.gpr .esi=BitVec.ofNat 32 (j+1))
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if (k+16*Window5.geom K.J).testBit i then 1 else 0) :
    WP isa K.step s fun t => Accum K C base size wk P k s₀ (Window5.winE (k+16*Window5.geom K.J) K.J j) t ∧
      t.gpr .esi=BitVec.ofNat 32 j ∧ t.zf=some (decide (j=0)) := by
  obtain hj52 : j<52 := by have := hL.J; omega_arith
  unfold JacWinCfg.step
  apply WP.seq
  refine WP.mono (dec_counter_ok hc) fun a ⟨ca,ka⟩ => ?_
  apply WP.seq
  refine WP.mono (doubles_ok hL hW hm hC ha hP (h.keeps ka) hro hj52 ca) fun b ⟨ab,cb⟩ => ?_
  apply WP.seq
  refine WP.mono (read_fields_ok hL hW ab.frame ab.table hj52 cb hb) fun c ⟨pc,kc,cc⟩ => ?_
  obtain ac := ab.preserve hL hW kc (coords_work K) (fun x hx hy => entry_apart_R hL x hx (List.mem_append_left _ hy))
  apply WP.seq
  refine WP.mono (neg_fields_ok hL hW hm ac.frame pc hro hz hj52 cc hb) fun d ⟨pd,kd,cd⟩ => ?_
  obtain nw : ∀ x∈[K.neg,K.E.y],x∈work K := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [work]
  obtain nr : ∀ x∈[K.R.x,K.R.y,K.R.z],x∉[K.neg,K.E.y] := by
    intro x hx hy
    apply entry_apart_R hL x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> simp [coords]
  obtain ad := ac.preserve hL hW kd nw nr
  obtain pd : Entry K C base (Window5.winPt C P (k+16*Window5.geom K.J) j) d := by
    obtain ep := Window5.winPt_mag P (k+16*Window5.geom K.J) j
    simpa only [ep,decide_eq_true_eq] using pd
  apply WP.seq
  refine WP.mono (WP.seq_iff.mp (add_step_ok hL hW hm hC ha hO hP hP0 hn17 hn64 ad pd hro hj cd hb))
    fun u hu => ?_
  rw [WP.block_append_iff]
  refine WP.mono hu fun t ⟨acc_t,ct⟩ => ?_
  refine WP.mono (test_counter_ok hj52 ct) fun z ⟨fz,kz,cz⟩ => ⟨acc_t.keeps kz,cz,fz⟩

end VG.Proof.Weierstrass.X86.JWin

end

/-! ## `WinJacLoop` -/

section

/-! The complete constant-time signed-window multiplier. -/
namespace VG.Proof.Weierstrass.X86.JWin
open VG VG.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Mont
open VG.Proof.Mont VG.Proof.Mont.X86 Spec.Weierstrass

theorem loop_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity) (hn17 : C.n%32=17) (hn64 : 64≤C.n)
    {s₀ s : State} (h : Accum K C base size wk P k s₀
      (Window5.winE (k+16*Window5.geom K.J) K.J (K.J-1)) s)
    (hro : ∀ x∈ro K,wordsVal s₀.mem base x K.M.n<C.p)
    (hz : tmv C K.M.n base s₀ K.zero=0) (hc : s.gpr .esi=BitVec.ofNat 32 (K.J-1))
    (hb : ∀ i<260,s₀.mem (off base (K.bits+i))=if (k+16*Window5.geom K.J).testBit i then 1 else 0) :
    WP isa (.loop K.step .ne) s (Accum K C base size wk P k s₀ k) := by
  refine WP.loop (M:=isa)
    (fun j t => 1≤j ∧ j<K.J ∧ Accum K C base size wk P k s₀
      (Window5.winE (k+16*Window5.geom K.J) K.J j) t ∧ t.gpr .esi=BitVec.ofNat 32 j)
    (fun j u ⟨h1,hj,hu,cu⟩ => ?_) (K.J-1) s
    ⟨by have := hL.J; omega_arith,by have := hL.J; omega_arith,h,hc⟩
  obtain cu' : u.gpr .esi=BitVec.ofNat 32 (j-1+1) := by rw [show j-1+1=j by omega_arith]; exact cu
  obtain hu' : Accum K C base size wk P k s₀ (Window5.winE (k+16*Window5.geom K.J) K.J (j-1+1)) u := by
    rw [show j-1+1=j by omega_arith]; exact hu
  refine WP.mono (step_ok hL hW hm hC ha hO hP hP0 hn17 hn64 hu' hro hz (by omega_arith) cu' hb)
    fun t ⟨ht,ct,ft⟩ => ?_
  by_cases he : j=1
  · subst j
    refine Or.inl ⟨?_,?_⟩
    · change Option.map Bool.not t.zf=some false
      rw [ft]; rfl
    · simpa only [Nat.sub_self,Window5.winE_zero,Nat.add_sub_cancel] using ht
  · refine Or.inr ⟨?_,j-1,by omega_arith,by omega_arith,by omega_arith,ht,ct⟩
    change Option.map Bool.not t.zf=some true
    rw [ft,decide_eq_false (by omega_arith)]
    rfl

theorem window_ok {K : JacWinCfg} {C : Curve} {base : Addr} {size wk k : Nat}
    (hL : Layout K size wk) (hW : WkOk K.F K.M C.p size wk (·∈slots K))
    (hm : UnitMod C.p (2^(64*K.M.n))) (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {P : Point C} (hP : onCurve C P=true) (hP0 : P≠.infinity) (hn17 : C.n%32=17) (hn64 : 64≤C.n)
    (hOne : K.one<C.p) (hOneM : toM C.p (2^(64*K.M.n)) K.one=1)
    {s : State} (hi : Inv K.M base size C.p (·∈slots K) (ro K) (tmv C K.M.n base s) s)
    (hJ : InvJ C (tmv C K.M.n base s K.P.x) (tmv C K.M.n base s K.P.y) (tmv C K.M.n base s K.P.z) P)
    (hz : tmv C K.M.n base s K.P.z=1) (h0 : wordsVal s.mem base K.zero K.M.n=0)
    (hb : ∀ i<260,s.mem (off base (K.bits+i))=if (k+16*Window5.geom K.J).testBit i then 1 else 0)
    (hrec : k+16*Window5.geom K.J<32^K.J) :
    WP isa K.window s fun t => Frame K C base size wk s t ∧
      (∀ x∈jacCoords K.R,wordsVal t.mem base x K.M.n<C.p) ∧
      (k<C.n → Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y)
        (tmv C K.M.n base t K.R.z) (mul k P)) := by
  obtain zero : tmv C K.M.n base s K.zero=0 := by unfold tmv; rw [h0,toM_zero]
  unfold JacWinCfg.window
  apply WP.seq
  refine WP.mono (build_ok hL hW hm hC ha hO (by omega_arith) hP hP0 hi hJ hz) fun a ba => ?_
  apply WP.seq
  refine WP.mono (first_ok (k:=k) hL hW hm hC hP ba.frame ba.table hi.lt zero hb (Nat.le_add_left _ _) hrec)
    fun b ⟨ab,cb⟩ => ?_
  apply WP.seq
  refine WP.mono (loop_ok hL hW hm hC ha hO hP hP0 hn17 hn64 ab hi.lt zero cb hb) fun c ac => ?_
  refine WP.mono (finish_ok hL hW hm hC hOne hOneM ac hi.lt h0) fun t ⟨kt,_,lt,rt⟩ =>
    ⟨ac.frame.field hL hW kt (fun _ hx => hx),lt,rt⟩

end VG.Proof.Weierstrass.X86.JWin

end
