module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTreeP
public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSPk
public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSIdx
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, its body

The public key (`pk_piece`), the body of the leaf from the state after its
push (`body_piece`), the leaf (`fors_piece`); that the code writes `esp` only
by frames and calls (`fors_nosp`), and the stack its frames and calls use
(`fors_stackUse`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece E0 P0 frameR LeafEnd LeafPost)

/-- What the body may change, as regions. -/
abbrev WF (p : Params) (stack : Nat) (s₀ : State) : List Region := (gW p stack s₀).map (Pt.reg (lay p stack s₀))

theorem geoB {p : Params} (hp : PF p) : Geo (famOf p) p.n Layout.oB Layout.strideB (p.n + 32 + p.k * p.n) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hn8 : p.n % 8 = 0 := by rcases hp.n with h | h <;> omega_using [h]
  have hkn := hp.kn
  have hkn8 : p.k * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero]
  exact ⟨by simp only [workLen, Layout.oB]; omega_using [], by simp only [Layout.oB, Layout.strideB, oKeccak_eq]; omega_using [],
    by simp only [Layout.strideB]; omega_using [hn32], by omega_using [], by omega_using [hn8, hkn8],
    by simp only [Layout.strideB]; omega_using [hn32, hkn], (FamOk.of_fam7 hp.fam).lenK⟩

section
variable {p : Params} {stack stk4 stkL : Nat} {nm lv : String} {t4 : Prog isa}
  (hps : PSet p) (hst : 36 + stk4 ≤ stack) (hstL : 36 + stkL ≤ stack)
  (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
  (hvL : Verified X86.target (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) (levelsContract p stkL))
  (hspL : NoSp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4))
  (hsuL : stackUse (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) ≤ stkL)

include hps hst hv hsp hsu in
/-- The public key. -/
theorem pk_piece :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => TI p stack s₀ p.k s) (fun s₀ s => PKE p stack s₀ s)
      (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4) := by
  have hp := hps.pf
  have hst' : 36 ≤ stack := by omega_using [hst]
  have rp : ∀ {A : State → State → Prop}, (∀ s₀ s, A s₀ s → RB s₀ s) →
      ∀ s₀ s₀' s s', FP p stack s₀ → FP p stack s₀' → PubF p stack s₀ s₀' → A s₀ s → A s₀' s' →
        ∀ r ∈ [Reg.esp, .ebx], s.gpr r = s'.gpr r := fun hA s₀ s₀' s s' _ _ hpub h h' r hr => by
    obtain ⟨c₁, c₂⟩ := rb_pub hpub (hA _ _ h) (hA _ _ h')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact c₁
    · exact c₂
  rw [pkFors_eq]
  refine Piece.seq (B := fun s₀ s => PK1 p stack s₀ s) ?_ (Piece.seq (B := fun s₀ s => PK2 p stack s₀ s) ?_ ?_)
  · exact pieceSse [.esp, .ebx] (fun s₀ s h₀ h => bP1_wp hp hst' h₀ h) (rp fun _ _ h => h.toRB) (t_bP1 hps)
  · exact (thashCall_piece hv hsp hsu (geoB hp) Sb Eb
      (A := fun s₀ s => PK1 p stack s₀ s)
      (fun s₀ s h₀ h => ⟨TC_of hp hst h₀ h.toRB h.gf, h.ebx, h.esp⟩)
      (fun _ _ _ _ hp => ⟨(pub_eq hp).1, (pub_eq hp).2.1⟩)).mono (fun _ _ _ h => h)
      (fun s₀ s' h₀ ⟨s, h₁, tp⟩ => PK2_of hp hst h₀ h₁ tp)
  · exact pieceSse [.esp, .ebx] (fun s₀ s h₀ h => bP2_wp hp h₀ h) (rp fun _ _ h => h.toRB) (t_bP2 hps)

include hps hst hstL hv hsp hsu hvL hspL hsuL in
/-- The body of the leaf. -/
theorem body_piece :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => LeafEnd s₀ (WF p stack s₀) s ∧ PKE p stack s₀ s)
      (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k))
        (.seq (.loop (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) .ne)
          (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4))) := by
  have hp := hps.pf
  have hst' : 36 ≤ stack := by omega_using [hst]
  refine Piece.seq (B := fun s₀ s => TI p stack s₀ 0 s) ?_ (Piece.seq (trees_piece hps hst hstL hv hsp hsu hvL hspL hsuL)
    ((pk_piece hps hst hv hsp hsu).mono (fun _ _ _ h => h) fun s₀ s _ h => ⟨⟨h.gf, ?_, ?_, ?_⟩, h⟩))
  · refine pieceSse [.esp, .ebx] (fun s₀ s h₀ e => by rw [e]; exact indices_wp hp hst' h₀)
      (fun s₀ s₀' s s' _ _ hpub e e' r hr => ?_) (t_indices hps)
    obtain ⟨e₁, e₂, -⟩ := pub_eq hpub
    subst e e'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [Proof.MlKem.X86.P0_esp, Proof.MlKem.X86.P0_esp]; exact e₂
    · rw [pushed_gpr _ _ (by decide), pushed_gpr _ _ (by decide)]; exact e₁
  · rw [h.esp, Proof.MlKem.X86.P0_esp]
  · rw [h.rd, pushed_rd]
  · exact h.wr

/-! ## `NoSp` and the stack -/

theorem nosp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .esp) = true) :
    NoSp (.block is) :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

include hps hsp hspL in
/-- The leaf's body writes `esp` only by frames and calls. -/
theorem fors_body_nosp : NoSp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k))
    (.seq (.loop (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) .ne)
      (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4))) := by
  have tc := fun o st len => thashCall_nosp (name := nm) o st len hsp
  have hleaf : NoSp (Impl.SlhDsa.X86.Fors.leafBody (LL p) p.a nm t4) := by
    rw [leafBody_eq]
    refine NoSp.seq ?_ (NoSp.seq (tc _ _ _) (NoSp.seq ?_ (NoSp.seq (tc _ _ _) ?_))) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  have hsub : NoSp (Impl.SlhDsa.X86.Fors.subtreeBody (LL p) p.a nm lv t4) := by
    rw [subtreeBody_eq, subtreeHeights_eq]
    refine NoSp.seq (NoSp.loop hleaf) (NoSp.seq (NoSp.seq ?_ (NoSp.seq (NoSp.callWith hspL) (NoSp.seq ?_ ?_))) ?_) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  have htop : NoSp (Impl.SlhDsa.X86.Fors.topHeights (LL p) p.a nm lv t4) := by
    by_cases hlt : sA p < p.a
    · rw [topHeights_lt _ _ _ _ hlt]
      refine NoSp.seq (NoSp.seq ?_ (NoSp.callWith hspL)) ?_ <;>
        rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
    · rw [topHeights_ge _ _ _ _ hlt]
      refine NoSp.seq (nosp_list (by kernel_rfl)) ?_
      rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  have htree : NoSp (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) := by
    rw [treeBody_eq]
    refine NoSp.seq ?_ (NoSp.seq (NoSp.loop hsub) (NoSp.seq htop ?_)) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  have hpk : NoSp (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4) := by
    rw [pkFors_eq]
    refine NoSp.seq ?_ (NoSp.seq (tc _ _ _) ?_) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  refine NoSp.seq ?_ (NoSp.seq (NoSp.loop htree) hpk)
  rcases hps with rfl | rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)

include hps hsp hspL in
/-- `forsSign` writes `esp` only by frames and calls. -/
theorem fors_nosp : NoSp (Impl.SlhDsa.X86.Fors.forsSign (LL p) p.a p.k nm lv t4) :=
  NoSp.leaf (fors_body_nosp hps hsp hspL)

end

theorem fp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .ebp) = true) :
    noFp (.block is) = true :=
  noFp_of_instrs fun i hi => by simpa using List.all_eq_true.mp h i hi

/-- The leaf's body writes `ebp` only if its callees do. -/
theorem fors_body_fp {p : Params} {nm lv : String} {t4 : Prog isa} (hps : PSet p) (hsp : noFp t4 = true)
    (hspL : noFp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) = true) : noFp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k))
    (.seq (.loop (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) .ne)
      (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4))) = true := by
  have tc := fun o st len => thashCall_fp (name := nm) o st len hsp
  have hleaf : noFp (Impl.SlhDsa.X86.Fors.leafBody (LL p) p.a nm t4) = true := by
    rw [leafBody_eq]
    refine noFp_seq ?_ (noFp_seq (tc _ _ _) (noFp_seq ?_ (noFp_seq (tc _ _ _) ?_))) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  have hsub : noFp (Impl.SlhDsa.X86.Fors.subtreeBody (LL p) p.a nm lv t4) = true := by
    rw [subtreeBody_eq, subtreeHeights_eq]
    refine noFp_seq (noFp_loop hleaf) (noFp_seq (noFp_seq ?_ (noFp_seq (Fp.callWith hspL) (noFp_seq ?_ ?_))) ?_) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  have htop : noFp (Impl.SlhDsa.X86.Fors.topHeights (LL p) p.a nm lv t4) = true := by
    by_cases hlt : sA p < p.a
    · rw [topHeights_lt _ _ _ _ hlt]
      refine noFp_seq (noFp_seq ?_ (Fp.callWith hspL)) ?_ <;>
        rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
    · rw [topHeights_ge _ _ _ _ hlt]
      refine noFp_seq (fp_list (by kernel_rfl)) ?_
      rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  have htree : noFp (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) = true := by
    rw [treeBody_eq]
    refine noFp_seq ?_ (noFp_seq (noFp_loop hsub) (noFp_seq htop ?_)) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  have hpk : noFp (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4) = true := by
    rw [pkFors_eq]
    refine noFp_seq ?_ (noFp_seq (tc _ _ _) ?_) <;>
      rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  refine noFp_seq ?_ (noFp_seq (noFp_loop htree) hpk)
  rcases hps with rfl | rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)

/-- `forsSign` writes `ebp` only if its callees do. -/
theorem fors_fp {p : Params} {nm lv : String} {t4 : Prog isa} (hps : PSet p) (hsp : noFp t4 = true)
    (hspL : noFp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) = true) :
    noFp (Impl.SlhDsa.X86.Fors.forsSign (LL p) p.a p.k nm lv t4) = true :=
  Fp.leaf (fors_body_fp hps hsp hspL)


/-- The stack `forsSign`'s frames and calls use: its frame and, below it, a
call of `thash4` or of `levels`. -/
theorem fors_stackUse {p : Params} {nm lv : String} {t4 : Prog isa} {stk4 stkL : Nat} (hsu : stackUse t4 ≤ stk4)
    (hsuL : stackUse (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) ≤ stkL) :
    stackUse (Impl.SlhDsa.X86.Fors.forsSign (LL p) p.a p.k nm lv t4) ≤ max stk4 stkL + 36 := by
  have hT : ∀ o st len, stackUse (Impl.SlhDsa.X86.thashCall nm t4 o st len) = stackUse t4 + 20 := fun o st len => by
    simp only [Impl.SlhDsa.X86.thashCall, Impl.MlKem.X86.callWith, stackUse, frameBytes, List.length_cons,
      List.length_nil]
    omega_using []
  have hC : stackUse (Impl.MlKem.X86.callWith [.edi, .edx, .ecx, .eax] lv (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4)) =
      stackUse (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) + 20 := by
    simp only [Impl.MlKem.X86.callWith, stackUse, frameBytes, List.length_cons, List.length_nil]
  have hL : stackUse (Impl.SlhDsa.X86.Fors.leafBody (LL p) p.a nm t4) ≤ stk4 + 20 := by
    rw [leafBody_eq]; simp only [stackUse, hT, Nat.max_le]; omega_using [hsu]
  have hS : stackUse (Impl.SlhDsa.X86.Fors.subtreeBody (LL p) p.a nm lv t4) ≤ max stk4 stkL + 20 := by
    rw [subtreeBody_eq, subtreeHeights_eq]; simp only [stackUse, hC, Nat.max_le]; omega_using [hL, hsuL]
  have hTop : stackUse (Impl.SlhDsa.X86.Fors.topHeights (LL p) p.a nm lv t4) ≤ max stk4 stkL + 20 := by
    by_cases hlt : sA p < p.a
    · rw [topHeights_lt _ _ _ _ hlt]; simp only [stackUse, hC, Nat.max_le]; omega_using [hsuL]
    · rw [topHeights_ge _ _ _ _ hlt]; simp only [stackUse, Nat.max_le]; omega_using []
  have hR : stackUse (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) ≤ max stk4 stkL + 20 := by
    rw [treeBody_eq]; simp only [stackUse, Nat.max_le]; omega_using [hS, hTop]
  have hP : stackUse (Impl.SlhDsa.X86.Fors.pkFors (LL p) p.k nm t4) ≤ stk4 + 20 := by
    rw [pkFors_eq]; simp only [stackUse, hT]; omega_using [hsu]
  simp only [Impl.SlhDsa.X86.Fors.forsSign, Impl.MlKem.X86.leaf, Impl.MlKem.X86.saveRegs, stackUse, frameBytes,
    List.length_cons, List.length_nil]
  omega_using [hR, hP]

end VG.Proof.SlhDsa.X86.ForsS
