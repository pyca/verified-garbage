module

public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenPro
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenPro
meta import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): key generation, `Verified`

`keygen(seeds, sk, pk, scratch)` (`Impl.SlhDsa.X86.Shake.keyGen`) as pieces
(`Piece`): the loads of `scratch` and `seeds` from the stack (`b0`), the
prologue (`b1`, `KeyGenPro.lean`: the keys and the lanes' `PK.seed`,
`proA_wp`, then the lanes' addresses, `proB_wp`, between which SHA2's
key generation computes the table its `thash4` reads, `KeyGenSha2.lean`), the call of `xmssTree` (`call_piece`) on
the top layer's tree with the index `2^30` of no key pair, whose root is
`PK.root` (`slh_keygen_internal`, Algorithm 18), and the keys copied out
(`tail`), in the leaf's frame. Every block's addresses depend only on `esp`,
`scratch` and the pointers loaded from the stack, which the taint analysis
checks (`…_taint`); the call is constant time from `xmssContract`'s public
data. For any `xmssTree` verified against `xmssContract` with at most 100
bytes of stack, key generation meets `keyGenContract` with 128
(`keyGen_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.KeyGen

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost)
open VG.Proof.MlKem.X86.Top (TPre TPub E1)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout copyWords at_)
open VG.Impl.SlhDsa.X86.Shake (seedLanes treeLanes)

/-- Two blocks, as one. -/
theorem Piece.append {Pre : State → Prop} {Pub : State → State → Prop} {A B C : State → State → Prop}
    {l₁ l₂ : List Instr} (h₁ : Piece Pre Pub A B (.block l₁)) (h₂ : Piece Pre Pub B C (.block l₂)) :
    Piece Pre Pub A C (.block (l₁ ++ l₂)) where
  wp s₀ s h₀ ha := WP.block_append ((h₁.wp s₀ s h₀ ha).mono fun s' hb => h₂.wp s₀ s' h₀ hb)
  ct s₀ s₀' h₀ h₀' hp := RelCT.block_append ((Piece.seq h₁ h₂).ct s₀ s₀' h₀ h₀' hp)

/-! ## The code -/

section
variable (p : Params)

abbrev b0 : List Instr := [.mov .ebx (.mem ⟨.esp, 20 + 4 * 3⟩), .mov .esi (.mem ⟨.esp, 20 + 4 * 0⟩)]
abbrev keysC : List Instr :=
  (List.range 3).flatMap fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)
abbrev midC : List Instr :=
  [.mov .eax (.imm 0), .store ⟨.ebx, Layout.oVar 3 0⟩ .eax, .store ⟨.ebx, Layout.oVar 3 1⟩ .eax,
    .mov .esi (.imm (BitVec.ofNat 32 (p.d - 1)))]
abbrev endC : List Instr :=
  [.mov .eax (.reg .ebx), .alu .add .eax (.imm (BitVec.ofNat 32 Layout.oSigTmp)), .mov .ecx (.imm 0x40000000)]
abbrev b1 : List Instr := keysC p ++ (seedLanes p ++ (midC p ++ (treeLanes p .esi ++ endC)))
abbrev t0 : List Instr := copyWords .ebx Layout.oPkRoot .ebx Layout.oMsg (p.n / 4)
abbrev ldSk : List Instr := [.mov .esi (.mem ⟨.esp, 20 + 4 * 1⟩)]
abbrev ldPk : List Instr := [.mov .esi (.mem ⟨.esp, 20 + 4 * 2⟩)]
abbrev skC : List Instr :=
  (List.range 4).flatMap fun c => copyWords .esi (p.n * c) .ebx (Layout.oKeys + 32 * c) (p.n / 4)
abbrev pkC : List Instr :=
  (List.range 2).flatMap fun c => copyWords .esi (p.n * c) .ebx (Layout.oKeys + 64 + 32 * c) (p.n / 4)
abbrev tailC : List Instr := t0 p ++ (ldSk ++ (skC p ++ (ldPk ++ pkC p)))

/-- The body of `keygen`. -/
abbrev body (f : Impl.SlhDsa.X86.Shake.Fns) : Prog isa :=
  .seq (.block (b0 ++ b1 p))
    (.seq (Impl.MlKem.X86.callWith [.ecx, .eax] f.xmssName (Impl.SlhDsa.X86.Shake.xmssCode p f)) (.block (tailC p)))

theorem keyGen_eq (f : Impl.SlhDsa.X86.Shake.Fns) : Impl.SlhDsa.X86.Shake.keyGen p f = Impl.MlKem.X86.leaf (body p f) :=
  rfl

end

/-! ## The values -/

section
variable (p : Params) (s₀ : State)
/-- The seeds, the tree's address, and the root of the top layer's tree. -/
abbrev seedOf (c : Nat) : List Byte := bytesAt s₀.mem (XA s₀ + BitVec.ofNat 64 (p.n * c)) p.n
abbrev a16 : List Byte := Proof.SlhDsa.layerTree (p.d - 1) 0
abbrev rootOf : List Byte := xmssNode p (seedOf p s₀ 0) 0 p.hp (seedOf p s₀ 2) (Proof.SlhDsa.treeAdrs (a16 p))
end

/-- The seeds at `oKeys`. -/
def Keys (p : Params) (s₀ : State) (m : Mem) : Prop :=
  ∀ c < 3, bytesAt m (at' (SA s₀) (Layout.oKeys + 32 * c)) p.n = seedOf p s₀ c

/-- After `b0`. -/
structure A1 (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  esi : s.gpr .esi = arg s₀ 0

/-- Before the call. -/
structure Pro (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  eax : s.gpr .eax = arg s₀ 3 + BitVec.ofNat 32 Layout.oSigTmp
  ecx : s.gpr .ecx = 0x40000000
  keys : Keys p s₀ s.mem
  env : Env p s.mem (SA s₀) (seedOf p s₀ 2) (a16 p)

/-- After the call. -/
structure Aft (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  keys : Keys p s₀ s.mem
  root : bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n = rootOf p s₀

/-- The keys and the root at `oKeys`. -/
structure T1 (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  keys : Keys p s₀ s.mem
  root : bytesAt s.mem (at' (SA s₀) Layout.oPkRoot) p.n = rootOf p s₀

/-- With `esi` the argument `i`. -/
structure WithEsi (P : State → State → Prop) (i : Nat) (s₀ s : State) : Prop where
  base : P s₀ s
  esi : s.gpr .esi = arg s₀ i

/-- The private key written. -/
def SkDone (p : Params) (s₀ : State) (m : Mem) : Prop :=
  bytesAt m (SKA s₀) (4 * p.n) = seedOf p s₀ 0 ++ seedOf p s₀ 1 ++ seedOf p s₀ 2 ++ rootOf p s₀

def PkDone (p : Params) (s₀ : State) (m : Mem) : Prop :=
  bytesAt m (PKA s₀) (2 * p.n) = seedOf p s₀ 2 ++ rootOf p s₀

structure T3 (p : Params) (s₀ s : State) : Prop where
  t1 : T1 p s₀ s
  sk : SkDone p s₀ s.mem

structure Done (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  sk : SkDone p s₀ s.mem
  pk : PkDone p s₀ s.mem

/-! ## The arguments, in the body -/

section Args
variable {p : Params} {s₀ s : State} (hp : TPre (Y p) s₀) (h : KC p s₀ s)
include hp h

theorem argw {i : Nat} (hi : i < 4) : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  have fit := hp.sp'
  rw [h.frame.readW (Proof.MlKem.X86.arg_contains (lt_n hi) fit) hp.gW (by decide)]
  exact Proof.MlKem.X86.P0_arg hp.E0_big (lt_n hi) fit (by rw [hp.fr16]; exact hp.stk_g.sub_left hp.frame_sub)

theorem argIn {i : Nat} (hi : i < 4) : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := by
  rw [h.rd, h.wr]
  refine ⟨VG.Proof.MlKem.X86.Top.gR (Y p) s₀, ?_, Proof.MlKem.X86.arg_contains (lt_n hi) hp.sp'⟩
  rw [pushed_rd, Proof.MlKem.X86.P0_wr]
  rcases List.mem_append.mp hp.gwr with e | e
  · exact List.mem_append_left _ e
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ e)

/-- `mov esi, [esp + 20 + 4i]` loads argument `i`. -/
theorem ld_ok {i : Nat} (hi : i < 4) :
    WP isa (.block [.mov .esi (.mem ⟨.esp, 20 + 4 * i⟩)]) s fun t => KC p s₀ t ∧ t.gpr .esi = arg s₀ i ∧
      t.mem = s.mem := by
  have ea : addr (E1 s₀) (20 + 4 * i) = argAddr s₀ i := Proof.MlKem.X86.P0_argAddr s₀ i
  refine wp_ldm h.esp (by rw [ea]; exact argIn hp h hi) fun t u => WP.block_nil ⟨?_, by rw [u.gpr, ea, argw hp h hi],
    u.mem⟩
  have fr : Frame [] s.mem t.mem := by rw [u.mem]; exact Frame.refl _ _
  exact h.same (by rw [u.other _ (by decide)]) (by rw [u.other _ (by decide)]) u.rd u.wr fr
    (fun _ hr => absurd hr List.not_mem_nil)

end Args

/-! ## The prologue -/

/-- After the keys and every lane's `PK.seed` (`keysC ++ seedLanes`). -/
structure PA (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  keys : Keys p s₀ s.mem
  seedA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k)) p.n = seedOf p s₀ 2
  seedB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k)) p.n = seedOf p s₀ 2

/-- `PA`, with the table `thash4` of `p`'s family needs for `PK.seed`. -/
structure PT (p : Params) (s₀ s : State) : Prop where
  pa : PA p s₀ s
  tab : (famOf p).Tab (seedOf p s₀ 2) s.mem (SA s₀)

/-- The keys and the lanes' `PK.seed`, from `A1`. -/
theorem proA_wp {p : Params} (hk : Ok p) {s₀ s : State} (hp : TPre (Y p) s₀) (h : A1 p s₀ s) :
    WP isa (.block (keysC p ++ seedLanes p)) s (PA p s₀) := by
  have fit := sfit hp
  have hl := eL
  have hw := scrW hp h.kc.wr
  have hn := hk.n32
  refine WP.block_append (WP.mono (keys_ok hk.n32 hk.n4 fit h.kc.ebx h.esi hw (xR hp h.kc.rd) (xfit hp)
    (x_scr hp)) fun t₁ ⟨g₁, r₁, w₁, k₁, f₁⟩ => ?_)
  have hb₁ : t₁.gpr .ebx = arg s₀ 3 := by rw [g₁ _ (by decide), h.kc.ebx]
  have hw₁ : (⟨SA s₀, scratchLen⟩ : Region) ∈ t₁.wr := by rw [w₁]; exact hw
  refine WP.mono (seed_ok hk.n32 hk.n4 fit hb₁ hw₁) fun t₂ ⟨g₂, r₂, w₂, s₂, f₂⟩ => ?_
  have dK : ∀ {o l : Nat}, Layout.oKeys ≤ o → o + l ≤ Layout.oKeys + 96 →
      bytesAt t₂.mem (at' (SA s₀) o) l = bytesAt t₁.mem (at' (SA s₀) o) l :=
    fun {o l} h₁ h₂ => Proof.MlKem.bytesAt_frame f₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr _ (by rw [eA, eK] at *; omega) (by rw [eK, eL] at *; omega) (by rw [eA, eL]; omega)) (by omega)
  have hkeys : Keys p s₀ t₂.mem := fun c hc => by
    rw [dK (by omega) (by omega), k₁ c hc]
    exact seeds hp h.kc (by have := Nat.mul_le_mul_left p.n (show c + 1 ≤ 3 by omega); rw [Nat.mul_succ] at this; omega)
  have hpk : bytesAt t₁.mem (at' (SA s₀) Layout.oPkSeed) p.n = seedOf p s₀ 2 := by
    rw [← dK (by rw [eP, eK]; omega) (by rw [eP, eK]; omega)]
    exact hkeys 2 (by decide)
  refine ⟨?_, hkeys, fun k hk' => by rw [(s₂ k hk').1, hpk], fun k hk' => by rw [(s₂ k hk').2, hpk]⟩
  refine h.kc.same (rs := [⟨SA s₀, scratchLen⟩]) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [g₂ _ (by decide), g₁ _ (by decide)]
  · rw [g₂ _ (by decide), hb₁, h.kc.ebx]
  · rw [r₂, r₁]
  · rw [w₂, w₁]
  · have hs : ∀ {o l : Nat}, o + l ≤ scratchLen → ∀ r ∈ [(⟨at' (SA s₀) o, l⟩ : Region)],
        ∃ r' ∈ [(⟨SA s₀, scratchLen⟩ : Region)], Region.Sub r r' := fun {o l} h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, sub_scr _ h⟩
    exact (f₁.sub (hs (by rw [eK, eL]; omega))).trans (f₂.sub (hs (by rw [eA, eL]; omega)))
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, scrInW, fun _ h => h⟩

/-- The top layer's tree address in every lane, and `xmssTree`'s arguments,
from `PT`. -/
theorem proB_wp {p : Params} (hk : Ok p) {s₀ s : State} (hp : TPre (Y p) s₀) (h : PT p s₀ s) :
    WP isa (.block (midC p ++ (treeLanes p .esi ++ endC))) s (Pro p s₀) := by
  have fit := sfit hp
  have hl := eL
  have hn := hk.n32
  have hd := hk.d
  have hb₂ : s.gpr .ebx = arg s₀ 3 := h.pa.kc.ebx
  have hw₂ : (⟨SA s₀, scratchLen⟩ : Region) ∈ s.wr := scrW hp h.pa.kc.wr
  have av0 : addr (arg s₀ 3) (Layout.oVar 3 0) = at' (SA s₀) (Layout.oVar 3 0) := addr_scr fit (by rw [v0_eq, eL]; omega)
  have av1 : addr (arg s₀ 3) (Layout.oVar 3 1) = at' (SA s₀) (Layout.oVar 3 1) := addr_scr fit (by rw [v1_eq, eL]; omega)
  refine WP.block_append ?_
  refine wp_movi fun t₃ u₃ => wp_stm (B := arg s₀ 3) (by rw [u₃.other _ (by decide), hb₂])
    (by rw [u₃.wr, av0]; exact in_scr hw₂ (by rw [v0_eq, eL]; omega)) fun t₄ u₄ => ?_
  refine wp_stm (B := arg s₀ 3) (by rw [u₄.gpr, u₃.other _ (by decide), hb₂])
    (by rw [u₄.wr, u₃.wr, av1]; exact in_scr hw₂ (by rw [v1_eq, eL]; omega)) fun t₅ u₅ =>
      wp_movi fun t₆ u₆ => WP.block_nil ?_
  rw [av0] at u₄
  rw [av1] at u₅
  have ax₄ : t₄.gpr .eax = 0 := by rw [u₄.gpr, u₃.gpr]
  have hm₆ : t₆.mem = (s.mem.writeW (at' (SA s₀) (Layout.oVar 3 0)) (0 : BitVec 32)).writeW
      (at' (SA s₀) (Layout.oVar 3 1)) (0 : BitVec 32) := by
    rw [u₆.mem, u₅.mem, ax₄, u₄.mem, u₃.mem, u₃.gpr]
  have sep01 : Mem.Sep (at' (SA s₀) (Layout.oVar 3 0)) (32 / 8) (at' (SA s₀) (Layout.oVar 3 1)) (32 / 8) :=
    Offset.sep _ (by rw [v0_eq, v1_eq]; omega) (by rw [v0_eq]; omega) (by rw [v1_eq]; omega)
  have hv0 : t₆.mem.readW (at' (SA s₀) (Layout.oVar 3 0)) 32 = 0 := by
    rw [hm₆, Mem.readW_writeW_sep sep01 (by decide), Mem.readW_writeW_self32]
  have hv1 : t₆.mem.readW (at' (SA s₀) (Layout.oVar 3 1)) 32 = 0 := by
    rw [hm₆, Mem.readW_writeW_self32]
  have hb₆ : t₆.gpr .ebx = arg s₀ 3 := by
    rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide), hb₂]
  have hw₆ : (⟨SA s₀, scratchLen⟩ : Region) ∈ t₆.wr := by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr]; exact hw₂
  have hsi : (t₆.gpr .esi).toNat = p.d - 1 := by
    rw [u₆.gpr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the variables' frame
  have fV : Frame [⟨at' (SA s₀) (Layout.oVar 3 0), 16⟩] s.mem t₆.mem := by
    rw [hm₆]
    refine ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
    · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide
    · rw [show at' (SA s₀) (Layout.oVar 3 1) = at' (SA s₀) (Layout.oVar 3 0) + BitVec.ofNat 64 8 by
        rw [Offset.add_add, v1_eq, v0_eq]]
      exact Offset.contains_base _ (by decide) (by decide)
  refine WP.block_append (WP.mono (tree_ok hk.n32 fit hb₆ hw₆ hsi hv0 hv1) fun t₇ ⟨g₇, r₇, w₇, ad₇, sd₇, f₇⟩ => ?_)
  simp only [endC]
  refine wp_mov fun t₈ u₈ => wp_addi fun t₉ u₉ => wp_movi fun t₁₀ u₁₀ => WP.block_nil ?_
  have hm₁₀ : t₁₀.mem = t₇.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem]
  have hb₇ : t₇.gpr .ebx = arg s₀ 3 := by rw [g₇ _ (by decide), hb₆]
  -- what the prologue keeps
  have dK : ∀ {o l : Nat}, Layout.oKeys ≤ o → o + l ≤ Layout.oKeys + 96 →
      bytesAt t₁₀.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l :=
    fun {o l} h₁ h₂ => by
      rw [hm₁₀, Proof.MlKem.bytesAt_frame f₇ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact disj_scr _ (by rw [eA, eK] at *; omega) (by rw [eK, eL] at *; omega) (by rw [eA, eL]; omega))
          (by omega),
        Proof.MlKem.bytesAt_frame fV (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact disj_scr _ (by rw [v0_eq, eK] at *; omega) (by rw [eK, eL] at *; omega) (by rw [v0_eq, eL]; omega))
          (by omega)]
  have hkeys : Keys p s₀ t₁₀.mem := fun c hc => by
    rw [dK (by omega) (by omega)]; exact h.pa.keys c hc
  have hseed : ∀ k < 4, ∀ b < 2, bytesAt t₁₀.mem (at' (SA s₀) (lane k b)) p.n = seedOf p s₀ 2 := fun k hk b hb => by
    have hl := lane_lt (b := b) hk
    rw [hm₁₀, sd₇ k hk b hb, Proof.MlKem.bytesAt_frame fV (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr _ (by rw [v0_eq, eA] at *; omega) (by rw [eL]; omega) (by rw [v0_eq, eL]; omega)) (by omega)]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact h.pa.seedA k hk
    · exact h.pa.seedB k hk
  -- the table, apart from the variables and the lanes
  have htab : (famOf p).Tab (seedOf p s₀ 2) t₁₀.mem (SA s₀) := by
    rw [hm₁₀]
    refine (famOf p).tab_frame ((famOf p).tab_frame h.tab fV fun q h₁ h₂ r hr => ?_) f₇ fun q h₁ h₂ r hr => ?_ <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · exact disj_scr _ (by rw [v0_eq]; omega) (by rw [eL]; omega) (by rw [v0_eq, eL]; omega)
    · exact disj_scr _ (by rw [eA]; omega) (by rw [eL]; omega) (by rw [eA, eL]; omega)
  refine ⟨?_, by rw [u₁₀.other _ (by decide), u₉.gpr, u₈.gpr, hb₇], u₁₀.gpr, hkeys, ?_⟩
  · refine h.pa.kc.same (rs := [⟨SA s₀, scratchLen⟩]) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), g₇ _ (by decide),
        u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide)]
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), hb₇, hb₂]
    · rw [u₁₀.rd, u₉.rd, u₈.rd, r₇, u₆.rd, u₅.rd, u₄.rd, u₃.rd]
    · rw [u₁₀.wr, u₉.wr, u₈.wr, w₇, u₆.wr, u₅.wr, u₄.wr, u₃.wr]
    · have hs : ∀ {o l : Nat}, o + l ≤ scratchLen → ∀ r ∈ [(⟨at' (SA s₀) o, l⟩ : Region)],
          ∃ r' ∈ [(⟨SA s₀, scratchLen⟩ : Region)], Region.Sub r r' := fun {o l} h r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, sub_scr _ h⟩
      rw [hm₁₀]
      exact (fV.sub (hs (by rw [v0_eq, eL]; omega))).trans (f₇.sub (hs (by rw [eA, eL]; omega)))
    · intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, scrInW, fun _ h => h⟩
  · refine ⟨htab, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_⟩
    · exact hseed k hk' 0 (by decide)
    · exact hseed k hk' 1 (by decide)
    · rw [hm₁₀]; exact ad₇ k hk' 0 (by decide) (by omega)
    · rw [hm₁₀]; exact ad₇ k hk' 1 (by decide) (by omega)

/-- `b1` from `A1`, for SHAKE, whose table is nothing. -/
theorem pro_wp {p : Params} (hk : Ok p) (hf : p.family = .shake) {s₀ s : State} (hp : TPre (Y p) s₀)
    (h : A1 p s₀ s) : WP isa (.block (b1 p)) s (Pro p s₀) := by
  rw [b1, ← List.append_assoc]
  exact WP.block_append ((proA_wp hk hp h).mono fun t ht =>
    proB_wp hk hp ⟨ht, by rw [famOf_shake hf]; trivial⟩)


/-! ## The keys out -/

theorem t0_wp {p : Params} (hk : Ok p) {s₀ s : State} (hp : TPre (Y p) s₀) (h : Aft p s₀ s) :
    WP isa (.block (t0 p)) s (T1 p s₀) := by
  have hn := hk.n32
  refine (copyS_ok (sfit hp) h.kc.ebx (scrW hp h.kc.wr) (d₁ := Layout.oMsg) (d₂ := Layout.oPkRoot) (w := p.n / 4)
    (by rw [eM, eL]; omega) (by rw [eR, eL]; omega) (by rw [eM, eR]; omega)).mono fun t c => ?_
  obtain ⟨g, r, w, b, fr⟩ := c
  rw [hk.n4] at b fr
  refine ⟨h.kc.same (g _ (by decide)) (g _ (by decide)) r w fr fun r hr => ?_, fun c hc => ?_, by rw [b, h.root]⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, scrInW, sub_scr _ (by rw [eR, eL]; omega)⟩
  · rw [Proof.MlKem.bytesAt_frame fr (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr _ (by rw [eK, eR]; omega) (by rw [eK, eL]; omega) (by rw [eR, eL]; omega)) (by omega)]
    exact h.keys c hc

theorem sk_wp {p : Params} (hk : Ok p) {s₀ s : State} (hp : TPre (Y p) s₀) (h : WithEsi (T1 p) 1 s₀ s) :
    WP isa (.block (skC p)) s (T3 p s₀) := by
  have hn := hk.n32
  have h1 := h.base
  refine (out_ok (r := .esi) hk.n32 hk.n4 (by decide) (o := Layout.oKeys) (K := 4) (by decide)
    (by rw [eK, eL]; omega) (sfit hp) h1.kc.ebx h.esi (scrW hp h1.kc.wr) (skW hp h1.kc.wr) (skfit hp)
    (sk_scr hp)).mono fun t ⟨g, r, w, o, fr⟩ => ?_
  have hS : ∀ {o' l : Nat}, o' + l ≤ scratchLen →
      bytesAt t.mem (at' (SA s₀) o') l = bytesAt s.mem (at' (SA s₀) o') l := fun {o' l} hl =>
    Proof.MlKem.bytesAt_frame fr (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((sk_scr hp).sub_right (sub_scr _ hl)).symm) (by rw [eL] at hl; omega)
  refine ⟨⟨h1.kc.same (g _ (by decide)) (g _ (by decide)) r w fr fun r hr => ?_, fun c hc => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, skInW, fun _ h => h⟩
  · rw [hS (by rw [eK, eL]; omega)]; exact h1.keys c hc
  · rw [hS (by rw [eR, eL]; omega)]; exact h1.root
  · show bytesAt t.mem (SKA s₀) (4 * p.n) = _
    rw [bytesAt_four, o 0 (by decide), o 1 (by decide), o 2 (by decide), o 3 (by decide), h1.keys 0 (by decide),
      h1.keys 1 (by decide), h1.keys 2 (by decide), show Layout.oKeys + 32 * 3 = Layout.oPkRoot from rfl, h1.root]

theorem pk_wp {p : Params} (hk : Ok p) {s₀ s : State} (hp : TPre (Y p) s₀) (h : WithEsi (T3 p) 2 s₀ s) :
    WP isa (.block (pkC p)) s (Done p s₀) := by
  have hn := hk.n32
  have h1 := h.base.t1
  refine (out_ok (r := .esi) hk.n32 hk.n4 (by decide) (o := Layout.oKeys + 64) (K := 2) (by decide)
    (by rw [eK, eL]; omega) (sfit hp) h1.kc.ebx h.esi (scrW hp h1.kc.wr) (pkW hp h1.kc.wr) (pkfit hp)
    (pk_scr hp)).mono fun t ⟨g, r, w, o, fr⟩ => ?_
  refine ⟨h1.kc.same (g _ (by decide)) (g _ (by decide)) r w fr fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, pkInW, fun _ h => h⟩
  · rw [SkDone, Proof.MlKem.bytesAt_frame fr (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sk_pk hp) (by have := skfit hp; omega)]
    exact h.base.sk
  · show bytesAt t.mem (PKA s₀) (2 * p.n) = _
    rw [bytesAt_two, o 0 (by decide), o 1 (by decide), show Layout.oKeys + 64 + 32 * 0 = Layout.oKeys + 32 * 2 from rfl,
      h1.keys 2 (by decide), show Layout.oKeys + 64 + 32 * 1 = Layout.oPkRoot from rfl, h1.root]


/-! ## The call of `xmssTree` -/

section Call
variable {p : Params}

/-- The callee's readable region (its two arguments) and writable ones
(`scratch`, and the signature it discards). -/
abbrev rdC (s₀ : State) : List Region := [⟨(E1 s₀ - BitVec.ofNat 32 (4 * 2)).setWidth 64, 4 * 2⟩]
abbrev wrC (p : Params) (s₀ : State) : List Region :=
  [⟨SA s₀, scratchLen⟩, ⟨at' (SA s₀) Layout.oSigTmp, p.xmssSigLen⟩]
/-- The callee's entry state. -/
abbrev cE (p : Params) (s₀ s : State) : State := (pushed [.ecx, .eax] s).callEntry.withRegions (rdC s₀) (wrC p s₀)

theorem E1_sub (s₀ : State) (k : Nat) : E1 s₀ - BitVec.ofNat 32 k = E0 s₀ - BitVec.ofNat 32 (16 + k) := by
  rw [VG.Proof.MlKem.X86.Top.E1_eq, BitVec.sub_sub, BitVec.ofNat_add]

/-- The callee's entry state, from the caller's. -/
structure CF (p : Params) (s₀ s c : State) : Prop where
  ebx : c.gpr .ebx = arg s₀ 3
  esp : c.gpr .esp = E0 s₀ - BitVec.ofNat 32 28
  a0 : arg c 0 = arg s₀ 3 + BitVec.ofNat 32 Layout.oSigTmp
  a1 : arg c 1 = 0x40000000
  aa : argAddr c 0 = (E0 s₀ - BitVec.ofNat 32 24).setWidth 64
  rd : c.rd = rdC s₀
  wr : c.wr = wrC p s₀
  mem : Frame [below (E1 s₀) 12] s.mem c.mem

theorem cf_of {s₀ s : State} (hp : TPre (Y p) s₀) (h : Pro p s₀ s) : CF p s₀ s (cE p s₀ s) := by
  have hE := hp.sp
  have hE1 : (E1 s₀).toNat = (E0 s₀).toNat - 16 := VG.Proof.MlKem.X86.Top.E1_nat s₀ hp.E0_big
  have hfit : 4 * [Reg.ecx, .eax].length + 4 ≤ (s.gpr .esp).toNat := by
    rw [h.kc.esp, hE1]; simp only [List.length_cons, List.length_nil]; rw [Y_stk] at hE; have := kgStk_ge p; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [State.withRegions_gpr, callEntry_gpr' _ _ (by decide), h.kc.ebx]
  · rw [State.withRegions_gpr, callEntry_esp', h.kc.esp, E1_sub]; rfl
  · rw [arg_withRegions, callEntry_arg hfit (by decide) (i := 0) (by decide)]; exact h.eax
  · rw [arg_withRegions, callEntry_arg hfit (by decide) (i := 1) (by decide)]; exact h.ecx
  · rw [argAddr_withRegions, callEntry_argAddr0, h.kc.esp, E1_sub]; rfl
  · have := callEntry_frame hfit (by decide : Reg.esp ∉ [Reg.ecx, .eax])
    rw [h.kc.esp] at this
    exact this

/-- The stack below `E0 - k`, within the function's `kgStk p` bytes. -/
theorem stk_in {s₀ : State} (hp : TPre (Y p) s₀) {a k : Nat} (h : a + k ≤ kgStk p) :
    Region.Sub (below (E0 s₀ - BitVec.ofNat 32 k) a) (below (E0 s₀) (kgStk p)) :=
  below_inner h (by have := hp.sp; rw [Y_stk] at this; exact this)

theorem stk_at {s₀ : State} (hp : TPre (Y p) s₀) {k n : Nat} (hk : k ≤ kgStk p) (hn : n ≤ k) :
    Region.Sub ⟨(E0 s₀ - BitVec.ofNat 32 k).setWidth 64, n⟩ (below (E0 s₀) (kgStk p)) :=
  Proof.MlKem.X86.sub_of_contains (below_top hk (by have := hp.sp; rw [Y_stk] at this; exact this) hn)

theorem stk_scr {s₀ : State} (hp : TPre (Y p) s₀) : (below (E0 s₀) (kgStk p)).Disjoint ⟨SA s₀, scratchLen⟩ :=
  hp.stk_a 3 (lt_n (by decide))

theorem below1_in {s₀ : State} (hp : TPre (Y p) s₀) {a : Nat} (h : a + 16 ≤ kgStk p) :
    Region.Sub (below (E1 s₀) a) (below (E0 s₀) (kgStk p)) := by
  rw [VG.Proof.MlKem.X86.Top.E1_eq]; exact stk_in hp (by omega)

theorem stk_args {s₀ : State} (hp : TPre (Y p) s₀) {a : Nat} (ha : a + 28 ≤ kgStk p) :
    (below (E0 s₀ - BitVec.ofNat 32 28) a).Disjoint ⟨(E0 s₀ - BitVec.ofNat 32 24).setWidth 64, 8⟩ := by
  have hE := hp.sp
  rw [Y_stk] at hE
  have := (E0 s₀).isLt
  intro x h₁ h₂
  simp only [Region.Contains] at h₁ h₂
  bv_omega

theorem call_pre {stkX : Nat} (hk : Ok p) (hst : stkX + 28 ≤ kgStk p) {s₀ s : State} (hp : TPre (Y p) s₀)
    (h : Pro p s₀ s) : (xmssContract p stkX).pre (cE p s₀ s) := by
  have cf := cf_of hp h
  have hE := hp.sp
  rw [Y_stk] at hE
  have fit := sfit hp
  have hsig := hk.sig
  have dS := stk_scr hp
  have eS : scrA (cE p s₀ s) = SA s₀ := by show ((cE p s₀ s).gpr .ebx).setWidth 64 = _; rw [cf.ebx]
  have eSR : scrR (cE p s₀ s) = ⟨SA s₀, scratchLen⟩ := by show (⟨scrA _, scratchLen⟩ : Region) = _; rw [eS]
  have eO : (arg (cE p s₀ s) 0).setWidth 64 = at' (SA s₀) Layout.oSigTmp := by
    rw [cf.a0]; exact addr_scr fit (by rw [eT, eL]; decide)
  have sO : Region.Sub ⟨at' (SA s₀) Layout.oSigTmp, p.xmssSigLen⟩ ⟨SA s₀, scratchLen⟩ :=
    sub_scr _ (by rw [eT, eL]; omega)
  have eA' : argsR (cE p s₀ s) 2 = ⟨(E0 s₀ - BitVec.ofNat 32 24).setWidth 64, 8⟩ := by
    show (⟨argAddr _ 0, 4 * 2⟩ : Region) = _; rw [cf.aa]
  have eR' : retR (cE p s₀ s) = ⟨(E0 s₀ - BitVec.ofNat 32 28).setWidth 64, 4⟩ := by
    show (⟨((cE p s₀ s).gpr .esp).setWidth 64, 4⟩ : Region) = _; rw [cf.esp]
  have h128 := kgStk_ge p
  have sA := stk_at hp (k := 24) (n := 8) (by omega) (by decide)
  have sR := stk_at hp (k := 28) (n := 4) (by omega) (by decide)
  have sB := stk_in hp (a := stkX) (k := 28) (by omega)
  have e28 : (E0 s₀ - BitVec.ofNat 32 28).toNat = (E0 s₀).toNat - 28 := sub_toNat (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩,
    ⟨seedOf p s₀ 2, a16 p, ?_⟩, ?_⟩
  · rw [cf.rd, eA']; show ([(⟨(E1 s₀ - BitVec.ofNat 32 (4 * 2)).setWidth 64, 4 * 2⟩ : Region)] : List Region) = _; rw [E1_sub]
  · rw [cf.wr, eO]; show ([(⟨SA s₀, scratchLen⟩ : Region), _] : List Region) = [(⟨scrA _, scratchLen⟩ : Region), _]; rw [eS]
  · rw [cf.esp, e28]; omega
  · rw [cf.esp, e28]; have := (E0 s₀).isLt; omega
  · rw [cf.ebx]; exact fit
  · show ((arg (cE p s₀ s) 0).setWidth 64).toNat + p.xmssSigLen ≤ 2 ^ 32
    have e : ((arg s₀ 3 + BitVec.ofNat 32 Layout.oSigTmp).setWidth 64).toNat = (arg s₀ 3).toNat + Layout.oSigTmp := by
      rw [BitVec.toNat_setWidth, Proof.MlKem.X86.Top.toNat_off (by rw [eT, eL] at *; omega),
        Nat.mod_eq_of_lt (by rw [eT, eL] at *; omega)]
    rw [cf.a0, e, eT]; rw [eL] at fit; omega
  · rw [eO, eS]; exact Offset.disjoint_base _ (Nat.le_refl _) (by rw [eT]; omega)
  · rw [eA', eSR]; exact (dS.sub_left sA)
  · rw [eA', eO]; exact (dS.sub_left sA).sub_right sO
  · rw [eR', eSR]; exact (dS.sub_left sR)
  · rw [eR', eO]; exact (dS.sub_left sR).sub_right sO
  · rw [cf.esp, eSR]; exact dS.sub_left sB
  · rw [cf.esp, eO]; exact (dS.sub_left sB).sub_right sO
  · rw [cf.esp, eA']; exact stk_args hp hst
  · rw [eS]
    exact XmssT.env_keep hk.n32 h.env ((cf.mem).mono fun r hr => List.mem_append_right _ hr) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((dS.sub_left (below1_in hp (by omega))).sub_right (Region.sub_prefix (by rw [eT, eL]; omega))).symm
  · rw [cf.a1]; decide

theorem cE_scrA {s₀ s : State} (hp : TPre (Y p) s₀) (h : Pro p s₀ s) : scrA (cE p s₀ s) = SA s₀ := by
  show ((cE p s₀ s).gpr .ebx).setWidth 64 = _; rw [(cf_of hp h).ebx]

theorem cE_out {s₀ s : State} (hp : TPre (Y p) s₀) (h : Pro p s₀ s) :
    (arg (cE p s₀ s) 0).setWidth 64 = at' (SA s₀) Layout.oSigTmp := by
  rw [(cf_of hp h).a0]; exact addr_scr (sfit hp) (by rw [eT, eL]; decide)

/-- After the call: the keys kept, the root at `oMsg`. -/
theorem call_after {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat} (hk : Ok p) (hst : stkX + 28 ≤ kgStk p)
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) {s₀ s s' : State} (hp : TPre (Y p) s₀)
    (h : Pro p s₀ s) (e₁ : s'.rd = s.rd) (e₂ : s'.wr = s.wr) (e₃ : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (fr : Frame (wrC p s₀ ++ [below (s.gpr .esp) (4 * [Reg.ecx, .eax].length +
      stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) + 4)]) s.mem s'.mem)
    (hs₂ : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * [Reg.ecx, .eax].length)] s₂.mem s'.mem ∧
      (xmssContract p stkX).post (cE p s₀ s) s₂) : Aft p s₀ s' := by
  obtain ⟨s₂, F2, hpost⟩ := hs₂
  have cf := cf_of hp h
  have hn := hk.n32
  have dS := stk_scr hp
  have hE := hp.sp
  rw [Y_stk] at hE
  have h128 := kgStk_ge p
  have eS := cE_scrA hp h
  rw [h.kc.esp] at fr F2
  simp only [List.length_cons, List.length_nil] at fr F2
  have henv : Env p (cE p s₀ s).mem (scrA (cE p s₀ s)) (seedOf p s₀ 2) (a16 p) := by
    rw [eS]
    exact XmssT.env_keep hk.n32 h.env ((cf.mem).mono fun r hr => List.mem_append_right _ hr) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((dS.sub_left (below1_in hp (by omega))).sub_right (Region.sub_prefix (by rw [eT, eL]; omega))).symm
  -- what the call's frame and the return keep in `scratch`
  have kC : ∀ {o l : Nat}, o + l ≤ scratchLen →
      bytesAt (cE p s₀ s).mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l := fun {o l} hl =>
    Proof.MlKem.bytesAt_frame cf.mem (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((dS.sub_left (below1_in hp (by omega))).sub_right (sub_scr _ hl)).symm) (by rw [eL] at hl; omega)
  have k2 : ∀ {o l : Nat}, o + l ≤ scratchLen →
      bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s₂.mem (at' (SA s₀) o) l := fun {o l} hl =>
    Proof.MlKem.bytesAt_frame F2 (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((dS.sub_left (below1_in hp (by omega))).sub_right (sub_scr _ hl)).symm) (by rw [eL] at hl; omega)
  have hsk : SkAt p (cE p s₀ s).mem (scrA (cE p s₀ s)) (seedOf p s₀ 0) := by
    show bytesAt _ (at' _ Layout.oSkSeed) p.n = _
    rw [eS, show Layout.oSkSeed = Layout.oKeys + 32 * 0 from rfl, kC (by rw [eK, eL]; omega)]
    exact h.keys 0 (by decide)
  obtain ⟨-, hroot, -, hF⟩ := hpost _ _ _ henv hsk
  rw [eS] at hroot hF
  rw [cE_out hp h, cf.esp] at hF
  refine ⟨h.kc.same (e₃ .esp (by decide)) (e₃ .ebx (by decide)) e₁ e₂ fr fun r hr => ?_, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, scrInW, fun _ h => h⟩
      · exact ⟨_, scrInW, sub_scr _ (by have := hk.sig; rw [eT, eL]; omega)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨_, VG.Proof.MlKem.X86.Top.TPre.cW (Y := Y p) (s₀ := s₀), below_sub (by rw [Y_stk]; omega) ?_⟩
      rw [VG.Proof.MlKem.X86.Top.E1_nat s₀ hp.E0_big]; show kgStk p - 16 ≤ _; omega
  · have hl : Layout.oKeys + 32 * c + p.n ≤ scratchLen := by rw [eK, eL]; omega
    rw [k2 hl, Proof.MlKem.bytesAt_frame hF (fun r hr => ?_) (by omega), kC hl]
    · exact h.keys c hc
    rcases List.mem_append.mp hr with hr | hr
    · exact XmssT.changes_disj hk.n32 _ (.inr (.inl ⟨by rw [eK]; omega, by rw [eK]; omega⟩)) r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact disj_scr _ (by rw [eK, eT]; omega) hl (by have := hk.sig; rw [eT, eL]; omega)
      · exact ((dS.sub_left (stk_in hp (a := stkX) (k := 28) (by omega))).sub_right (sub_scr _ hl)).symm
  · rw [k2 (by rw [eM, eL]; omega), hroot]


end Call

/-! ## The blocks the taint analysis checks -/

theorem b0_taint : ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block b0) hc).isSome = true := ⟨_, by taint_decide⟩
theorem ldSk_taint : ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block ldSk) hc).isSome = true := ⟨_, by taint_decide⟩
theorem ldPk_taint : ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block ldPk) hc).isSome = true := ⟨_, by taint_decide⟩

theorem b1_taint {p : Params} (hps : Sets p) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block (b1 p)) hc).isSome = true := by
  rcases hps with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem t0_taint {p : Params} (hps : Sets p ∨ p = sha2_128s) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (t0 p)) hc).isSome = true := by
  rcases hps with (rfl | rfl | rfl) | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem skC_taint {p : Params} (hps : Sets p ∨ p = sha2_128s) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block (skC p)) hc).isSome = true := by
  rcases hps with (rfl | rfl | rfl) | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem pkC_taint {p : Params} (hps : Sets p ∨ p = sha2_128s) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block (pkC p)) hc).isSome = true := by
  rcases hps with (rfl | rfl | rfl) | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

/-! ## The pieces -/

section Pieces
variable {p : Params}

theorem esp_eq {s₀ s₀' s s' : State} (hq : TPub (Y p) lk s₀ s₀') (h : KC p s₀ s) (h' : KC p s₀' s') :
    s.gpr .esp = s'.gpr .esp := by
  rw [h.esp, h'.esp, VG.Proof.MlKem.X86.Top.TPub.E1 hq]

theorem ebx_eq {s₀ s₀' s s' : State} (hq : TPub (Y p) lk s₀ s₀') (h : KC p s₀ s) (h' : KC p s₀' s') :
    s.gpr .ebx = s'.gpr .ebx := by
  rw [h.ebx, h'.ebx, hq.2.1 3 (lt_n (by decide))]

/-- Registers that both runs agree on: `esp`, `ebx`, and `esi` as argument `i`. -/
theorem regs3 {s₀ s₀' s s' : State} (hq : TPub (Y p) lk s₀ s₀') (h : KC p s₀ s) (h' : KC p s₀' s') {i : Nat}
    (hi : i < 4) (e : s.gpr .esi = arg s₀ i) (e' : s'.gpr .esi = arg s₀' i) :
    ∀ r ∈ [Reg.esp, .ebx, .esi], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact esp_eq hq h h'
  · exact ebx_eq hq h h'
  · rw [e, e', hq.2.1 i (lt_n hi)]

theorem regs1 {s₀ s₀' s s' : State} (hq : TPub (Y p) lk s₀ s₀') (h : KC p s₀ s) (h' : KC p s₀' s') :
    ∀ r ∈ [Reg.esp], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact esp_eq hq h h'

theorem p0_piece : Piece (TPre (Y p)) (TPub (Y p) lk) (fun s₀ s => s = P0 s₀) (A1 p) (.block b0) := by
  obtain ⟨hc, ht⟩ := b0_taint
  refine pieceSse [.esp] (fun s₀ s hp e => ?_) (fun s₀ s₀' s s' _ _ hq e e' r hr => ?_) ht
  · subst e
    have ea3 : addr (E1 s₀) (20 + 4 * 3) = argAddr s₀ 3 := Proof.MlKem.X86.P0_argAddr s₀ 3
    have ea0 : addr (E1 s₀) (20 + 4 * 0) = argAddr s₀ 0 := Proof.MlKem.X86.P0_argAddr s₀ 0
    have hd : (⟨(E0 s₀).setWidth 64 - 16#64, 16⟩ : Region).Disjoint ⟨argAddr s₀ 0, 4 * (Y p).n⟩ := by
      rw [hp.fr16]; exact hp.stk_g.sub_left hp.frame_sub
    refine wp_ldm (B := E1 s₀) rfl (by rw [ea3]; exact Proof.MlKem.X86.P0_argIn (lt_n (by decide)) hp.sp' hp.gwr)
      fun t₁ u₁ => ?_
    refine wp_ldm (B := E1 s₀) (by rw [u₁.other _ (by decide)])
      (by rw [u₁.rd, u₁.wr, ea0]; exact Proof.MlKem.X86.P0_argIn (lt_n (by decide)) hp.sp' hp.gwr)
      fun t₂ u₂ => WP.block_nil ⟨⟨by rw [u₂.other _ (by decide), u₁.other _ (by decide)], by rw [u₂.rd, u₁.rd],
        by rw [u₂.wr, u₁.wr], ?_, by rw [u₂.mem, u₁.mem]; exact Frame.refl _ _⟩, ?_⟩
    · rw [u₂.other _ (by decide), u₁.gpr, ea3]
      exact Proof.MlKem.X86.P0_arg hp.E0_big (lt_n (by decide)) hp.sp' hd
    · rw [u₂.gpr, u₁.mem, ea0]
      exact Proof.MlKem.X86.P0_arg hp.E0_big (lt_n (by decide)) hp.sp' hd
  · simp only [List.mem_singleton] at hr; subst hr
    rw [e, e']; exact VG.Proof.MlKem.X86.Top.TPub.E1 hq

theorem p1_piece (hps : Sets p) : Piece (TPre (Y p)) (TPub (Y p) lk) (A1 p) (Pro p) (.block (b1 p)) := by
  obtain ⟨hc, ht⟩ := b1_taint hps
  exact pieceSse [.esp, .ebx, .esi] (fun s₀ s hp h => pro_wp (Ok.of hps) hps.fam hp h)
    (fun _ _ _ _ _ _ hq h h' => regs3 hq h.kc h'.kc (i := 0) (by decide) h.esi h'.esi) ht

theorem call_piece {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat} (hk : Ok p) (hst : stkX + 28 ≤ kgStk p)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (Pro p) (Aft p)
      (Impl.MlKem.X86.callWith [.ecx, .eax] f.xmssName (Impl.SlhDsa.X86.Shake.xmssCode p f)) := by
  refine Piece.callWith hvX.1 hvX.2.1 hspX (by decide) (by decide) rdC (wrC p) (fun s₀ s hp h => ?_)
    (fun s₀ s hp h => ⟨call_pre hk hst hp h, ?_, ?_⟩) (fun s₀ s₀' s s' hp hp' hq h h' => ?_)
    (fun s₀ s s' hp h e₁ e₂ e₃ fr hs₂ => call_after hk hst hsuX hp h e₁ e₂ e₃ fr hs₂)
  · have hE := hp.sp
    rw [Y_stk] at hE
    rw [h.kc.esp, VG.Proof.MlKem.X86.Top.E1_nat s₀ hp.E0_big]
    simp only [List.length_cons, List.length_nil]; omega
  · refine Covers.of_sub fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · simp only [rdC, List.mem_singleton] at hr; subst hr
      refine ⟨below (s.gpr .esp) (4 * [Reg.ecx, .eax].length), List.mem_append_right _ (List.mem_cons_self ..), 0,
        ?_, by simp⟩
      rw [h.kc.esp]; simp
    · have hw := scrW hp h.kc.wr
      simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hw), 0, by simp, by simp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hw), Layout.oSigTmp, rfl,
          by show Layout.oSigTmp + p.xmssSigLen ≤ scratchLen; have := hk.sig; rw [eT, eL]; omega⟩
  · refine Covers.of_sub fun r hr => ?_
    have hw := scrW hp h.kc.wr
    simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ hw, 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ hw, Layout.oSigTmp, rfl, by show Layout.oSigTmp + p.xmssSigLen ≤ scratchLen; have := hk.sig; rw [eT, eL]; omega⟩
  · have e1 := VG.Proof.MlKem.X86.Top.TPub.E1 hq
    have e3 : arg s₀ 3 = arg s₀' 3 := hq.2.1 3 (lt_n (by decide))
    have cf := cf_of hp h
    have cf' := cf_of hp' h'
    refine ⟨by simp only [rdC, e1], by simp only [wrC, SA, e3], esp_eq hq h.kc h'.kc, ?_, ?_, ?_⟩
    · show (cE p s₀ s).gpr .ebx = (cE p s₀' s').gpr .ebx; rw [cf.ebx, cf'.ebx, e3]
    · show (cE p s₀ s).gpr .esp = (cE p s₀' s').gpr .esp; rw [cf.esp, cf'.esp, hq.1]
    · show arg (cE p s₀ s) 0 = arg (cE p s₀' s') 0; rw [cf.a0, cf'.a0, e3]

theorem q0_piece (hps : Sets p ∨ p = sha2_128s) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (Aft p) (T1 p) (.block (t0 p)) := by
  obtain ⟨hc, ht⟩ := t0_taint hps
  refine pieceSse [.esp, .ebx] (fun s₀ s hp h => t0_wp (Ok.ofK hps) hp h)
    (fun _ _ _ _ _ _ hq h h' r hr => ?_) ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact esp_eq hq h.kc h'.kc
  · exact ebx_eq hq h.kc h'.kc

theorem q1_piece : Piece (TPre (Y p)) (TPub (Y p) lk) (T1 p) (WithEsi (T1 p) 1) (.block ldSk) := by
  obtain ⟨hc, ht⟩ := ldSk_taint
  refine pieceSse [.esp] (fun s₀ s hp h => (ld_ok hp h.kc (i := 1) (by decide)).mono fun t ⟨kc, e, m⟩ =>
    ⟨⟨kc, by rw [Keys, m]; exact h.keys, by rw [m]; exact h.root⟩, e⟩)
    (fun _ _ _ _ _ _ hq h h' => regs1 hq h.kc h'.kc) ht

theorem q2_piece (hps : Sets p ∨ p = sha2_128s) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (WithEsi (T1 p) 1) (T3 p) (.block (skC p)) := by
  obtain ⟨hc, ht⟩ := skC_taint hps
  exact pieceSse [.esp, .ebx, .esi] (fun s₀ s hp h => sk_wp (Ok.ofK hps) hp h)
    (fun _ _ _ _ _ _ hq h h' => regs3 hq h.base.kc h'.base.kc (i := 1) (by decide) h.esi h'.esi) ht

theorem q3_piece : Piece (TPre (Y p)) (TPub (Y p) lk) (T3 p) (WithEsi (T3 p) 2) (.block ldPk) := by
  obtain ⟨hc, ht⟩ := ldPk_taint
  refine pieceSse [.esp] (fun s₀ s hp h => (ld_ok hp h.t1.kc (i := 2) (by decide)).mono fun t ⟨kc, e, m⟩ =>
    ⟨⟨⟨kc, by rw [Keys, m]; exact h.t1.keys, by rw [m]; exact h.t1.root⟩, by rw [SkDone, m]; exact h.sk⟩, e⟩)
    (fun _ _ _ _ _ _ hq h h' => regs1 hq h.t1.kc h'.t1.kc) ht

theorem q4_piece (hps : Sets p ∨ p = sha2_128s) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (WithEsi (T3 p) 2) (Done p) (.block (pkC p)) := by
  obtain ⟨hc, ht⟩ := pkC_taint hps
  exact pieceSse [.esp, .ebx, .esi] (fun s₀ s hp h => pk_wp (Ok.ofK hps) hp h)
    (fun _ _ _ _ _ _ hq h h' => regs3 hq h.base.t1.kc h'.base.t1.kc (i := 2) (by decide) h.esi h'.esi) ht

/-- The keys out, after the call: `PK.root`, then `sk` and `pk`. -/
theorem tail_piece (hps : Sets p ∨ p = sha2_128s) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (Aft p) (Done p) (.block (tailC p)) :=
  Piece.append (q0_piece hps) (Piece.append q1_piece (Piece.append (q2_piece hps)
    (Piece.append q3_piece (q4_piece hps))))

theorem body_piece {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat} (hps : Sets p) (hst : stkX ≤ 100)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (fun s₀ s => s = P0 s₀) (Done p) (body p f) :=
  Piece.seq (Piece.append p0_piece (p1_piece hps))
    (Piece.seq (call_piece (Ok.of hps) (by rw [kgStk_shake hps.fam]; omega) hvX hspX hsuX) (tail_piece (.inl hps)))

end Pieces


/-! ## The whole function -/

section Whole
variable {p : Params}

theorem nosp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .esp) = true) :
    NoSp (.block is) :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

theorem fp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .ebp) = true) :
    noFp (.block is) = true :=
  noFp_of_instrs fun i hi => by simpa using List.all_eq_true.mp h i hi

theorem body_nosp {f : Impl.SlhDsa.X86.Shake.Fns} (hps : Sets p) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    NoSp (body p f) := by
  have h₁ : NoSp (.block (b0 ++ b1 p)) := by
    rcases hps with rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  have h₂ : NoSp (.block (tailC p)) := by
    rcases hps with rfl | rfl | rfl <;> exact nosp_list (by kernel_rfl)
  exact NoSp.seq h₁ (NoSp.seq (NoSp.callWith hspX) h₂)

theorem body_fp {f : Impl.SlhDsa.X86.Shake.Fns} (hps : Sets p) (hspX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    noFp (body p f) = true := by
  have h₁ : noFp (.block (b0 ++ b1 p)) = true := by
    rcases hps with rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  have h₂ : noFp (.block (tailC p)) = true := by
    rcases hps with rfl | rfl | rfl <;> exact fp_list (by kernel_rfl)
  exact noFp_seq h₁ (noFp_seq (Fp.callWith hspX) h₂)

/-- Key generation writes `esp` only by frames and calls. -/
theorem keyGen_nosp {f : Impl.SlhDsa.X86.Shake.Fns} (hps : Sets p) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    NoSp (Impl.SlhDsa.X86.Shake.keyGen p f) := by
  rw [keyGen_eq]; exact NoSp.leaf (body_nosp hps hspX)

/-- Key generation writes `esp` only by frames and calls. -/
theorem keyGen_fp {f : Impl.SlhDsa.X86.Shake.Fns} (hps : Sets p) (hspX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    noFp (Impl.SlhDsa.X86.Shake.keyGen p f) = true := by
  rw [keyGen_eq]; exact Fp.leaf (body_fp hps hspX)

/-- The stack key generation's frames and calls use: its frame, the call's
arguments and return address, and `xmssTree`'s. -/
theorem keyGen_stackUse {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat}
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) :
    stackUse (Impl.SlhDsa.X86.Shake.keyGen p f) ≤ stkX + 28 := by
  rw [keyGen_eq]
  simp only [body, Impl.MlKem.X86.leaf, Impl.MlKem.X86.callWith, Impl.MlKem.X86.saveRegs, stackUse, frameBytes,
    List.length_cons, List.length_nil]
  have h : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) + 4 + 4 * (0 + 1 + 1) ≤ stkX + 12 := by omega
  calc _ ≤ (stkX + 12) + 4 * (0 + 1 + 1 + 1 + 1) :=
        Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _, Nat.max_le.mpr ⟨h, Nat.zero_le _⟩⟩,
          Nat.zero_le _⟩) _
    _ = stkX + 28 := by omega

theorem leaf_piece {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat} (hps : Sets p) (hst : stkX ≤ 100)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX)
    (hfpX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    Piece (TPre (Y p)) (TPub (Y p) lk) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (Done p s₀) s₀ s')
      (Impl.MlKem.X86.leaf (body p f)) :=
  Piece.leaf (WK p) (body_nosp hps hspX) (body_fp hps hfpX) (fun _ hp => ⟨hp.E0_big, by have := hp.sp'; rw [Y_n] at this; omega⟩)
    (fun _ hp => hp.hW) (fun _ _ _ _ hq => hq.1)
    ((body_piece hps hst hvX hspX hsuX).mono (fun _ _ _ h => h) fun _ _ _ h => ⟨h.kc.leafEnd, h⟩)

/-- The postcondition, from `Done` and the leaf's frame. -/
theorem done_post {s₀ s s' : State} {k : Nat} (hp : TPre (Y p) s₀) (hd : Done p s₀ s)
    (hm : Frame [frameR s₀] s.mem s'.mem) : (keyGenContract p X86.abi k).post s₀ s' := by
  have dSk : ∀ r ∈ [frameR s₀], Region.Disjoint ⟨SKA s₀, 4 * p.n⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((hp.stk_a 1 (lt_n (by decide))).sub_left hp.frame_sub).symm
  have dPk : ∀ r ∈ [frameR s₀], Region.Disjoint ⟨PKA s₀, 2 * p.n⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((hp.stk_a 2 (lt_n (by decide))).sub_left hp.frame_sub).symm
  have esk : bytesAt s'.mem (SKA s₀) (4 * p.n) = _ :=
    (Proof.MlKem.bytesAt_frame hm dSk (by have := skfit hp; omega)).trans hd.sk
  have epk : bytesAt s'.mem (PKA s₀) (2 * p.n) = _ :=
    (Proof.MlKem.bytesAt_frame hm dPk (by have := pkfit hp; omega)).trans hd.pk
  sig_post [keyGenContract, keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [show p.skLen = 4 * p.n from rfl, show p.pkLen = 2 * p.n from rfl, esk, epk,
    chunk_bytesAt _ _ (c := 3) (by decide), chunk_bytesAt _ _ (c := 3) (by decide),
    chunk_bytesAt _ _ (c := 3) (by decide)]
  simp only [rootOf, a16, root_adrs, keyGenInternal]

/-- Key generation, for any `xmssTree` verified with at most 100 bytes of
stack, meets `keyGenContract` with 128. -/
theorem keyGen_verified {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat} (hps : Sets p) (hst : stkX ≤ 100)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX)
    (hfpX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.keyGen p f) (keyGenContract p X86.abi 128) := by
  rw [keyGen_eq, ← kgStk_shake hps.fam]
  refine Piece.verified (((leaf_piece hps hst hvX hspX hsuX hfpX).pre_mono (fun _ h => pre_of h)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (sat (.inl hps))
  have hp := pre_of h₀
  obtain ⟨habi, -, -, s, hd, hm, -⟩ := hq
  exact ⟨habi, done_post hp hd hm⟩

end Whole


end VG.Proof.SlhDsa.X86.KeyGen
