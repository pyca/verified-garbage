module

import VerifiedGarbage.Proof.Framework.X86_64.CallInlineRel
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHA2) on x86-64: the vector `wotsLeaves4`, verified

`Vec.wotsLeaves` meets `wots4Contract`, for the operations of AVX-512 and of
AVX2 (`verified`): what it computes is `wots_correct`; and two runs leak the
same trace, since each group of chains is constant time by the taint analysis
from the registers `Base` and the chain's index fix, and the rest is as in
`wotsLeaves4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Proof.SlhDsa.X86_64.Wots4

open VG.Spec.SlhDsa (sha2_128s)

/-- What the proof of `Vec.wotsLeaves` asks of a group's code for the
operations `V`. -/
structure Group (V : Vec) : Prop where
  ok : Ok V
  nomx : NoMx V
  ct : ∀ {P : State → State → Prop}, (∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) →
    RelCT isa P V.group.inline fun _ _ => True
  nosp : NoSp V.group

theorem ct_avx512 {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) :
    RelCT isa P avx512.group.inline fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_avx2 {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) :
    RelCT isa P avx2.group.inline fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem group_avx512 : Group avx512 where
  ok := avx512_ok
  nomx := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  ct := ct_avx512
  nosp := nospB (by kernel_rfl)

theorem group_avx2 : Group avx2 where
  ok := avx2_ok
  nomx := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  ct := ct_avx2
  nosp := nospB (by kernel_rfl)

variable {V : Vec} {stk : Nat} {σ₁ σ₂ : State} {S sig : Addr} {kp idx₁ idx₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-- The chains, in two runs. -/
theorem chains_rel (hE₁ : Entry sha2_128s stk σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry sha2_128s stk σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (G : Group V) :
    RelCT isa (fun a b => ChainInv hE₁ 0 a ∧ ChainInv hE₂ 0 b) (.loop V.group.inline .ne)
      (fun a b => ChainInv hE₁ 35 a ∧ ChainInv hE₂ 35 b) := by
  have hG := rowsLen G.ok
  refine RelCT.mono (RelCT.loop (fun n a b => 1 ≤ n ∧ n ≤ 35 ∧ ChainInv hE₁ (35 - n) a ∧ ChainInv hE₂ (35 - n) b) (fun n => ?_) 35)
    (fun _ _ h => ⟨by decide, Nat.le_refl _, h.1, h.2⟩) fun _ _ h => h
  by_cases h₁ : 1 ≤ n
  swap
  · exact RelCT.of_false fun _ _ h => h₁ h.1
  by_cases h₂ : n ≤ 35
  swap
  · exact RelCT.of_false fun _ _ h => h₂ h.2.1
  have hi : 35 - n < 35 := by omega_using [h₁, h₂]
  refine RelCT.mono (RelCT.wp
      (F₁ := fun (u : State) => ChainInv hE₁ (min (35 - n + V.G) 35) u ∧ u.zf = some (decide (min (35 - n + V.G) 35 = 35)))
      (F₂ := fun (u : State) => ChainInv hE₂ (min (35 - n + V.G) 35) u ∧ u.zf = some (decide (min (35 - n + V.G) 35 = 35)))
      (G.ct (P := fun a b => ChainInv hE₁ (35 - n) a ∧ ChainInv hE₂ (35 - n) b) fun _ _ h => chain_eq hsp h.1.base h.2.base h.1.r13 h.2.r13)
      fun a b ⟨ha, hb⟩ => ⟨group_ok G.ok G.nomx hi ha, group_ok G.ok G.nomx hi hb⟩)
    (fun _ _ ⟨_, _, h⟩ => h) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  refine ⟨by rw [eval_ne za, eval_ne zb], fun hf => ?_, fun ht => ?_⟩
  · by_cases e : min (35 - n + V.G) 35 = 35
    · rw [e] at ha hb; exact ⟨ha, hb⟩
    · rw [eval_ne za, decide_eq_false e] at hf; cases hf
  · by_cases e : min (35 - n + V.G) 35 = 35
    · rw [eval_ne za, decide_eq_true e] at ht; cases ht
    · refine ⟨35 - min (35 - n + V.G) 35, by omega_using [h₁, h₂, hG], by omega_using [e], by omega_using [], ?_⟩
      rw [show 35 - (35 - min (35 - n + V.G) 35) = min (35 - n + V.G) 35 by omega_using []]; exact ⟨ha, hb⟩

/-- The call of the chains, in two runs. -/
theorem chainsCall_rel {k : Nat} (hE₁ : Entry sha2_128s (8 + k) σ₁ S sig kp idx₁ pk₁ a₁ sk₁)
    (hE₂ : Entry sha2_128s (8 + k) σ₂ S sig kp idx₂ pk₂ a₂ sk₂) (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (h8 : 8 ≤ k) (hk : k ≤ 16) (G : Group V) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (.call V.cname V.chains) fun _ _ => True := by
  have h₁ := hE₁.call sz hk
  have h₂ := hE₂.call sz hk
  have hs : σ₁.callEntry.gpr .rsp = σ₂.callEntry.gpr .rsp := by rw [State.callEntry_rsp, State.callEntry_rsp, hsp]
  refine RelCT.callBody (R := fun a b => a = σ₁.callEntry ∧ b = σ₂.callEntry) ?_ (fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact ⟨rfl, rfl⟩)
    fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact hsp
  refine RelCT.of_inline G.nomx.inl
    (fun _ _ ⟨e₁, e₂⟩ => by
      rw [e₁, e₂]
      obtain ⟨_, _, x₁, _⟩ := chainsI_ok G.ok G.nomx h₁
      obtain ⟨_, _, x₂, _⟩ := chainsI_ok G.ok G.nomx h₂
      exact ⟨⟨_, _, x₁⟩, _, _, x₂⟩)
    (fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact ⟨entry_clear h8 hk h₁, entry_clear h8 hk h₂⟩)
    (fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact hs) ?_
  rw [chains_inline]
  exact RelCT.mono (relSeq (B₁ := ChainInv h₁ 0) (B₂ := ChainInv h₂ 0)
    (ct_start sz.lays fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact entry_eq h₁ h₂ hs)
    (fun _ e => by rw [e]; exact start_ok h₁ sz) (fun _ e => by rw [e]; exact start_ok h₂ sz)
    (chains_rel h₁ h₂ hs G)) (fun _ _ h => h) fun _ _ _ => trivial

theorem wots_rel (hE₁ : Entry sha2_128s stk σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry sha2_128s stk σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (G : Group V) (T : Thash4Impl .sha2 16) (h8 : 8 ≤ T.stack) (name : String) (hs : stk = 8 + T.stack) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (V.wotsLeaves name T.code) fun _ _ => True := by
  subst hs
  exact relSeq (B₁ := ChainInv hE₁ 35) (B₂ := ChainInv hE₂ 35) (chainsCall_rel hE₁ hE₂ hsp h8 T.stack_le G)
    (fun _ e => by rw [e]; exact chainsCall_ok G.ok G.nomx h8 T.stack_le hE₁) (fun _ e => by rw [e]; exact chainsCall_ok G.ok G.nomx h8 T.stack_le hE₂)
    (relSeq (B₁ := Base hE₁) (B₂ := Base hE₂) (leaves_rel hE₁ hE₂ hsp sz T name rfl)
      (fun _ h => WP.mono (leaves_ok hE₁ sz T name rfl h) fun _ h' => h'.1)
      (fun _ h => WP.mono (leaves_ok hE₂ sz T name rfl h) fun _ h' => h'.1)
      (ct_restore fun _ _ h => base_eq hsp h.1 h.2))

/-- The vector `wotsLeaves4` meets `wots4Contract`, for every implementation of `thash4`. -/
theorem verified (G : Group V) (T : Thash4Impl .sha2 16) (h8 : 8 ≤ T.stack) (name : String) :
    Verified X86_64.target (V.wotsLeaves name T.code) (wots4Contract sha2_128s (8 + T.stack)) :=
  ⟨wots_correct G.ok G.nomx T h8 name, ct_of_rel fun hE₁ hE₂ hsp => wots_rel hE₁ hE₂ hsp G T h8 name rfl,
    ⟨wsat sha2_128s, wsat_pre sz (by have := T.stack_le; omega_using [this])⟩⟩

theorem nosp (G : Group V) (T : Thash4Impl .sha2 16) (name : String) : NoSp (V.wotsLeaves name T.code) :=
  nosp_seq (fun i hi => nosp_seq (a := Wots.start L) (b := V.group) (nospB (by kernel_rfl)) G.nosp i hi)
    (nosp_seq (nosp_seq (nosp_seq (nosp_block (by kernel_rfl)) (fun i hi => T.nosp i hi)) (nospB (by kernel_rfl)))
      (nosp_block (by kernel_rfl)))

theorem depth (V : Vec) (name : String) {t4 : Prog isa} (h : 1 ≤ t4.depth) : (V.wotsLeaves name t4).depth = t4.depth + 1 := by
  simp [Vec.wotsLeaves, Vec.chains, Wots.start, Wots.setup, Wots.lanes, Wots.laneLoop, Vec.group, Vec.out, Wots.outLanes, Wots.leafCopy, Vec.step, Vec.hash, Vec.rounds8, Wots.leaves, thashCall, Code.depth]
  exact Nat.max_eq_right (Nat.succ_le_succ h)

/-- The vector `wotsLeaves4` over `T`. -/
theorem wotsFn (G : Group V) (T : Thash4Impl .sha2 16) (h8 : 8 ≤ T.stack) (hd : 1 ≤ T.code.depth) (name : String) : WotsFn sha2_128s T (V.wotsLeaves name T.code) :=
  ⟨verified G T h8 name, nosp G T name, depth V name hd⟩

end VG.Proof.SlhDsa.X86_64.WotsSha2
