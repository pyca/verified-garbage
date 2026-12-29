module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeOut
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeOut
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHAKE) on x86-64: `wotsLeaves8`, verified

`wotsLeaves8` meets `wots4Contract` for the layouts of 16 and 32 bytes
(`verified`): what it computes is `wots_correct`; and two runs leak the same
trace, since each group of chains is constant time by the taint analysis from
the registers `Base` and the chain's index fix, and the rest is as in
`wotsLeaves4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Proof.SlhDsa.X86_64.Wots4

/-- What the proof of `wotsLeaves8` asks of a group's code for a layout. -/
structure Group (Λ : Layout) : Prop where
  nomx : NoMx Λ
  ct : ∀ {P : State → State → Prop}, (∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) →
    RelCT isa P (group Λ) fun _ _ => True
  nosp : NoSp (group Λ)
  start : NoSp (Wots.start Λ)
  leaves : ∀ name {t4 : Prog isa}, NoSp t4 → NoSp (Wots.leaves Λ name t4)

theorem ct16 {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) :
    RelCT isa P (group ⟨16, 35⟩) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct32 {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ chainR, x.gpr r = y.gpr r) :
    RelCT isa P (group ⟨32, 67⟩) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem group16 : Group ⟨16, 35⟩ where
  nomx := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  ct := ct16
  nosp := nospB (by kernel_rfl)
  start := nospB (by kernel_rfl)
  leaves := fun _ _ hT => nosp_seq (nosp_seq (nosp_block (by kernel_rfl)) (fun i hi => hT i hi)) (nospB (by kernel_rfl))

theorem group32 : Group ⟨32, 67⟩ where
  nomx := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  ct := ct32
  nosp := nospB (by kernel_rfl)
  start := nospB (by kernel_rfl)
  leaves := fun _ _ hT => nosp_seq (nosp_seq (nosp_block (by kernel_rfl)) (fun i hi => hT i hi)) (nospB (by kernel_rfl))

variable {p : Params} {stk : Nat} {σ₁ σ₂ : State} {S sig : Addr} {kp idx₁ idx₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-- The chains, in two runs. -/
theorem chains_rel (hE₁ : Entry p stk σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p stk σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (H : Ok p stk) (G : Group (L p)) :
    RelCT isa (fun a b => ChainInv hE₁ 0 a ∧ ChainInv hE₂ 0 b) (.loop (group (L p)) .ne)
      (fun a b => ChainInv hE₁ p.len a ∧ ChainInv hE₂ p.len b) := by
  have hl := H.sz.len
  refine RelCT.mono (RelCT.loop (fun n a b => 1 ≤ n ∧ n ≤ p.len ∧ ChainInv hE₁ (p.len - n) a ∧ ChainInv hE₂ (p.len - n) b) (fun n => ?_) p.len)
    (fun _ _ h => ⟨by omega_using [hl], Nat.le_refl _, by rw [Nat.sub_self]; exact h.1, by rw [Nat.sub_self]; exact h.2⟩) fun _ _ h => h
  by_cases h₁ : 1 ≤ n
  swap
  · exact RelCT.of_false fun _ _ h => h₁ h.1
  by_cases h₂ : n ≤ p.len
  swap
  · exact RelCT.of_false fun _ _ h => h₂ h.2.1
  have hi : p.len - n < p.len := by omega_using [h₁, h₂]
  refine RelCT.mono (RelCT.wp
      (F₁ := fun (u : State) => ChainInv hE₁ (min (p.len - n + 2) p.len) u ∧ u.zf = some (decide (min (p.len - n + 2) p.len = p.len)))
      (F₂ := fun (u : State) => ChainInv hE₂ (min (p.len - n + 2) p.len) u ∧ u.zf = some (decide (min (p.len - n + 2) p.len = p.len)))
      (G.ct (P := fun a b => ChainInv hE₁ (p.len - n) a ∧ ChainInv hE₂ (p.len - n) b) fun _ _ h => chain_eq hsp h.1.base h.2.base h.1.r13 h.2.r13)
      fun a b ⟨ha, hb⟩ => ⟨group_ok H G.nomx hi ha, group_ok H G.nomx hi hb⟩)
    (fun _ _ ⟨_, _, h⟩ => h) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  refine ⟨by rw [eval_ne za, eval_ne zb], fun hf => ?_, fun ht => ?_⟩
  · by_cases e : min (p.len - n + 2) p.len = p.len
    · rw [e] at ha hb; exact ⟨ha, hb⟩
    · rw [eval_ne za, decide_eq_false e] at hf; cases hf
  · by_cases e : min (p.len - n + 2) p.len = p.len
    · rw [eval_ne za, decide_eq_true e] at ht; cases ht
    · refine ⟨p.len - min (p.len - n + 2) p.len, by omega_using [h₁, h₂], by omega_using [e], by omega_using [], ?_⟩
      rw [show p.len - (p.len - min (p.len - n + 2) p.len) = min (p.len - n + 2) p.len by omega_using []]; exact ⟨ha, hb⟩

theorem wots_rel (hE₁ : Entry p stk σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p stk σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (hz : Sz p) (hf : p.family = .shake) (G : Group (L p)) (T : Thash4Impl p.family p.n) (name : String)
    (hs : stk = 8 + T.stack) : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (wotsLeaves8 (L p) name T.code) fun _ _ => True := by
  subst hs
  have H := ok_of hz hf T
  exact relSeq (B₁ := ChainInv hE₁ 0) (B₂ := ChainInv hE₂ 0)
    (ct_start hz.lays fun _ _ ⟨e₁, e₂⟩ => by rw [e₁, e₂]; exact entry_eq hE₁ hE₂ hsp)
    (fun _ e => by rw [e]; exact start_ok hE₁ hz) (fun _ e => by rw [e]; exact start_ok hE₂ hz)
    (relSeq (B₁ := ChainInv hE₁ p.len) (B₂ := ChainInv hE₂ p.len)
      (RelCT.mono (chains_rel hE₁ hE₂ hsp H G) (fun _ _ h => h) fun _ _ _ => trivial)
      (fun _ h => chains_ok H G.nomx h) (fun _ h => chains_ok H G.nomx h)
      (relSeq (B₁ := Base hE₁) (B₂ := Base hE₂) (leaves_rel hE₁ hE₂ hsp hz T name rfl)
        (fun _ h => WP.mono (leaves_ok hE₁ hz T name rfl h) fun _ h' => h'.1)
        (fun _ h => WP.mono (leaves_ok hE₂ hz T name rfl h) fun _ h' => h'.1)
        (ct_restore fun _ _ h => base_eq hsp h.1 h.2)))

/-- `wotsLeaves8` meets `wots4Contract`, for every implementation of `thash4`. -/
theorem verified (hz : Sz p) (hf : p.family = .shake) (G : Group (L p)) (T : Thash4Impl p.family p.n) (name : String) :
    Verified X86_64.target (wotsLeaves8 (L p) name T.code) (wots4Contract p (8 + T.stack)) :=
  ⟨wots_correct hz hf G.nomx T name, ct_of_rel fun hE₁ hE₂ hsp => wots_rel hE₁ hE₂ hsp hz hf G T name rfl,
    ⟨wsat p, wsat_pre hz (by have := T.stack_le; omega_using [this])⟩⟩

theorem nosp (G : Group (L p)) (T : Thash4Impl p.family p.n) (name : String) : NoSp (wotsLeaves8 (L p) name T.code) :=
  nosp_seq G.start (nosp_seq (fun i hi => G.nosp i hi) (nosp_seq (G.leaves name T.nosp) (nosp_block (by kernel_rfl))))

theorem depth (Λ : Layout) (name : String) (t4 : Prog isa) : (wotsLeaves8 Λ name t4).depth = t4.depth + 1 := by
  have e : Impl.Sha3.X86_64.X4R.permute8R.depth = 0 := by kernel_rfl
  simp [wotsLeaves8, Wots.start, Wots.setup, Wots.lanes, Wots.laneLoop, group, step, out, Wots.outLanes, Wots.leafCopy, Impl.Sha3.X86_64.X4.permute8C, Wots.leaves, thashCall, Code.depth, e]

/-- `wotsLeaves8` over `T`. -/
theorem wotsFn (hz : Sz p) (hf : p.family = .shake) (G : Group (L p)) (T : Thash4Impl p.family p.n) (name : String) :
    WotsFn p T (wotsLeaves8 (L p) name T.code) :=
  ⟨verified hz hf G T name, nosp G T name, depth (L p) name T.code⟩

end VG.Proof.SlhDsa.X86_64.WotsShake
