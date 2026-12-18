module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkBase
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkBase
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: the values, and each lane's tree

The values `forsPk` computes, as functions of its entry state `s₀`: the FORS
indices of the digest (`Ix`), each lane's tree `min(t₀ + k', k - 1)` (`tk`)
and its leaf number (`leafN`), the nodes of a tree's path (`nodeF`). The
indices, and with them every address and branch, depend only on what the
contract makes public (`Ix_pub`). `treeOf` puts a lane's tree and its
signature's address in `ecx` and `esi` (`treeOf_piece`).
-/

-- separate module: one stage of the proof of `forsPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (adrsOf path)

section Values
variable (p : Params) (s₀ : State)

/-- The key pair. -/
def kpN : Nat := (arg s₀ 1).toNat

/-- The digest. -/
def mdOf : List Byte := mdAt p s₀.mem (scrA s₀)

/-- Index `t` of the digest. -/
def Ix (t : Nat) : Nat := (base2b (mdOf p s₀) p.a p.k).getD t 0

/-- Lane `k'`'s tree in the group from `t₀`. -/
def tk (t₀ k' : Nat) : Nat := min (t₀ + k') (p.k - 1)

/-- Tree `t`'s leaf, in the sequence of all trees' leaves. -/
def leafN (t : Nat) : Nat := t * 2 ^ p.a + Ix p s₀ t

/-- The FORS signature. -/
def sigF : List Byte := bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.forsSigLen

/-- Tree `t`'s authentication path. -/
def authF (t : Nat) : List Byte := ((sigF p s₀).drop (p.n * (t * (p.a + 1) + 1))).take (p.a * p.n)

/-- Tree `t`'s leaf node, `F` of its private key value. -/
def leafF (t : Nat) : List Byte :=
  F p (pkS p s₀) (adrsOf (a16S p s₀) 3 (kpN s₀) 0 (leafN p s₀ t)) (chunk (sigF p s₀) p.n (t * (p.a + 1)))

/-- Tree `t`'s node at height `z` of its path. -/
def nodeF (t z : Nat) : List Byte :=
  path p (pkS p s₀) (a16S p s₀) 3 (kpN s₀) (leafN p s₀ t) (authF p s₀ t) z (leafF p s₀ t)

end Values

/-- `forsPk`'s precondition and public data, for `thash4`'s stack `stk4`. -/
abbrev FPre (p : Params) (stk4 : Nat) : State → Prop := (forsPkContract p (stk4 + 36)).pre
abbrev FPub (p : Params) (stk4 : Nat) : State → State → Prop := (forsPkContract p (stk4 + 36)).pub

theorem FPre.base {p : Params} {stk4 : Nat} {s₀ : State} (h : FPre p stk4 s₀) : Base p stk4 p.forsSigLen s₀ :=
  ⟨h.1, h.2⟩

theorem bytesAt_take' (m : Mem) (a : Addr) {k n : Nat} (h : k ≤ n) : (bytesAt m a n).take k = bytesAt m a k := by
  simp only [bytesAt, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The digest is public. -/
theorem mdOf_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : FPub p stk4 s₀ s₀') : mdOf p s₀ = mdOf p s₀' := by
  obtain ⟨hb, -, -, -, -, hd⟩ := hp
  have e := congrArg (List.take p.mdLen) hd
  rw [bytesAt_take' _ _ (by omega), bytesAt_take' _ _ (by omega)] at e
  simp only [mdOf, mdAt, scrA, hb]
  simpa [scrA, hb] using e

theorem Ix_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : FPub p stk4 s₀ s₀') (t : Nat) : Ix p s₀ t = Ix p s₀' t := by
  simp only [Ix, mdOf_pub hp]

theorem leafN_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : FPub p stk4 s₀ s₀') (t : Nat) :
    leafN p s₀ t = leafN p s₀' t := by
  simp only [leafN, Ix_pub hp]

theorem Ix_lt (p : Params) (s₀ : State) (t : Nat) : Ix p s₀ t < 2 ^ p.a := base2b_getD_lt _ _ _ _

theorem leafN_lt {p : Params} (s₀ : State) {t : Nat} (ht : t < p.k) : leafN p s₀ t < p.k * 2 ^ p.a := by
  have := Ix_lt p s₀ t
  have : (t + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ ht
  simp only [leafN]; rw [Nat.succ_mul] at this; omega

theorem k2a {p : Params} (hp : FP p) : p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 :=
  Nat.mul_le_mul hp.k (Nat.pow_le_pow_right (by decide) hp.a)

/-- Variable `i` of frame 2. -/
abbrev V2 (s₀ : State) (m : Mem) (i : Nat) : BitVec 32 := m.readW (at' (scrA s₀) (Layout.oVar 2 i)) 32

/-! ## What the stages of a group hold -/

section Preds
variable (p : Params) (s₀ : State) (m : Mem)

/-- The indices at `oFidx`. -/
def FidxOk : Prop := ∀ t < p.k, m.readW (at' (scrA s₀) (Layout.oFidx + 8 * t)) 32 = BitVec.ofNat 32 (Ix p s₀ t)

/-- The roots of the trees below `T`, in lane 0 of `B`. -/
def RootsOk (T : Nat) : Prop :=
  ∀ t < T, bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + t * p.n)) p.n = nodeF p s₀ t p.a

/-- Group `g` begins: variable 0 is `4g`, the indices, the roots before it. -/
def GOk (g : Nat) : Prop := V2 s₀ m 0 = BitVec.ofNat 32 (4 * g) ∧ FidxOk p s₀ m ∧ RootsOk p s₀ m (min (4 * g) p.k)

/-- Lane `k'` is ready for the leaf of tree `t`. -/
def LeafReady (k' t : Nat) : Prop :=
  V2 s₀ m (2 + k') = BitVec.ofNat 32 (leafN p s₀ t) ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 16)) 16 =
    toByte 3 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte (leafN p s₀ t) 4 ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n = chunk (sigF p s₀) p.n (t * (p.a + 1))

/-- Lane `k'` holds the node at height `z` of tree `t`. -/
def LaneOk (k' t z : Nat) : Prop :=
  V2 s₀ m (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ z) ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 16)) 8 = toByte 3 4 ++ toByte (kpN s₀) 4 ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n = nodeF p s₀ t z

/-- Lane `k'` is ready for the node at height `z + 1` of tree `t`. -/
def UpReady (k' t z : Nat) : Prop :=
  V2 s₀ m (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ (z + 1)) ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 16)) 16 =
    toByte 3 4 ++ toByte (kpN s₀) 4 ++ toByte (z + 1) 4 ++ toByte (leafN p s₀ t / 2 ^ (z + 1)) 4 ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) (2 * p.n) =
    if leafN p s₀ t / 2 ^ z % 2 = 0 then nodeF p s₀ t z ++ chunk (authF p s₀ t) p.n z
    else chunk (authF p s₀ t) p.n z ++ nodeF p s₀ t z

end Preds

section Agree
variable {p : Params} {s₀ : State} {m m' : Mem} {P : Nat → Prop}

theorem GOk.agree {g : Nat} (h : GOk p s₀ m g) (ha : SAgree (scrA s₀) m m' P)
    (h₀ : ∀ i < 4, P (Layout.oVar 2 0 + i)) (h₁ : ∀ t < p.k, ∀ i < 4, P (Layout.oFidx + 8 * t + i))
    (h₂ : ∀ i < min (4 * g) p.k * p.n, P (Layout.laneB 0 + p.n + 32 + i)) : GOk p s₀ m' g := by
  obtain ⟨e₀, e₁, e₂⟩ := h
  refine ⟨by rw [V2, ha.word h₀]; exact e₀, fun t ht => by rw [ha.word (h₁ t ht)]; exact e₁ t ht,
    fun t ht => ?_⟩
  rw [ha.bytes fun i hi => ?_]
  · exact e₂ t ht
  · have : (t + 1) * p.n ≤ min (4 * g) p.k * p.n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at this
    have := h₂ (t * p.n + i) (by omega)
    rwa [← Nat.add_assoc] at this

theorem LeafReady.agree {k' t : Nat} (h : LeafReady p s₀ m k' t) (ha : SAgree (scrA s₀) m m' P)
    (h₀ : ∀ i < 4, P (Layout.oVar 2 (2 + k') + i)) (h₁ : ∀ i < 16 + p.n, P (Layout.laneA k' + p.n + 16 + i)) :
    LeafReady p s₀ m' k' t := by
  obtain ⟨e₀, e₁, e₂⟩ := h
  refine ⟨by rw [V2, ha.word h₀]; exact e₀, by rw [ha.bytes fun i hi => h₁ i (by omega)]; exact e₁, ?_⟩
  rw [ha.bytes fun i hi => by have := h₁ (16 + i) (by omega); rwa [← Nat.add_assoc] at this]; exact e₂

theorem LaneOk.agree {k' t z : Nat} (h : LaneOk p s₀ m k' t z) (ha : SAgree (scrA s₀) m m' P)
    (h₀ : ∀ i < 4, P (Layout.oVar 2 (2 + k') + i)) (h₁ : ∀ i < 8, P (Layout.laneA k' + p.n + 16 + i))
    (h₂ : ∀ i < p.n, P (Layout.laneA k' + p.n + 32 + i)) : LaneOk p s₀ m' k' t z := by
  obtain ⟨e₀, e₁, e₂⟩ := h
  exact ⟨by rw [V2, ha.word h₀]; exact e₀, by rw [ha.bytes h₁]; exact e₁, by rw [ha.bytes h₂]; exact e₂⟩

theorem UpReady.agree {k' t z : Nat} (h : UpReady p s₀ m k' t z) (ha : SAgree (scrA s₀) m m' P)
    (h₀ : ∀ i < 4, P (Layout.oVar 2 (2 + k') + i)) (h₁ : ∀ i < 16 + 2 * p.n, P (Layout.laneA k' + p.n + 16 + i)) :
    UpReady p s₀ m' k' t z := by
  obtain ⟨e₀, e₁, e₂⟩ := h
  refine ⟨by rw [V2, ha.word h₀]; exact e₀, by rw [ha.bytes fun i hi => h₁ i (by omega)]; exact e₁, ?_⟩
  rw [ha.bytes fun i hi => by have := h₁ (16 + i) (by omega); rwa [← Nat.add_assoc] at this]; exact e₂

end Agree

/-! ## Registers both runs agree on -/

section Agree
variable {p : Params} {stk4 : Nat} {s₀ s₀' s s' : State}

theorem ag_ebx (hp : FPub p stk4 s₀ s₀') (hb : Body p stk4 s₀ s) (hb' : Body p stk4 s₀' s') :
    s.gpr .ebx = s'.gpr .ebx := by rw [hb.ebx, hb'.ebx, hp.1]

theorem ag_esp (hp : FPub p stk4 s₀ s₀') (hb : Body p stk4 s₀ s) (hb' : Body p stk4 s₀' s') :
    s.gpr .esp = s'.gpr .esp := by rw [hb.esp, hb'.esp]; simp only [E0, hp.2.1]

end Agree

/-! ## A lane's tree: `treeOf` -/

section TreeOf
variable {p : Params} {stk4 : Nat} (hp : FP p)
include hp

/-- `treeOf k'` from a state whose variable 0 is `t₀`: `ecx` the tree `tk t₀ k'`,
`esi` its signature, `sig + tk·(a + 1)·n`. -/
theorem treeOf_piece (k' : Nat) (hk' : k' < 4) (t₀ : Nat) (ht₀ : t₀ < p.k) (M : State → Mem → Prop)
    (hM : ∀ s₀ m, FPre p stk4 s₀ → M s₀ m → V2 s₀ m 0 = BitVec.ofNat 32 t₀) :
    Piece (FPre p stk4) (FPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem)
      (fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem ∧ s.gpr .ecx = BitVec.ofNat 32 (tk p t₀ k') ∧
        s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (tk p t₀ k' * ((p.a + 1) * p.n)))
      (Impl.SlhDsa.X86.Verify.treeOf p k') := by
  have hk := hp.k; have hn := hp.n32
  let B₁ : State → State → Prop := fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem ∧
    s.gpr .ecx = BitVec.ofNat 32 (t₀ + k') ∧ s.cf = some (decide (t₀ + k' < p.k))
  let B₂ : State → State → Prop := fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem ∧
    s.gpr .ecx = BitVec.ofNat 32 (tk p t₀ k')
  have p₁ : Piece (FPre p stk4) (FPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem) B₁
      (.block [.mov .ecx (.mem (Impl.SlhDsa.X86.Fors.var 0)), .alu .add .ecx (.imm (BitVec.ofNat 32 k')),
        .alu .cmp .ecx (.imm (BitVec.ofNat 32 p.k))]) := by
    refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hm⟩ => ?_) (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (hc := .block [] 1) (by kernel_rfl)
    have h := h₀.base
    refine wp_ldm rfl (by rw [addr_ebx h hb (by rw [oVar_eq]; omega)]; exact inS' h hb (by rw [oVar_eq]; omega))
      fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_cmpi fun s₃ u₃ c₃ _ => WP.block_nil ?_
    have e₁ : s₁.gpr .ecx = BitVec.ofNat 32 t₀ := by
      rw [u₁.gpr, addr_ebx h hb (by rw [oVar_eq]; omega)]; exact hM s₀ s.mem h₀ hm
    have e₂ : s₂.gpr .ecx = BitVec.ofNat 32 (t₀ + k') := by rw [u₂.gpr, e₁, BitVec.ofNat_add]
    refine ⟨hb.regs (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.mem, u₂.mem, u₁.mem])
      (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]), by rw [u₃.mem, u₂.mem, u₁.mem]; exact hm,
      by rw [u₃.gpr, e₂], ?_⟩
    rw [c₃, e₂, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have p₂ : Piece (FPre p stk4) (FPub p stk4) B₁ B₂
      (.ite .ae (.block [.mov .ecx (.imm (BitVec.ofNat 32 (p.k - 1)))]) (.block [])) := by
    refine Piece.ite (fun _ => !decide (t₀ + k' < p.k)) (fun s₀ s _ ⟨_, _, _, hc⟩ => by
      show s.cf.map (!·) = _; rw [hc]; rfl) (fun _ _ _ _ _ => rfl) ?_ ?_
    · refine pieceSse [] (fun s₀ s _ ⟨⟨hb, hm, _, _⟩, hc⟩ => wp_movi fun s₁ u₁ => WP.block_nil
        ⟨hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact hm,
          by rw [u₁.gpr]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
             simp only [tk]; congr 1; omega⟩)
        (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (hc := .block [] 1) (by kernel_rfl)
    · exact Piece.skip fun s₀ s _ ⟨⟨hb, hm, he, _⟩, hc⟩ => ⟨hb, hm, by
        rw [he]; simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
        simp only [tk]; congr 1; omega⟩
  have p₃ : Piece (FPre p stk4) (FPub p stk4) B₂
      (fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem ∧ s.gpr .ecx = BitVec.ofNat 32 (tk p t₀ k') ∧
        s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (tk p t₀ k' * ((p.a + 1) * p.n)))
      (.block ([.mov .esi (.reg .ecx)] ++ (Impl.SlhDsa.X86.mulN ((p.a + 1) * p.n) .esi ++
        [.alu .add .esi (.mem Impl.SlhDsa.X86.Fors.aSig)]))) := by
    refine pieceSse [.ecx, .esp] (fun s₀ s h₀ ⟨hb, hm, he⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he⟩ ⟨hb', _, he'⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [he, he']
        · exact ag_esp hpb hb hb') (hc := .block [] 1) (by kernel_rfl)
    have h := h₀.base
    refine wp_mov fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_addm rfl ?_ fun s₃ u₃ => WP.block_nil ?_
    · rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, u₂.other _ (by decide), u₁.other _ (by decide)]
      rw [show (20 + 4 * 0 : Nat) = 20 + 4 * 0 from rfl, addr_arg hb]; exact inArg h hb (by decide)
    · have ea : s₂.mem.readW (addr (s₂.gpr .esp) (20 + 4 * 0)) 32 = arg s₀ 0 := by
        rw [u₂.other _ (by decide), u₁.other _ (by decide), addr_arg hb, u₂.mem, u₁.mem]
        exact h.keepArg hn hb (by decide)
      refine ⟨hb.regs (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.mem, u₂.mem, u₁.mem])
        (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
        (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]),
        by rw [u₃.mem, u₂.mem, u₁.mem]; exact hm,
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), he], ?_⟩
      rw [u₃.gpr, ea, u₂.gpr, u₁.gpr, he, BitVec.add_comm, BitVec.ofNat_mul_ofNat]
  exact Piece.seq p₁ (Piece.seq p₂ p₃)

end TreeOf

end VG.Proof.SlhDsa.X86.VerifyPk
