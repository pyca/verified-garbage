module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkForsLeaf
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: the heights of a group

`forsUpLane k'` sets lane `k'` of `A` up for the node at height `z + 1` of
its tree's path: its node and the authentication path's node `z`, in the
order bit `z` of its leaf number says, and the address's height and index
(`forsUpLane_piece`); `forsUp` does it for the four lanes, calls `H`, and
counts the height (`forsUp_piece`).
-/

-- separate module: one stage of the proof of `forsPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf path)

/-! ## The code -/

section Code
variable (p : Params) (k' : Nat)

def upB1 : List Instr :=
  [.mov .edx (.mem (Impl.SlhDsa.X86.Fors.var 1)), .alu .add .edx (.imm 1)] ++ (mulN p.n .edx ++
    [.alu .add .esi (.reg .edx), .mov .eax (.mem (Impl.SlhDsa.X86.Fors.var (2 + k'))), .alu .and .eax (.imm 1)])

def upC1 : List Instr := copyWords .ebx (Layout.laneA k' + (p.n + 32) + p.n) .esi 0 (p.n / 4)

def upC2 : List Instr :=
  copyWords .ebx (Layout.laneA k' + (p.n + 32) + p.n) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4) ++
    copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4)

def upB2 : List Instr :=
  [.mov .ecx (.mem (Impl.SlhDsa.X86.Fors.var 1)), .alu .add .ecx (.imm 1)] ++
    (setFieldR .ebx (Layout.laneA k' + p.n + 24) .ecx ++
    ([.mov .edx (.mem (Impl.SlhDsa.X86.Fors.var (2 + k'))), .shift .shr .edx 1,
      .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] ++
    setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx))

theorem forsUpLane_eq : Impl.SlhDsa.X86.Verify.forsUpLane p k' =
    .seq (Impl.SlhDsa.X86.Verify.treeOf p k')
      (.seq (.block (upB1 p k')) (.seq (.ite .e (.block (upC1 p k')) (.block (upC2 p k'))) (.block (upB2 p k')))) :=
  rfl

end Code

/-! ## Constant time of the blocks -/

theorem upB1_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (upB1 p k')) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem upB2_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (upB2 p k')) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem copy_esi_ebx2 (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .esi d₁)), .store (Impl.MlKem.X86.at_ .ebx d₂) .eax] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem copy_esi_ebx2_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .esi d₁), .movdquStore (Impl.MlKem.X86.at_ .ebx d₂) .xmm1] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem copy_ebx_ebx2 (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx d₁)), .store (Impl.MlKem.X86.at_ .ebx d₂) .eax] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem copy_ebx_ebx2_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .ebx d₁), .movdquStore (Impl.MlKem.X86.at_ .ebx d₂) .xmm1] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem upC1_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (upC1 p k')) (.block [] 1)).isSome = true := by
  rw [check_block, upC1, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_esi_ebx2 copy_esi_ebx2_x _ _ _ [])

theorem upC2_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (upC2 p k')) (.block [] 1)).isSome = true := by
  rw [check_block, upC2, ← List.append_nil (copyWords .ebx (Layout.laneA k' + (p.n + 32)) _ _ _)]
  exact congrArg Option.isSome ((checkBlock_copy copy_ebx_ebx2 copy_ebx_ebx2_x _ _ _ _).trans
    (checkBlock_copy copy_esi_ebx2 copy_esi_ebx2_x _ _ _ []))

/-! ## Arithmetic -/

theorem and1_beq {x : Nat} (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x &&& 1 == 0) = decide (x % 2 = 0) := by
  have e : (BitVec.ofNat 32 x &&& 1).toNat = x % 2 := by
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 (2 ^ 1 - 1) from rfl, Proof.MlKem.X86.toNat_and_mask _ 1 (by decide),
      toNat_ofNat_lt hx, Nat.pow_one]
  by_cases h : x % 2 = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h'; apply h; rw [← e, h']; rfl

theorem shr1 {x : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 x >>> 1 = BitVec.ofNat 32 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [Proof.MlKem.X86.toNat_shr, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), Nat.pow_one]

/-- Node `z` of a tree's authentication path, in the signature. -/
theorem chunk_authF (p : Params) (s₀ : State) (t : Nat) {z : Nat} (hz : z < p.a) :
    chunk (authF p s₀ t) p.n z = chunk (sigF p s₀) p.n (t * (p.a + 1) + 1 + z) := by
  simp only [chunk, authF, List.drop_take, List.take_take, List.drop_drop]
  have : p.n ≤ p.a * p.n - p.n * z := by
    have : (z + 1) * p.n ≤ p.a * p.n := Nat.mul_le_mul_right _ hz
    rw [Nat.succ_mul, Nat.mul_comm z] at this; omega
  rw [Nat.min_eq_left this, ← Nat.mul_add]

theorem esi_up (t a n z : Nat) : t * ((a + 1) * n) + (z + 1) * n = n * (t * (a + 1) + 1 + z) := by grind

/-! ## The blocks -/

/-- Lane `k'` with its node and the authentication path's node `z` in order. -/
def PairOk (p : Params) (s₀ : State) (m : Mem) (k' t z : Nat) : Prop :=
  V2 s₀ m (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ z) ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 16)) 8 = toByte 3 4 ++ toByte (kpN s₀) 4 ∧
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) (2 * p.n) =
    if leafN p s₀ t / 2 ^ z % 2 = 0 then nodeF p s₀ t z ++ chunk (authF p s₀ t) p.n z
    else chunk (authF p s₀ t) p.n z ++ nodeF p s₀ t z

section
variable {p : Params} {stk4 : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 p.forsSigLen s₀)
  (hb : Body p stk4 s₀ s)
include hp h hb

theorem upB1_ok {k' t z : Nat} (hk' : k' < 4) (ht : t < p.k)
    (hv1 : V2 s₀ s.mem 1 = BitVec.ofNat 32 z) (hv : V2 s₀ s.mem (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ z))
    (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (t * ((p.a + 1) * p.n))) (hz : z < p.a) :
    WP isa (.block (upB1 p k')) s (fun s' => Body p stk4 s₀ s' ∧ s'.mem = s.mem ∧
      s'.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (t * (p.a + 1) + 1 + z)) ∧
      s'.zf = some (decide (leafN p s₀ t / 2 ^ z % 2 = 0))) := by
  have hL := leafN_lt s₀ ht (p := p)
  have hkn := k2a hp
  simp only [upB1, mulN, List.cons_append, List.nil_append]
  refine wp_ldm rfl (by rw [addr_ebx h hb (by rw [oVar_eq]; omega)]; exact inS' h hb (by rw [oVar_eq]; omega))
    fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_imul3 fun s₃ u₃ => wp_add fun s₄ u₄ _ => ?_
  have b₄ : Body p stk4 s₀ s₄ := hb.regs (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  have m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine wp_ldm rfl (by rw [addr_ebx h b₄ (by rw [oVar_eq]; omega)]; exact inS' h b₄ (by rw [oVar_eq]; omega))
    fun s₅ u₅ => wp_andiZ fun s₆ u₆ z₆ => WP.block_nil ⟨b₄.regs (by rw [u₆.rd, u₅.rd]) (by rw [u₆.wr, u₅.wr])
      (by rw [u₆.mem, u₅.mem]) (by rw [u₆.other _ (by decide), u₅.other _ (by decide)])
      (by rw [u₆.other _ (by decide), u₅.other _ (by decide)]), by rw [u₆.mem, u₅.mem, m₄], ?_, ?_⟩
  · have e₁ : s₁.gpr .edx = BitVec.ofNat 32 z := by
      rw [u₁.gpr, addr_ebx h hb (by rw [oVar_eq]; omega)]; exact hv1
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, e₁, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hesi, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat, esi_up]
  · rw [z₆, u₅.gpr, addr_ebx h b₄ (by rw [oVar_eq]; omega), m₄]
    rw [V2] at hv
    rw [hv, and1_beq (by have := Nat.div_le_self (leafN p s₀ t) (2 ^ z); omega)]

/-- The authentication path's node after the lane's node. -/
theorem upC1_ok {k' t z : Nat} (hk' : k' < 4) (ht : t < p.k) (hz : z < p.a)
    (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (t * (p.a + 1) + 1 + z))) :
    WP isa (.block (upC1 p k')) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) (2 * p.n) =
        bytesAt s.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n ++ chunk (authF p s₀ t) p.n z ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 32 + p.n ∨ Layout.laneA k' + p.n + 32 + p.n + p.n ≤ x))) := by
  have hn := hp.n32
  have hso := forsSig_off (p := p) ht (j := 1 + z) (by omega)
  rw [show t * (p.a + 1) + (1 + z) = t * (p.a + 1) + 1 + z by omega] at hso
  have eA := laneA_eq k'
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA k' + (p.n + 32) + p.n))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * (t * (p.a + 1) + 1 + z)))
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h hesi (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h hb (by omega))
    (by exact inSig h hb (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s' c => ?_
  rw [n4 hp] at c
  have ha := agree_frame1 c.frame (by omega)
  refine ⟨hb.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega), ?_,
    ha.mono fun x ⟨hx, h'⟩ => ⟨hx, by omega⟩⟩
  rw [show 2 * p.n = p.n + p.n by omega, bytesAt_add, ha.bytes fun i hi => ⟨by omega, by omega⟩]
  simp only [at', ofNat_add'] at c ⊢
  rw [show Layout.laneA k' + p.n + 32 + p.n = Layout.laneA k' + (p.n + 32) + p.n by omega, c.bytes,
    sig_chunk hp h hb hso, chunk_authF p s₀ t hz]

/-- The authentication path's node before the lane's node. -/
theorem upC2_ok {k' t z : Nat} (hk' : k' < 4) (ht : t < p.k) (hz : z < p.a)
    (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (t * (p.a + 1) + 1 + z))) :
    WP isa (.block (upC2 p k')) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) (2 * p.n) =
        chunk (authF p s₀ t) p.n z ++ bytesAt s.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 32 ∨ Layout.laneA k' + p.n + 32 + 2 * p.n ≤ x))) := by
  have hn := hp.n32
  have hso := forsSig_off (p := p) ht (j := 1 + z) (by omega)
  rw [show t * (p.a + 1) + (1 + z) = t * (p.a + 1) + 1 + z by omega] at hso
  have eA := laneA_eq k'
  refine WP.block_append (WP.mono (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA k' + (p.n + 32) + p.n))
    (S := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (by exact inS h hb (by omega))
    (by exact inS' h hb (by omega))
    (Offset.disjoint _ (by omega) (by omega) (by omega)) (by omega)) fun s₁ c₁ => ?_)
  rw [n4 hp] at c₁
  have hb₁ : Body p stk4 s₀ s₁ := hb.write c₁.rd c₁.wr (c₁.gpr _ (by decide)) (c₁.gpr _ (by decide)) c₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  have hesi₁ : s₁.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (t * (p.a + 1) + 1 + z)) := by
    rw [c₁.gpr _ (by decide), hesi]
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s₁)
    (D := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * (t * (p.a + 1) + 1 + z)))
    (fun j hj => by rw [addr_ebx h hb₁ (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h hesi₁ (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h hb₁ (by omega))
    (by exact inSig h hb₁ (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s' c => ?_
  rw [n4 hp] at c
  have a₁ := agree_frame1 c₁.frame (by omega)
  have a₂ := agree_frame1 c.frame (by omega)
  refine ⟨hb₁.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega), ?_,
    (a₁.trans a₂).mono fun x ⟨hx, h'⟩ => ⟨⟨hx, by omega⟩, hx, by omega⟩⟩
  rw [show 2 * p.n = p.n + p.n by omega, bytesAt_add]
  simp only [at', ofNat_add'] at c c₁ ⊢
  have g₂ := a₂.bytes (o := Layout.laneA k' + (p.n + 32) + p.n) (l := p.n) fun i hi => ⟨by omega, by omega⟩
  simp only [at'] at g₂
  rw [show Layout.laneA k' + p.n + 32 + p.n = Layout.laneA k' + (p.n + 32) + p.n by omega, g₂, c₁.bytes,
    show Layout.laneA k' + p.n + 32 = Layout.laneA k' + (p.n + 32) by omega, c.bytes,
    sig_chunk hp h hb₁ hso, chunk_authF p s₀ t hz]

/-- The address's height and index, and the leaf number halved. -/
theorem upB2_ok {k' t z : Nat} (hk' : k' < 4) (ht : t < p.k)
    (hv1 : V2 s₀ s.mem 1 = BitVec.ofNat 32 z) (hv : V2 s₀ s.mem (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ z))
    (hz : z < p.a) :
    WP isa (.block (upB2 p k')) s (fun s' => Body p stk4 s₀ s' ∧
      V2 s₀ s'.mem (2 + k') = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ (z + 1)) ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 24)) 4 = toByte (z + 1) 4 ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 28)) 4 = toByte (leafN p s₀ t / 2 ^ (z + 1)) 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 24 ∨ Layout.laneA k' + p.n + 24 + 8 ≤ x) ∧
        (x + 1 ≤ Layout.oVar 2 (2 + k') ∨ Layout.oVar 2 (2 + k') + 4 ≤ x))) := by
  have hn := hp.n32; have ha := hp.a
  have hL := leafN_lt s₀ ht (p := p)
  have hkn := k2a hp
  have hLz : leafN p s₀ t / 2 ^ z < 2 ^ 32 := by have := Nat.div_le_self (leafN p s₀ t) (2 ^ z); omega
  have hLz' : leafN p s₀ t / 2 ^ (z + 1) < 2 ^ 32 := by
    have := Nat.div_le_self (leafN p s₀ t) (2 ^ (z + 1)); omega
  have eA := laneA_eq k'
  have eV := oVar_eq 2 (2 + k')
  simp only [upB2, List.cons_append, List.nil_append]
  refine wp_ldm rfl (by rw [addr_ebx h hb (by rw [oVar_eq]; omega)]; exact inS' h hb (by rw [oVar_eq]; omega))
    fun s₁ u₁ => wp_addi fun s₂ u₂ => ?_
  have b₂ : Body p stk4 s₀ s₂ := hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.mem, u₁.mem])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
  have e₂ : s₂.gpr .ecx = BitVec.ofNat 32 (z + 1) := by
    rw [u₂.gpr, u₁.gpr, addr_ebx h hb (by rw [oVar_eq]; omega)]; rw [V2] at hv1
    rw [hv1, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat]
  refine setFieldR_ok (r := .ecx) (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 24))
    (addr_ebx h b₂ (by omega)) (inS h b₂ (by omega)) fun s₃ f₃ => ?_
  rw [e₂, toNat_ofNat_lt (by omega)] at f₃
  have b₃ : Body p stk4 s₀ s₃ := b₂.write f₃.rd f₃.wr (f₃.gpr _ (by decide)) (f₃.gpr _ (by decide)) f₃.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  have a₃ := agree_frame1 f₃.frame (by omega)
  refine wp_ldm rfl (by rw [addr_ebx h b₃ (by omega)]; exact inS' h b₃ (by omega))
    fun s₄ u₄ => wp_shr (by decide) fun s₅ u₅ _ => wp_stm rfl
      (by rw [u₅.wr, u₄.wr, u₅.other _ (by decide), u₄.other _ (by decide), addr_ebx h b₃ (by omega)]
          exact inS h b₃ (by omega)) fun s₆ u₆ => ?_
  have e₅ : s₅.gpr .edx = BitVec.ofNat 32 (leafN p s₀ t / 2 ^ (z + 1)) := by
    rw [u₅.gpr, u₄.gpr, addr_ebx h b₃ (by omega), a₃.word fun i hi => ⟨by omega, by omega⟩, u₂.mem, u₁.mem]
    rw [V2] at hv; rw [hv, shr1 hLz, Proof.SlhDsa.div_two_pow_succ]
  rw [u₅.other _ (by decide), u₄.other _ (by decide), addr_ebx h b₃ (by omega), e₅] at u₆
  have b₆ : Body p stk4 s₀ s₆ := b₃.write (by rw [u₆.rd, u₅.rd, u₄.rd]) (by rw [u₆.wr, u₅.wr, u₄.wr])
    (by rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide)])
    (by rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide)])
    (by rw [u₆.mem, u₅.mem, u₄.mem]; exact frame_writeW (w := 32) _ _ _) fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by rw [oVars_eq]; omega) (by rw [oVars_eq]; omega)
  have fr₆ : Frame [⟨at' (scrA s₀) (Layout.oVar 2 (2 + k')), 4⟩] s₃.mem s₆.mem := by
    rw [u₆.mem, u₅.mem, u₄.mem]; exact frame_writeW (w := 32) _ _ _
  have a₆ := agree_frame1 fr₆ (by omega)
  refine setFieldR_ok (r := .edx) (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 28))
    (addr_ebx h b₆ (by omega)) (inS h b₆ (by omega)) fun s₇ f₇ => WP.block_nil ?_
  rw [u₆.gpr, e₅, toNat_ofNat_lt (by omega)] at f₇
  have a₇ := agree_frame1 f₇.frame (by omega)
  refine ⟨b₆.write f₇.rd f₇.wr (f₇.gpr _ (by decide)) (f₇.gpr _ (by decide)) f₇.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega), ?_, ?_, f₇.bytes, ?_⟩
  · rw [V2, a₇.word fun i hi => ⟨by omega, by omega⟩, u₆.mem, u₅.mem, u₄.mem, Mem.readW_writeW_self32]
  · rw [a₇.bytes fun i hi => ⟨by omega, by omega⟩, a₆.bytes fun i hi => ⟨by omega, by omega⟩]; exact f₃.bytes
  · have := ((a₃.trans a₆).trans a₇)
    rw [u₂.mem, u₁.mem] at this
    exact this.mono fun x ⟨hx, h₁, h₂⟩ => ⟨⟨⟨hx, by omega⟩, hx, by omega⟩, hx, by omega⟩

end

/-! ## A lane's height -/

/-- Away from the lanes `A` and the lanes' variables of frame 2. -/
def Far (x : Nat) : Prop :=
  x < 2 ^ 32 ∧ 2400 ≤ x ∧ x < 31648 ∧ (x + 1 ≤ 2664 ∨ 2704 ≤ x) ∧ (x + 1 ≤ 3296 ∨ 3808 ≤ x)

theorem GOk.far {p : Params} (hp : FP p) {s₀ : State} {m m' : Mem} {P : Nat → Prop} {g : Nat}
    (h : GOk p s₀ m g) (ha : SAgree (scrA s₀) m m' P) (hP : ∀ x, Far x → P x) : GOk p s₀ m' g := by
  have hR := rootsN hp g; have hk := hp.k; have hn := hp.n32
  refine h.agree ha (fun i hi => hP _ ?_) (fun t ht i hi => hP _ ?_) (fun i hi => hP _ ?_) <;>
    simp only [Far] <;> lo

/-- Before lane `k'` of height `z`: the lanes below it are ready for the
next height, those from it hold the nodes of height `z`. -/
def UpS (p : Params) (s₀ : State) (m : Mem) (g z k' : Nat) : Prop :=
  GOk p s₀ m g ∧ V2 s₀ m 1 = BitVec.ofNat 32 z ∧ (∀ j < k', UpReady p s₀ m j (tk p (4 * g) j) z) ∧
    ∀ j, k' ≤ j → j < 4 → LaneOk p s₀ m j (tk p (4 * g) j) z

/-- Lane `k'` with its pair of nodes in order. -/
def MidS (p : Params) (s₀ : State) (m : Mem) (g z k' : Nat) : Prop :=
  GOk p s₀ m g ∧ V2 s₀ m 1 = BitVec.ofNat 32 z ∧ (∀ j < k', UpReady p s₀ m j (tk p (4 * g) j) z) ∧
    (∀ j, k' + 1 ≤ j → j < 4 → LaneOk p s₀ m j (tk p (4 * g) j) z) ∧ PairOk p s₀ m k' (tk p (4 * g) k') z

theorem forsUpLane_piece {p : Params} {stk4 : Nat} (hp : FP p) (g z k' : Nat) (hk' : k' < 4) (hg : 4 * g < p.k)
    (hz : z < p.a) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g z k')
      (fun s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g z (k' + 1))
      (Impl.SlhDsa.X86.Verify.forsUpLane p k') := by
  have hn := hp.n32
  have ht := tk_lt hp (4 * g) k'
  have eA := laneA_eq k'
  have eV := oVar_eq 2 (2 + k')
  rw [forsUpLane_eq]
  refine Piece.seq (treeOf_piece hp k' hk' (4 * g) hg (fun s₀ m => UpS p s₀ m g z k') (fun _ _ _ hm => hm.1.1)) ?_
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g z k' ∧
      s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (tk p (4 * g) k' * (p.a + 1) + 1 + z)) ∧
      s.zf = some (decide (leafN p s₀ (tk p (4 * g) k') / 2 ^ z % 2 = 0)))
    (pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hu, _, hs⟩ =>
      (upB1_ok hp h₀.base hb hk' ht hu.2.1 (hu.2.2.2 k' (Nat.le_refl _) hk').1 hs hz).mono
        fun s' ⟨hb', hm, hs', hz'⟩ => ⟨hb', by rw [hm]; exact hu, hs', hz'⟩)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (upB1_taint p k')) ?_
  have hRe : ∀ {A : State → State → Prop}, (∀ s₀ s, A s₀ s → Body p stk4 s₀ s ∧
      s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (tk p (4 * g) k' * (p.a + 1) + 1 + z))) →
      ∀ s₀ s₀' s s', FPre p stk4 s₀ → FPre p stk4 s₀' → FPub p stk4 s₀ s₀' → A s₀ s → A s₀' s' →
        ∀ r ∈ [Reg.ebx, .esi], s.gpr r = s'.gpr r := fun hA s₀ s₀' s s' _ _ hpb ha ha' r hr => by
    obtain ⟨hb, hs⟩ := hA _ _ ha; obtain ⟨hb', hs'⟩ := hA _ _ ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ag_ebx hpb hb hb'
    · rw [hs, hs', hpb.2.2.1]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ MidS p s₀ s.mem g z k')
    (Piece.ite (fun s₀ => decide (leafN p s₀ (tk p (4 * g) k') / 2 ^ z % 2 = 0))
      (fun s₀ s _ ⟨_, _, _, hzf⟩ => hzf) (fun _ _ _ _ hpb => by rw [leafN_pub hpb]) ?_ ?_) ?_
  · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨⟨hb, hu, hs, _⟩, hbit⟩ => ?_)
      (hRe fun _ _ ⟨⟨hb, _, hs, _⟩, _⟩ => ⟨hb, hs⟩) (upC1_taint p k')
    refine (upC1_ok hp h₀.base hb hk' ht hz hs).mono fun s' ⟨hb', hmsg, ha⟩ => ⟨hb', ?_⟩
    obtain ⟨hg', hv1, hup, hlo⟩ := hu
    refine ⟨hg'.far hp ha fun x hx => by simp only [Far] at hx; lo, ?_, fun j hj => ?_, fun j hj hj' => ?_, ?_, ?_,
      ?_⟩
    · rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hv1
    · exact (hup j hj).agree ha (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by
        have := laneA_eq j; omega⟩)
    · exact (hlo j (by lo) hj').agree ha (fun i hi => ⟨by lo, by lo⟩)
        (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by lo⟩)
    · rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact (hlo k' (Nat.le_refl _) hk').1
    · rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact (hlo k' (Nat.le_refl _) hk').2.1
    · rw [hmsg, (hlo k' (Nat.le_refl _) hk').2.2, ite_eq_left (of_decide_eq_true hbit)]
  · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨⟨hb, hu, hs, _⟩, hbit⟩ => ?_)
      (hRe fun _ _ ⟨⟨hb, _, hs, _⟩, _⟩ => ⟨hb, hs⟩) (upC2_taint p k')
    refine (upC2_ok hp h₀.base hb hk' ht hz hs).mono fun s' ⟨hb', hmsg, ha⟩ => ⟨hb', ?_⟩
    obtain ⟨hg', hv1, hup, hlo⟩ := hu
    refine ⟨hg'.far hp ha fun x hx => by simp only [Far] at hx; lo, ?_, fun j hj => ?_, fun j hj hj' => ?_, ?_, ?_,
      ?_⟩
    · rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hv1
    · exact (hup j hj).agree ha (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by
        have := laneA_eq j; omega⟩)
    · exact (hlo j (by lo) hj').agree ha (fun i hi => ⟨by lo, by lo⟩)
        (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by lo⟩)
    · rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact (hlo k' (Nat.le_refl _) hk').1
    · rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact (hlo k' (Nat.le_refl _) hk').2.1
    · rw [hmsg, (hlo k' (Nat.le_refl _) hk').2.2, ite_eq_right (of_decide_eq_false hbit)]
  · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hm⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (upB2_taint p k')
    obtain ⟨hg', hv1, hup, hlo, hv, hf8, hmsg⟩ := hm
    refine (upB2_ok hp h₀.base hb hk' ht hv1 hv hz).mono fun s' ⟨hb', hv', h24, h28, ha⟩ => ⟨hb', ?_⟩
    refine ⟨hg'.far hp ha fun x hx => by simp only [Far] at hx; lo,
      by rw [V2, ha.word fun i hi => ⟨by lo, by lo, by lo⟩]; exact hv1, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases e : j = k'
      · subst e
        refine ⟨hv', ?_, by rw [ha.bytes fun i hi => ⟨by lo, by lo, by lo⟩]; exact hmsg⟩
        rw [show (16 : Nat) = 8 + (4 + 4) from rfl, bytesAt_add, bytesAt_add]
        simp only [at', ofNat_add'] at h24 h28 ⊢
        have g₈ := ha.bytes (o := Layout.laneA j + p.n + 16) (l := 8) fun i hi => ⟨by lo, by lo, by lo⟩
        simp only [at'] at g₈
        rw [g₈, hf8, show Layout.laneA j + p.n + 16 + 8 = Layout.laneA j + p.n + 24 by lo, h24,
          show Layout.laneA j + p.n + 24 + 4 = Layout.laneA j + p.n + 28 by lo, h28]
        simp only [List.append_assoc]
      · exact (hup j (by lo)).agree ha (fun i hi => ⟨by lo, by lo, by lo⟩)
          (fun i hi => ⟨by lo, by lo, by lo⟩)
    · exact (hlo j hj hj').agree ha (fun i hi => ⟨by lo, by lo, by lo⟩)
        (fun i hi => ⟨by lo, by lo, by lo⟩)
        (fun i hi => ⟨by lo, by lo, by lo⟩)


/-! ## A height of a group -/

theorem upEnd_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Fors.var 1)), .alu .add .eax (.imm 1),
      .store (Impl.SlhDsa.X86.Fors.var 1) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.a))]) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem forsUp_piece {p : Params} {stk4 : Nat} (hp : FP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4)
    (g z : Nat) (hg : 4 * g < p.k) (hz : z < p.a) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g z 0)
      (fun s₀ s => (Body p stk4 s₀ s ∧ UpS p s₀ s.mem g (z + 1) 0) ∧ isa.eval .ne s = some (decide (z + 1 < p.a)))
      (Impl.SlhDsa.X86.Verify.forsUp p f) := by
  have hn := hp.n32; have ha := hp.a
  refine Piece.seq (forsUpLane_piece hp g z 0 (by decide) hg hz) (Piece.seq (forsUpLane_piece hp g z 1 (by decide) hg hz)
    (Piece.seq (forsUpLane_piece hp g z 2 (by decide) hg hz) (Piece.seq (forsUpLane_piece hp g z 3 (by decide) hg hz)
      (Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem g ∧ V2 s₀ s.mem 1 = BitVec.ofNat 32 z ∧
        ∀ j < 4, LaneOk p s₀ s.mem j (tk p (4 * g) j) (z + 1)) ?_ ?_))))
  · refine (thash_piece ht4.v ht4.sp ht4.su hn (.inl ⟨rfl, rfl⟩) (geoH hp) (fun s₀ h₀ => h₀.base)
      (fun _ _ h₀ h₀' hpb => fpub_regs h₀ h₀' hpb) (fun s₀ m => UpS p s₀ m g z (3 + 1))).mono (fun _ _ _ h => h)
      fun s₀ s' h₀ ⟨hb', m, ⟨hg', hv1, hup, _⟩, he, ha', ho⟩ => ⟨hb', hg'.far hp ha' fun x hx =>
        keepsA hn (by simp only [Far] at hx; lo),
        by rw [V2, ha'.word fun i hi => keepsA hn (by lo)]; exact hv1, fun j hj => ⟨?_, ?_, ?_⟩⟩
    · rw [V2, ha'.word fun i hi => keepsA hn (by lo)]; exact (hup j hj).1
    · rw [ha'.bytes fun i hi => keepsA hn (.inr (.inr ⟨j, hj, by omega, by omega⟩))]
      exact fields8 (hup j hj).2.1
    · have e := ho j hj
      rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega,
        lane_msg he (.inl ⟨rfl, rfl⟩) hj
          (f16 := toByte 3 4 ++ toByte (kpN s₀) 4 ++ toByte (z + 1) 4 ++
            toByte (leafN p s₀ (tk p (4 * g) j) / 2 ^ (z + 1)) 4)
          (M := if leafN p s₀ (tk p (4 * g) j) / 2 ^ z % 2 = 0 then
              nodeF p s₀ (tk p (4 * g) j) z ++ chunk (authF p s₀ (tk p (4 * g) j)) p.n z
            else chunk (authF p s₀ (tk p (4 * g) j)) p.n z ++ nodeF p s₀ (tk p (4 * g) j) z)
          (by rw [← laneA_oA]; exact (hup j hj).2.1) (by rw [← laneA_oA]; exact (hup j hj).2.2),
        hp.fam.tw.H _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte])] at e
      rw [laneA_oA, e]
      simp only [nodeF, path, adrsOf, List.append_assoc]
  · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hg', hv1, hl⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (upEnd_taint p)
    refine (counter_ok h₀.base hb (o := Layout.oVar 2 1) (d := 1) (N := p.a) (by lo) (by lo) hv1 (by omega)
      (by omega)).mono fun s' ⟨hb', hv', ha', hz', _⟩ => ⟨⟨hb', hg'.far hp ha' fun x hx => by simp only [Far] at hx; lo, hv',
        fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j _ hj => (hl j hj).agree ha' (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by lo⟩)
          (fun i hi => ⟨by lo, by lo⟩)⟩, ?_⟩
    · show s'.zf.map (!·) = _
      rw [hz']
      by_cases e : z + 1 = p.a
      · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl

end VG.Proof.SlhDsa.X86.VerifyPk
