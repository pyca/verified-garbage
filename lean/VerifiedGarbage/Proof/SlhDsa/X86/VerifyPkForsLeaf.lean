module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkFors
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: the leaves of a group

`leafLane k'` sets lane `k'` of `A` up for the leaf of its tree: variable
`2 + k'` its leaf number, the address's fields (`FORS_TREE`, the key pair,
height 0, the leaf number) and the private key value from the signature
(`leafBlk_ok`, `leafLane_piece`).
-/

-- separate module: one stage of the proof of `forsPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords)
open VG.Proof.SlhDsa (adrsOf path)

/-- `l` bytes from `o` of `N` bytes. -/
theorem bytesAt_dt (m : Mem) (a : Addr) {o l N : Nat} (h : o + l ≤ N) :
    ((bytesAt m a N).drop o).take l = bytesAt m (a + BitVec.ofNat 64 o) l := by
  rw [show N = o + (l + (N - o - l)) by omega, bytesAt_add, bytesAt_add, List.drop_left' (bytesAt_length' _ _ _),
    List.take_left' (bytesAt_length' _ _ _)]

/-- Chunk `i` of the signature, from the bytes of the signature. -/
theorem sig_chunk {p : Params} {stk4 : Nat} {s₀ s : State} (hp : FP p) (h : Base p stk4 p.forsSigLen s₀)
    (hb : Body p stk4 s₀ s) {i : Nat} (hi : p.n * i + p.n ≤ p.forsSigLen) :
    bytesAt s.mem ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * i)) p.n = chunk (sigF p s₀) p.n i := by
  rw [chunk, sigF, ← h.keepSig hp.n32 hb, bytesAt_dt _ _ hi]

/-- The block of `leafLane` after `treeOf`. -/
def leafBody (p : Params) (k' : Nat) : List Instr :=
  [.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
    .mov .edx (.mem (Impl.MlKem.X86.at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
    .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax),
    .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] ++
  (setField .ebx (Layout.laneA k' + p.n + 16) 3 ++
  (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
  (setField .ebx (Layout.laneA k' + p.n + 24) 0 ++
  (setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx ++
  copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4)))))

theorem leafLane_eq (p : Params) (k' : Nat) :
    Impl.SlhDsa.X86.Verify.leafLane p k' = .seq (Impl.SlhDsa.X86.Verify.treeOf p k') (.block (leafBody p k')) := rfl

theorem n4 {p : Params} (hp : FP p) : 4 * (p.n / 4) = p.n := by have := hp.n; omega

theorem forsSig_off {p : Params} {t j : Nat} (ht : t < p.k) (hj : j ≤ p.a) :
    p.n * (t * (p.a + 1) + j) + p.n ≤ p.forsSigLen := by
  have h₁ : (t * (p.a + 1) + j + 1) * p.n ≤ p.k * (p.a + 1) * p.n := by
    refine Nat.mul_le_mul_right _ ?_
    have : (t + 1) * (p.a + 1) ≤ p.k * (p.a + 1) := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at this; omega
  have e : p.forsSigLen = p.k * (p.a + 1) * p.n := by simp only [Params.forsSigLen, Nat.add_comm 1]
  rw [e, Nat.mul_comm p.n]; rw [Nat.succ_mul] at h₁; omega

/-- The leaf's block: from `ecx` the tree `t` and `esi` its signature. -/
theorem leafBlk_ok {p : Params} {stk4 : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 p.forsSigLen s₀)
    (hb : Body p stk4 s₀ s) {k' t : Nat} (hk' : k' < 4) (ht : t < p.k)
    (hecx : s.gpr .ecx = BitVec.ofNat 32 t) (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (t * ((p.a + 1) * p.n)))
    (hfx : FidxOk p s₀ s.mem) :
    WP isa (.block (leafBody p k')) s (fun s' => Body p stk4 s₀ s' ∧ LeafReady p s₀ s'.mem k' t ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧ (x + 1 ≤ Layout.oVar 2 (2 + k') ∨ Layout.oVar 2 (2 + k') + 4 ≤ x) ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 16 ∨ Layout.laneA k' + p.n + 16 + (16 + p.n) ≤ x))) := by
  have hn := hp.n32; have hk := hp.k; have ha := hp.a
  have hkn := k2a hp
  have hL := leafN_lt s₀ ht (p := p)
  have eA := laneA_eq k'
  have eV := oVar_eq 2 (2 + k')
  have eF := oFidx_eq
  obtain ⟨S, eS⟩ : ∃ S, S = scrA s₀ := ⟨_, rfl⟩
  have hfit := h.fit
  simp only [leafBody, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_add fun s₃ u₃ _ => ?_
  have e₃ : s₃.gpr .eax = s₀.gpr .ebx + BitVec.ofNat 32 (8 * t) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide), hecx, hb.ebx, BitVec.add_comm,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  have hfa : addr (s₃.gpr .eax) Layout.oFidx = at' (scrA s₀) (Layout.oFidx + 8 * t) := by
    rw [addr_scr h e₃ (by omega), Nat.add_comm]
  refine wp_ldm rfl (by rw [hfa, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact inS' h hb (by omega))
    fun s₄ u₄ => wp_mov fun s₅ u₅ => wp_imul3 fun s₆ u₆ => wp_add fun s₇ u₇ _ => ?_
  have m₇ : s₇.mem = s.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have e₇ : s₇.gpr .edx = BitVec.ofNat 32 (leafN p s₀ t) := by
    rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, hfa, u₃.mem, u₂.mem, u₁.mem,
      hfx t ht, u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hecx, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, leafN, Nat.add_comm]
  have b₇ : Body p stk4 s₀ s₇ := hb.regs (by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) m₇
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  have esi₇ : s₇.gpr .esi = s.gpr .esi := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  -- the leaf number to variable `2 + k'`
  refine wp_stm rfl (by rw [addr_ebx h b₇ (by omega)]; exact inS h b₇ (by omega)) fun s₈ u₈ => ?_
  rw [addr_ebx h b₇ (by omega), e₇] at u₈
  have b₈ : Body p stk4 s₀ s₈ := b₇.write u₈.rd u₈.wr (by rw [u₈.gpr]) (by rw [u₈.gpr])
    (by rw [u₈.mem]; exact frame_writeW (w := 32) _ _ _) fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by rw [eV, oVars_eq]; omega) (by rw [eV, oVars_eq]; omega)
  have v₈ : V2 s₀ s₈.mem (2 + k') = BitVec.ofNat 32 (leafN p s₀ t) := by
    rw [V2, u₈.mem, Mem.readW_writeW_self32]
  -- the fields
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 16)) (by decide)
    (addr_ebx h b₈ (by omega)) (inS h b₈ (by omega)) fun s₉ f₉ => ?_
  have b₉ : Body p stk4 s₀ s₉ := b₈.write f₉.rd f₉.wr (f₉.gpr _ (by decide)) (f₉.gpr _ (by decide)) f₉.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  refine setFieldM_ok (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 20))
    (addr_ebx h b₉ (by omega)) (inS h b₉ (by omega)) (by rw [addr_arg b₉]; exact inArg h b₉ (by decide))
    fun s₁₀ f₁₀ => ?_
  rw [addr_arg b₉, h.keepArg hn b₉ (by decide)] at f₁₀
  have b₁₀ : Body p stk4 s₀ s₁₀ := b₉.write f₁₀.rd f₁₀.wr (f₁₀.gpr _ (by decide)) (f₁₀.gpr _ (by decide)) f₁₀.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 24)) (by decide)
    (addr_ebx h b₁₀ (by omega)) (inS h b₁₀ (by omega)) fun s₁₁ f₁₁ => ?_
  have b₁₁ : Body p stk4 s₀ s₁₁ := b₁₀.write f₁₁.rd f₁₁.wr (f₁₁.gpr _ (by decide)) (f₁₁.gpr _ (by decide)) f₁₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  refine setFieldR_ok (r := .edx) (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 28))
    (addr_ebx h b₁₁ (by omega)) (inS h b₁₁ (by omega)) fun s₁₂ f₁₂ => ?_
  have edx₁₁ : s₁₁.gpr .edx = BitVec.ofNat 32 (leafN p s₀ t) := by
    rw [f₁₁.gpr _ (by decide), f₁₀.gpr _ (by decide), f₉.gpr _ (by decide), u₈.gpr, e₇]
  rw [edx₁₁, toNat_ofNat_lt (by omega)] at f₁₂
  have b₁₂ : Body p stk4 s₀ s₁₂ := b₁₁.write f₁₂.rd f₁₂.wr (f₁₂.gpr _ (by decide)) (f₁₂.gpr _ (by decide)) f₁₂.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  -- the private key value
  have esi₁₂ : s₁₂.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (t * (p.a + 1))) := by
    rw [f₁₂.gpr _ (by decide), f₁₁.gpr _ (by decide), f₁₀.gpr _ (by decide), f₉.gpr _ (by decide), u₈.gpr, esi₇,
      hesi, show t * ((p.a + 1) * p.n) = p.n * (t * (p.a + 1)) by rw [← Nat.mul_assoc, Nat.mul_comm]]
  have hso := forsSig_off ht (Nat.zero_le _) (j := 0) (p := p)
  rw [Nat.add_zero] at hso
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s₁₂)
    (D := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * (t * (p.a + 1))))
    (fun j hj => by rw [addr_ebx h b₁₂ (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h esi₁₂ (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h b₁₂ (by omega))
    (by exact inSig h b₁₂ (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s₁₃ c₁₃ => ?_
  rw [n4 hp] at c₁₃
  have b₁₃ : Body p stk4 s₀ s₁₃ := b₁₂.write c₁₃.rd c₁₃.wr (c₁₃.gpr _ (by decide)) (c₁₃.gpr _ (by decide)) c₁₃.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  -- what changed since the store of the leaf number: the lane's fields and message
  have a₉ := agree_frame1 f₉.frame (by omega)
  have a₁₀ := agree_frame1 f₁₀.frame (by omega)
  have a₁₁ := agree_frame1 f₁₁.frame (by omega)
  have a₁₂ := agree_frame1 f₁₂.frame (by omega)
  have a₁₃ := agree_frame1 (o := Layout.laneA k' + (p.n + 32)) c₁₃.frame (by omega)
  have fr₈ : Frame [⟨at' (scrA s₀) (Layout.oVar 2 (2 + k')), 4⟩] s₇.mem s₈.mem := by
    rw [u₈.mem]; exact frame_writeW (w := 32) _ _ _
  have a₈ := agree_frame1 fr₈ (by omega)
  refine ⟨b₁₃, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [V2, (((a₉.trans a₁₀).trans a₁₁).trans a₁₂ |>.trans a₁₃).word fun i hi => by omega]; exact v₈
  · rw [show 16 = 4 + (4 + (4 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add]
    simp only [at', ofNat_add']
    rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega,
      show Layout.laneA k' + p.n + 20 + 4 = Layout.laneA k' + p.n + 24 by omega,
      show Layout.laneA k' + p.n + 24 + 4 = Layout.laneA k' + p.n + 28 by omega]
    have g₁ := ((((a₁₀.trans a₁₁).trans a₁₂).trans a₁₃).bytes (o := Layout.laneA k' + p.n + 16) (l := 4)
      fun i hi => by omega)
    have g₂ := (((a₁₁.trans a₁₂).trans a₁₃).bytes (o := Layout.laneA k' + p.n + 20) (l := 4) fun i hi => by omega)
    have g₃ := ((a₁₂.trans a₁₃).bytes (o := Layout.laneA k' + p.n + 24) (l := 4) fun i hi => by omega)
    have g₄ := (a₁₃.bytes (o := Layout.laneA k' + p.n + 28) (l := 4) fun i hi => by omega)
    simp only [at'] at g₁ g₂ g₃ g₄
    rw [g₁, g₂, g₃, g₄, f₉.bytes, f₁₀.bytes, f₁₁.bytes, f₁₂.bytes]
    simp only [List.append_assoc, kpN]
  · rw [show Layout.laneA k' + p.n + 32 = Layout.laneA k' + (p.n + 32) by omega, c₁₃.bytes]
    exact sig_chunk hp h b₁₂ hso
  · have := (((((a₈.trans a₉).trans a₁₀).trans a₁₁).trans a₁₂).trans a₁₃)
    rw [m₇] at this
    refine this.mono fun x ⟨hx, h₁, h₂⟩ => ?_
    refine ⟨⟨⟨⟨⟨⟨hx, h₁⟩, hx, by omega⟩, hx, by omega⟩, hx, by omega⟩, hx, by omega⟩, hx, by omega⟩

/-! ## Constant time of the block -/

/-- The leaf's block, but the copy, keeps `τr [ebx, ecx, esi, esp]`. -/
theorem leafHead_taint (p : Params) (k' : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .ecx, .esi, .esp])
      (([.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
        .mov .edx (.mem (Impl.MlKem.X86.at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
        .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax),
        .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] : List Instr) ++
      (setField .ebx (Layout.laneA k' + p.n + 16) 3 ++
      (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      (setField .ebx (Layout.laneA k' + p.n + 24) 0 ++
      setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx)))) = some (τr [.ebx, .ecx, .esi, .esp]) := by
  kernel_rfl

theorem copy_esi_ebx (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .ecx, .esi, .esp])
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .esi d₁)), .store (Impl.MlKem.X86.at_ .ebx d₂) .eax] =
      some (τr [.ebx, .ecx, .esi, .esp]) := by
  kernel_rfl

theorem copy_esi_ebx_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .ecx, .esi, .esp])
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .esi d₁), .movdquStore (Impl.MlKem.X86.at_ .ebx d₂) .xmm1] =
      some (τr [.ebx, .ecx, .esi, .esp]) := by
  kernel_rfl

theorem leafBody_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx, .esi, .esp]) (.block (leafBody p k')) (.block [] 1)).isSome = true := by
  rw [check_block]
  have e : leafBody p k' = ([.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
        .mov .edx (.mem (Impl.MlKem.X86.at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
        .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax),
        .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] ++
      (setField .ebx (Layout.laneA k' + p.n + 16) 3 ++
      (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      (setField .ebx (Layout.laneA k' + p.n + 24) 0 ++
      setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx)))) ++
      (copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4) ++ []) := by
    simp only [leafBody, List.append_assoc, List.append_nil]
  rw [e]
  exact congrArg Option.isSome ((checkBlock_app (A := VG.X86.sseTaint) (leafHead_taint p k') _).trans
    (checkBlock_copy copy_esi_ebx copy_esi_ebx_x _ _ _ []))

/-! ## A lane's leaf, and the leaves of a group -/

theorem tk_lt {p : Params} (hp : FP p) (t₀ k' : Nat) : tk p t₀ k' < p.k := by
  have := hp.k1; simp only [tk]; omega

theorem rootsN {p : Params} (hp : FP p) (g : Nat) : min (4 * g) p.k * p.n ≤ 35 * 32 :=
  Nat.mul_le_mul (by have := hp.k; omega) hp.n32

theorem leafLane_piece {p : Params} {stk4 : Nat} (hp : FP p) (g k' : Nat) (hk' : k' < 4) (hg : 4 * g < p.k) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ (GOk p s₀ s.mem g ∧ ∀ j < k', LeafReady p s₀ s.mem j (tk p (4 * g) j)))
      (fun s₀ s => Body p stk4 s₀ s ∧ (GOk p s₀ s.mem g ∧ ∀ j < k' + 1, LeafReady p s₀ s.mem j (tk p (4 * g) j)))
      (Impl.SlhDsa.X86.Verify.leafLane p k') := by
  rw [leafLane_eq]
  refine Piece.seq (treeOf_piece hp k' hk' (4 * g) hg
    (fun s₀ m => GOk p s₀ m g ∧ ∀ j < k', LeafReady p s₀ m j (tk p (4 * g) j)) (fun s₀ m _ hm => hm.1.1)) ?_
  refine pieceSse [.ebx, .ecx, .esi, .esp] (fun s₀ s h₀ ⟨hb, ⟨hg', hl⟩, he, hs⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he, hs⟩ ⟨hb', _, he', hs'⟩ r hr => ?_) (leafBody_taint p k')
  · have hn := hp.n32; have hk := hp.k
    have hR := rootsN hp g
    refine (leafBlk_ok hp h₀.base hb hk' (tk_lt hp _ _) he hs hg'.2.1).mono fun s' ⟨hb', hr, ha⟩ =>
      ⟨hb', hg'.agree ha (fun i hi => ?_) (fun t ht i hi => ?_) (fun i hi => ?_), fun j hj => ?_⟩
    · simp only [oVar_eq, laneA_eq]; omega
    · simp only [oVar_eq, laneA_eq, oFidx_eq]; omega
    · simp only [oVar_eq, laneA_eq, laneB_eq]; omega
    · by_cases e : j = k'
      · subst e; exact hr
      · exact (hl j (by omega)).agree ha (fun i hi => by simp only [oVar_eq, laneA_eq]; omega)
          (fun i hi => by simp only [oVar_eq, laneA_eq]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ag_ebx hpb hb hb'
    · rw [he, he']
    · rw [hs, hs', hpb.2.2.1]
    · exact ag_esp hpb hb hb'

theorem fpub_regs {p : Params} {stk4 : Nat} {s₀ s₀' : State} (_ : FPre p stk4 s₀) (_ : FPre p stk4 s₀')
    (hp : FPub p stk4 s₀ s₀') : s₀.gpr .ebx = s₀'.gpr .ebx ∧ s₀.gpr .esp = s₀'.gpr .esp := ⟨hp.1, hp.2.1⟩

/-- The leaves of a group: each lane's tree's leaf node. -/
theorem forsLeaves_piece {p : Params} {stk4 : Nat} (hp : FP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht4 : T4 p stk4 f.t4) (g : Nat) (hg : 4 * g < p.k) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ (GOk p s₀ s.mem g ∧ ∀ j < 0, LeafReady p s₀ s.mem j (tk p (4 * g) j)))
      (fun s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem g ∧ ∀ j < 4, LaneOk p s₀ s.mem j (tk p (4 * g) j) 0)
      (Impl.SlhDsa.X86.Verify.forsLeaves p f) := by
  have hn := hp.n32
  refine Piece.seq (leafLane_piece hp g 0 (by decide) hg) (Piece.seq (leafLane_piece hp g 1 (by decide) hg)
    (Piece.seq (leafLane_piece hp g 2 (by decide) hg) (Piece.seq (leafLane_piece hp g 3 (by decide) hg) ?_)))
  refine (thash_piece ht4.v ht4.sp ht4.su hn (.inl ⟨rfl, rfl⟩) (geoF hp) (fun s₀ h₀ => h₀.base)
    (fun _ _ h₀ h₀' hpb => fpub_regs h₀ h₀' hpb)
    (fun s₀ m => GOk p s₀ m g ∧ ∀ j < 3 + 1, LeafReady p s₀ m j (tk p (4 * g) j))).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ ⟨hb', m, ⟨hg', hl⟩, he, ha, ho⟩ => ⟨hb', hg'.agree ha (fun i hi => keepsA hn (by
      simp only [oVar_eq]; omega)) (fun t ht i hi => keepsA hn (by simp only [oFidx_eq, oKeccak_eq]; have := hp.k; omega))
      (fun i hi => keepsA hn (by have := rootsN hp g; simp only [laneB_eq, oKeccak_eq]; omega)),
      fun j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [Nat.pow_zero, Nat.div_one, V2, ha.word fun i hi => keepsA hn (by simp only [oVar_eq]; omega)]
    exact (hl j hj).1
  · rw [ha.bytes fun i hi => keepsA hn (.inr (.inr ⟨j, hj, by omega, by omega⟩))]
    exact fields8 (hl j hj).2.1
  · have e := ho j hj
    rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega,
      lane_msg he (.inl ⟨rfl, rfl⟩) hj
        (f16 := toByte 3 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte (leafN p s₀ (tk p (4 * g) j)) 4)
        (M := chunk (sigF p s₀) p.n (tk p (4 * g) j * (p.a + 1)))
        (by rw [← laneA_oA]; exact (hl j hj).2.1) (by rw [← laneA_oA]; exact (hl j hj).2.2),
      hp.fam.tw.F _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte])] at e
    rw [laneA_oA, e]
    simp only [nodeF, path, leafF, adrsOf, List.append_assoc]

end VG.Proof.SlhDsa.X86.VerifyPk
