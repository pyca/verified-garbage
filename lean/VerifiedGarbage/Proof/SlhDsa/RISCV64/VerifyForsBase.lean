module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyXmss
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsBase
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V, `forsPk`: what holds throughout, the prologue, a lane's tree

`forsPk(scratch = a0, sig = a1, kp = a2)` (`Impl/SlhDsa/RISCV64/Verify.lean`)
saves `s2`–`s10` and `ra` in frame 2, keeps `scratch`, `kp` and `sig` in
`s2`–`s4` and computes the FORS indices to `oFidx` (`entry_ok`). Throughout
(`FK`), it keeps those, the caller's `s0`, `s1` and `s11`, the stack
pointer, the permissions, `Env`, the saved registers and the indices, and
changes memory only in `changes p S`; its steps write only `Safe` ranges
(`work`, the message at `oMsg`, the tails of the lanes `A` and of lane 0
of `B`) and the stack, which keep all of that (`FK.ofFrame`).

Each lane's tree `min(t₀ + k, k - 1)` (`treeT_ok`) and its signature
(`treeSig_ok`), and a call of `thash` of four lanes on the lanes `A`
(`th4_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)

variable {p : Params}

/-! ## The parameters -/

/-- The sizes of the parameter sets the code is built for: `n`, FORS's `a` and `k`. -/
def FA (p : Params) : Prop :=
  (p.n = 16 ∧ p.a = 12 ∧ p.k = 14) ∨ (p.n = 16 ∧ p.a = 6 ∧ p.k = 33) ∨ (p.n = 24 ∧ p.a = 14 ∧ p.k = 17) ∨
    (p.n = 24 ∧ p.a = 8 ∧ p.k = 33) ∨ (p.n = 32 ∧ p.a = 14 ∧ p.k = 22) ∨ (p.n = 32 ∧ p.a = 9 ∧ p.k = 35)

/-- The parameters `forsPk` is proved for. -/
structure FP (p : Params) : Prop where
  sz : Sz p
  fa : FA p

theorem FA.facts (h : FA p) :
    6 ≤ p.a ∧ p.a ≤ 14 ∧ 14 ≤ p.k ∧ p.k ≤ 35 ∧ p.k * p.a ≤ 315 ∧ p.k * 2 ^ p.a ≤ 2 ^ 19 := by
  rcases h with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;>
    (rw [h₁, h₂]; decide)

theorem FP.n32 (h : FP p) : p.n ≤ 32 := h.sz.n32
theorem FP.n16 (h : FP p) : 16 ≤ p.n := h.sz.n16
theorem FP.n8 (h : FP p) : p.n % 8 = 0 := h.sz.n8
theorem FP.a6 (h : FP p) : 6 ≤ p.a := h.fa.facts.1
theorem FP.a14 (h : FP p) : p.a ≤ 14 := h.fa.facts.2.1
theorem FP.k14 (h : FP p) : 14 ≤ p.k := h.fa.facts.2.2.1
theorem FP.k35 (h : FP p) : p.k ≤ 35 := h.fa.facts.2.2.2.1
theorem FP.ka (h : FP p) : p.k * p.a ≤ 315 := h.fa.facts.2.2.2.2.1
theorem FP.kpow (h : FP p) : p.k * 2 ^ p.a ≤ 2 ^ 19 := h.fa.facts.2.2.2.2.2
theorem FP.kn (h : FP p) : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul h.k35 h.n32
theorem FP.pa (h : FP p) : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h.a14

/-- A tree's leaves, below `2³²`. -/
theorem FP.leaf (h : FP p) {t i : Nat} (ht : t < p.k) (hi : i < 2 ^ p.a) : t * 2 ^ p.a + i < 2 ^ 32 := by
  have : (t + 1) * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by have := h.k35; omega) h.pa
  rw [Nat.succ_mul] at this; omega

theorem forsSigLen_eq (p : Params) : p.forsSigLen = p.n * (p.k * (p.a + 1)) := by
  simp only [Params.forsSigLen, Nat.add_comm 1 p.a, Nat.mul_comm _ p.n]

/-- Tree `t`'s nodes in the signature: node `j ≤ a` (0 its private key value). -/
theorem forsSig_le {t : Nat} (ht : t < p.k) {j : Nat} (hj : j ≤ p.a) :
    p.n * (t * (p.a + 1)) + p.n * j + p.n ≤ p.forsSigLen := by
  rw [forsSigLen_eq, ← Nat.mul_add, ← Nat.mul_succ]
  refine Nat.mul_le_mul_left _ ?_
  have : (t + 1) * (p.a + 1) ≤ p.k * (p.a + 1) := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at this; omega

/-! ## The layout, as numbers -/

theorem oFidx_eq : Layout.oFidx = 1536 := rfl
theorem oDigest_eq : Layout.oDigest = 768 := rfl
theorem oMsg_eq : Layout.oMsg = 960 := rfl
theorem workUsed_eq : workUsed = 1392 := rfl

/-! ## What `forsPk` may write, and what it keeps -/

/-- An offset range of `scratch` the code writes after its entry: `thash`'s
work, the message at `oMsg`, or a lane `A` or lane 0 of `B` past its
`PK.seed` and `a16`. -/
def Safe (p : Params) (o l : Nat) : Prop :=
  (Layout.oW ≤ o ∧ o + l ≤ Layout.oW + workUsed) ∨ (Layout.oMsg ≤ o ∧ o + l ≤ Layout.oMsg + 64) ∨
    (∃ k < 4, Layout.laneA k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA k + Layout.strideA) ∨
    (Layout.laneB 0 + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB 0 + Layout.strideB)

/-- What it keeps: the saved registers and the digest (below `oMsg`), the
indices, the lanes' `PK.seed` and `a16`, and the hash value at `oW + oMid`. -/
def Prot (p : Params) (o l : Nat) : Prop :=
  o + l ≤ Layout.oMsg ∨ (Layout.oFidx ≤ o ∧ o + l ≤ Layout.oW) ∨
    (∃ k < 4, (Layout.laneA k ≤ o ∧ o + l ≤ Layout.laneA k + p.n + 16) ∨
      (Layout.laneB k ≤ o ∧ o + l ≤ Layout.laneB k + p.n + 16)) ∨ (3456 ≤ o ∧ o + l ≤ 3488)

theorem Safe.apart (hz : Sz p) {o l o' l' : Nat} (h : Safe p o l) (h' : Prot p o' l') :
    o + l ≤ o' ∨ o' + l' ≤ o := by
  have hn32 := hz.n32
  simp only [Safe, Prot, workUsed, Layout.oW, Layout.oMsg, Layout.oFidx, laneA_eq, laneB_eq, Layout.strideA,
    Layout.strideB] at h h'
  rcases h with h | h | ⟨j, hj, h⟩ | h <;> rcases h' with h' | h' | ⟨k, hk, h'⟩ | h' <;>
    first
    | omega
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)

theorem Safe.lt (hz : Sz p) {o l : Nat} (h : Safe p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Safe, workUsed, Layout.oW, Layout.oMsg, laneA_eq, laneB_eq, Layout.strideA, Layout.strideB] at h
  omega

theorem Prot.lt (hz : Sz p) {o l : Nat} (h : Prot p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Prot, Layout.oMsg, Layout.oW, laneA_eq, laneB_eq] at h
  omega

theorem Safe.sub (hz : Sz p) {o l : Nat} (h : Safe p o l) (S : Addr) :
    ∃ R ∈ changes p S, Region.Sub ⟨at' S o, l⟩ R := by
  have hn32 := hz.n32
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨k, hk, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨at' S Layout.oW, workUsed⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideA] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩))
  · refine ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideB] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem env_prot {o l : Nat} (h : EnvRange p o l) : Prot p o l := by
  rcases h with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inr (.inl ⟨k, hk, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩))
  · exact .inr (.inr (.inl ⟨k, hk, .inr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩))
  · exact .inr (.inr (.inr ⟨by decide, by decide⟩))

theorem changes_sub (hz : Sz p) (S : Addr) : ∀ r ∈ changes p S, Region.Sub r ⟨S, 65536⟩ :=
  XmssPk.changes_sub hz S

/-! ## What holds throughout -/

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- What holds throughout `forsPk`, from its entry state `σ`, with `scratch`
at `S`, the signature at `sig`, `PK.seed` `pk`, the tree's `a16` `a` and
the indices `I`. -/
structure FK (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t : State) : Prop where
  reg : Regions σ S [⟨sig, p.forsSigLen⟩] ⟨S, 0⟩
  s2 : t.gpr .s2 = S
  s3 : t.gpr .s3 = σ.gpr .a2
  s4 : t.gpr .s4 = sig
  kept : ∀ r ∈ [Reg.s0, .s1, .s11], t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  env : Env p t.mem S pk a
  saved : ∀ i (h : i < Verify.fsaved.length), t.mem.readW (at' S (256 + 8 * i)) 64 = σ.gpr Verify.fsaved[i]
  fidx : ∀ i < p.k, t.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (I i)
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t.mem

/-- The registers `FK` speaks of. -/
abbrev FR : List Reg := [.s0, .s1, .s2, .s3, .s4, .s11]

theorem FK.wS {t : State} (hx : FK p σ S sig pk a I t) : (⟨S, 65536⟩ : Region) ∈ t.wr := by
  rw [hx.wr]; exact regions_scr hx.reg

theorem FK.fit {t : State} (hx : FK p σ S sig pk a I t) : S.toNat + 65536 ≤ 2 ^ 64 := by
  have := hx.reg.scr_fit; simpa [scratchLen] using this

theorem FK.al {t : State} (hx : FK p σ S sig pk a I t) {o : Nat} (ho : o < 65536) (h8 : o % 8 = 0) :
    (at' S o).toNat % 8 = 0 :=
  al_at hx.reg.scr_al (by have := hx.fit; omega) h8

theorem FK.al4 {t : State} (hx : FK p σ S sig pk a I t) {o : Nat} (ho : o < 65536) (h4 : o % 4 = 0) :
    (at' S o).toNat % 4 = 0 :=
  al4_at hx.reg.scr_al (by have := hx.fit; omega) h4

/-- A range apart from every safe one and from the stack. -/
theorem prot_disj (hz : Sz p) (hstk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack)
    {o' l' : Nat} (h' : Prot p o' l') : ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
  · exact Offset.disjoint S (hs.apart hz h').symm (by have := h'.lt hz; omega) (by have := hs.lt hz; omega)
  · exact (hstk.sub_right (sub_scr S (h'.lt hz))).symm

/-- `FK` past code that keeps the registers `FR` and writes safe ranges and the stack only. -/
theorem FK.ofFrame (hF : FP p) {t t' : State} (hx : FK p σ S sig pk a I t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ FR, t'.gpr r = t.gpr r)
    {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack) : FK p σ S sig pk a I t' := by
  have hz := hF.sz
  have hn32 := hz.n32
  have hk := hF.k35
  have hD : ∀ {o' l' : Nat}, Prot p o' l' → ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r :=
    fun h' => prot_disj hz hx.reg.stk_scr hW h'
  refine ⟨hx.reg, by rw [hg _ (by simp), hx.s2], by rw [hg _ (by simp), hx.s3], by rw [hg _ (by simp), hx.s4],
    fun r hr => by rw [hg r ((by decide : ∀ r ∈ [Reg.s0, .s1, .s11], r ∈ FR) r hr), hx.kept r hr],
    by rw [hsp, hx.sp], by rw [hrd, hx.rd], by rw [hwr, hx.wr],
    env_frame hn32 hx.env hf fun he => hD (env_prot he), fun i hi => ?_, fun i hi => ?_,
    hx.frame.trans (hf.sub fun r hr => ?_)⟩
  · have hi' : i < 10 := hi
    rw [readW_frame hf (hD (o' := 256 + 8 * i) (l' := 8) (.inl (by simp only [Layout.oMsg]; omega)))]
    exact hx.saved i hi
  · rw [readW_frame hf (hD (o' := Layout.oFidx + 8 * i) (l' := 8)
      (.inr (.inl ⟨by omega, by simp only [Layout.oFidx, Layout.oW]; omega⟩)))]
    exact hx.fidx i hi
  · rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
    · obtain ⟨R, hR', hs'⟩ := hs.sub hz S
      exact ⟨R, List.mem_append_left _ hR', hs'⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩

/-- `FK` past a block that writes registers outside `FR` and safe ranges only. -/
theorem FK.step (hF : FP p) {t t' : State} (hx : FK p σ S sig pk a I t) {R : List Reg}
    (hR : ∀ r ∈ FR, r ∉ R) (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) : FK p σ S sig pk a I t' :=
  hx.ofFrame hF hk.rd hk.wr hk.sp (fun r hr => hk.get r (hR r hr)) hf fun r hr => .inl (hW r hr)

/-- `FK` past a block that writes registers outside `FR` only. -/
theorem FK.regs (hF : FP p) {t t' : State} (hx : FK p σ S sig pk a I t) {R : List Reg}
    (hR : ∀ r ∈ FR, r ∉ R) (hk : Keep R t t') (hm : t'.mem = t.mem) : FK p σ S sig pk a I t' :=
  hx.step hF hR hk (W := []) (by rw [hm]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil

/-- The signature's bytes are the entry's. -/
theorem FK.sigB (hz : Sz p) {t : State} (hx : FK p σ S sig pk a I t) {o l : Nat} (h : o + l ≤ p.forsSigLen) :
    bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l := by
  have hsig : (⟨sig, p.forsSigLen⟩ : Region) ∈ [(⟨sig, p.forsSigLen⟩ : Region)] := List.mem_singleton_self _
  have hsl : sig.toNat + p.forsSigLen ≤ 2 ^ 64 := hx.reg.rd_fit _ hsig
  refine bytesAt_frame hx.frame (fun r hr => ?_) (by omega)
  rcases List.mem_append.mp hr with hr | hr
  · exact ((hx.reg.rd_scr _ hsig).sub_left (Offset.sub_base sig h)).sub_right (changes_sub hz S r hr)
  · simp only [List.mem_singleton] at hr; subst hr
    exact (hx.reg.stk_rd _ hsig).symm.sub_left (Offset.sub_base sig h)

/-- The signature is readable. -/
theorem FK.inSig {t : State} (hx : FK p σ S sig pk a I t) {o l : Nat} (h : o + l ≤ p.forsSigLen) (hl : 0 < l) :
    InRegions (t.rd ++ t.wr) (sig + BitVec.ofNat 64 o) l := by
  have hsig : (⟨sig, p.forsSigLen⟩ : Region) ∈ [(⟨sig, p.forsSigLen⟩ : Region)] := List.mem_singleton_self _
  have hsl : sig.toNat + p.forsSigLen ≤ 2 ^ 64 := hx.reg.rd_fit _ hsig
  refine ⟨_, List.mem_append_left _ (by rw [hx.rd, hx.reg.rd_eq]; exact hsig),
    Offset.contains_base sig (by omega) (by omega)⟩

/-- The signature is apart from `scratch`. -/
theorem FK.dsig {t : State} (hx : FK p σ S sig pk a I t) {o l o' l' : Nat} (h : o + l ≤ p.forsSigLen)
    (h' : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o', l'⟩ ⟨sig + BitVec.ofNat 64 o, l⟩ :=
  ((hx.reg.rd_scr _ (List.mem_singleton_self _)).sub_left (Offset.sub_base sig h)).symm.sub_left (sub_scr S h')

end

/-! ## Arithmetic -/

theorem lt_bit {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 = BitVec.ofNat 64 (if a < b then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  split
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - (b - a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e]
    show _ = 1
    omega
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
      rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    show _ = 0
    omega

theorem neg_bit (q : Prop) [Decidable q] :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 (if q then 1 else 0)) = if q then BitVec.allOnes 64 else 0 := by
  by_cases h : q <;> simp [h] <;> decide

/-- `c₀ - ((c₀ - L) & mask)`, `mask` all ones iff `c₀ > L`. -/
theorem clamp_eq {c₀ L : Nat} (hc : c₀ < 2 ^ 62) (hL : L < 2 ^ 62) :
    BitVec.ofNat 64 c₀ - ((BitVec.ofNat 64 c₀ - BitVec.ofNat 64 L) &&&
      (BitVec.ofNat 64 0 - (BitVec.ofNat 64 L - BitVec.ofNat 64 c₀) >>> 63)) = BitVec.ofNat 64 (min c₀ L) := by
  rw [lt_bit (by omega) (by omega), neg_bit]
  by_cases h : L < c₀
  · simp only [h, ↓reduceIte, BitVec.and_allOnes]
    rw [Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp [h]
    rw [Nat.min_eq_left (by omega)]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_mul {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n * s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  WP.cons exec_mul (k _ (Upd.write _ _ _))

end

/-! ## A lane's tree and its signature -/

/-- Lane `k`'s tree in the group from `t₀`. -/
abbrev tOf (p : Params) (t₀ k' : Nat) : Nat := min (t₀ + k') (p.k - 1)

/-- Tree `t`'s private key value's offset in the signature. -/
abbrev sigOff (p : Params) (t : Nat) : Nat := p.n * (t * (p.a + 1))

theorem tOf_lt (hF : FP p) (t₀ k' : Nat) : tOf p t₀ k' < p.k := by have := hF.k14; simp only [tOf]; omega

/-- The registers `treeT` writes. -/
abbrev TR : List Reg := [.t2, .t5, .t6, .a4]

theorem treeT_ok (hF : FP p) {k' t₀ : Nat} (hk' : k' < 4) (ht : t₀ < 2 ^ 32) {s : State}
    (h5 : s.gpr .s5 = BitVec.ofNat 64 t₀) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Only TR s s' → s'.gpr .t2 = BitVec.ofNat 64 (tOf p t₀ k') → WP isa (.block is) s' Q) :
    WP isa (.block (Verify.treeT p k' ++ is)) s Q := by
  have hk := hF.k35
  have hk1 := hF.k14
  have e : ((p.k : Int) - 1) = ((p.k - 1 : Nat) : Int) := by omega
  simp only [Verify.treeT, List.cons_append, List.nil_append, e]
  refine wp_addi (by omega) fun s₁ u₁ => wp_li (by omega) fun s₂ u₂ => wp_sub fun s₃ u₃ =>
    wp_srl (by decide) fun s₄ u₄ => wp_subi (by omega) fun s₅ u₅ => wp_li (imm := 0) (by decide) fun s₆ u₆ =>
    wp_sub fun s₇ u₇ => wp_and fun s₈ u₈ => wp_sub fun s₉ u₉ => ?_
  refine K s₉ (((upd_only u₁).trans ((upd_only u₂).trans ((upd_only u₃).trans ((upd_only u₄).trans
    ((upd_only u₅).trans ((upd_only u₆).trans ((upd_only u₇).trans ((upd_only u₈).trans
      (upd_only u₉))))))))).mono (by decide)) ?_
  have v₁ : s₁.gpr .t2 = BitVec.ofNat 64 (t₀ + k') := by rw [u₁.gpr, h5, BitVec.ofNat_add]
  have v₄ : s₄.gpr .t2 = BitVec.ofNat 64 (t₀ + k') := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), v₁]
  have v₅ : s₅.gpr .t5 = (BitVec.ofNat 64 (p.k - 1) - BitVec.ofNat 64 (t₀ + k')) >>> 63 := by
    rw [u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), v₁]
  have g2 : s₈.gpr .t2 = BitVec.ofNat 64 (t₀ + k') := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), v₄]
  have g4 : s₇.gpr .a4 = BitVec.ofNat 64 0 - (BitVec.ofNat 64 (p.k - 1) - BitVec.ofNat 64 (t₀ + k')) >>> 63 := by
    rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), v₅]
  have g6 : s₈.gpr .t6 = (BitVec.ofNat 64 (t₀ + k') - BitVec.ofNat 64 (p.k - 1)) &&&
      (BitVec.ofNat 64 0 - (BitVec.ofNat 64 (p.k - 1) - BitVec.ofNat 64 (t₀ + k')) >>> 63) := by
    rw [u₈.gpr, g4, u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, v₄]
  rw [u₉.gpr, g2, g6]
  exact clamp_eq (c₀ := t₀ + k') (L := p.k - 1) (by omega) (by omega)

theorem treeSig_ok (hF : FP p) {T : Nat} {s : State} {sig : Addr}
    (h2 : s.gpr .t2 = BitVec.ofNat 64 T) (h4 : s.gpr .s4 = sig) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Only [.t5, .t4] s s' → s'.gpr .t4 = sig + BitVec.ofNat 64 (sigOff p T) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Verify.treeSig p ++ is)) s Q := by
  have hn := hF.n32
  have ha := hF.a14
  have han : (p.a + 1) * p.n ≤ 15 * 32 := Nat.mul_le_mul (by omega) hn
  simp only [Verify.treeSig, List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok (by omega) fun s₁ o₁ e₁ => wp_mul fun s₂ u₂ => wp_add fun s₃ u₃ =>
    K s₃ ((o₁.trans ((upd_only u₂).trans (upd_only u₃))).mono (by decide)) ?_
  rw [u₃.gpr, u₂.gpr, u₂.other .s4 (by decide), o₁.get .t2 (by decide), o₁.get .s4 (by decide),
    h2, h4, e₁, BitVec.ofNat_mul_ofNat, BitVec.add_comm, sigOff,
    show p.n * (T * (p.a + 1)) = T * ((p.a + 1) * p.n) by rw [Nat.mul_comm (p.a + 1) p.n, Nat.mul_left_comm]]

/-! ## The prologue and the indices -/

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- The indices, from the digest's bytes at the entry. -/
abbrev Ix (p : Params) (m : Mem) (S : Addr) : Nat → Nat := ixv m S p.a

theorem ix_lt (m : Mem) (S : Addr) (t : Nat) : Ix p m S t < 2 ^ p.a := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a ≤ 14) :
    ((((x₀.setWidth 64 <<< 16) ||| (x₁.setWidth 64 <<< 8)) ||| x₂.setWidth 64) >>> sh) &&&
        BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega_using []
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₀]
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₁]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega_using [h₀]),
    Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega_using [h₁]),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega_using [h₂]), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega_using [hm]), Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      omega_using [this, hm])]

theorem ixa (hF : FP p) {t : Nat} (ht : t < p.k) : t * p.a / 8 + 3 ≤ 64 := by
  have h₁ := Nat.mul_le_mul_right p.a (show t + 1 ≤ p.k by omega_using [ht])
  have h₂ := hF.ka
  have h₃ := hF.a14
  rw [Nat.succ_mul] at h₁
  omega_using [h₁, h₂, h₃]

/-- Index `t`: its value to `oFidx + 8t`; only `t0` and `t2` change. -/
theorem index_ok (hF : FP p) {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0) {t : Nat}
    (ht : t < p.k) {u : State} (h2 : u.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ u', Keep [.t0, .t2] u u' →
      u'.mem = u.mem.writeW (at' S (Layout.oFidx + 8 * t)) (BitVec.ofNat 64 (ixv u.mem S p.a t)) →
      WP isa (.block is) u' Q) :
    WP isa (.block (Fors.index p.a t ++ is)) u Q := by
  have ha14 := hF.a14
  have hk35 := hF.k35
  have hta := ixa hF ht
  have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
  have h2a : 2 ^ p.a - 1 < 2 ^ 31 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha14; omega_using [this]
  have hin : ∀ {v : State}, v.gpr .s2 = S → v.wr = u.wr → ∀ e < 3,
      v.gpr .s2 + BitVec.ofNat 64 (Layout.oDigest + t * p.a / 8 + e) = at' S (Layout.oDigest + t * p.a / 8 + e) ∧
        InRegions (v.rd ++ v.wr) (at' S (Layout.oDigest + t * p.a / 8 + e)) 1 := fun g w e he =>
    ⟨by rw [g], in_scr' (by rw [w]; exact hw) (by rw [oDigest_eq]; omega_using [hta, he])⟩
  simp only [Fors.index, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨a₁, i₁⟩ := hin h2 rfl 0 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₁ i₁ fun u₁ e₁ => wp_sll (by decide) fun u₂ e₂ => ?_
  obtain ⟨a₂, i₂⟩ := hin (v := u₂) (by rw [e₂.other _ (by decide), e₁.other _ (by decide), h2])
    (by rw [e₂.wr, e₁.wr]) 1 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₂ i₂ fun u₃ e₃ => ?_
  refine wp_sll (by decide) fun u₄ e₄ => wp_or fun u₅ e₅ => ?_
  obtain ⟨a₃, i₃⟩ := hin (v := u₅) (by
      rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
        e₁.other _ (by decide), h2])
    (by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr]) 2 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₃ i₃ fun u₆ e₆ => ?_
  refine wp_or fun u₇ e₇ => wp_srl (by omega_using []) fun u₈ e₈ => movV_ok h2a fun u₉ o₉ e₉ => ?_
  refine wp_and fun u₁₀ e₁₀ => ?_
  have O : Only [.t0, .t2] u u₁₀ :=
    ((upd_only e₁).trans ((upd_only e₂).trans ((upd_only e₃).trans ((upd_only e₄).trans ((upd_only e₅).trans
      ((upd_only e₆).trans ((upd_only e₇).trans ((upd_only e₈).trans (o₉.trans (upd_only e₁₀)))))))))).mono
      (by decide)
  have hm : u₁₀.mem = u.mem := O.mem
  have hv : u₁₀.gpr .t0 = BitVec.ofNat 64 (ixv u.mem S p.a t) := by
    have m₅ : u₅.mem = u.mem := by rw [e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
    have m₂ : u₂.mem = u.mem := by rw [e₂.mem, e₁.mem]
    rw [e₁₀.gpr, e₉, o₉.get _ (by decide), e₈.gpr, e₇.gpr, e₆.gpr, e₆.other .t0 (by decide), e₅.gpr, e₄.gpr,
      e₄.other .t0 (by decide), e₃.gpr, e₃.other .t0 (by decide), e₂.gpr, e₁.gpr, m₅, m₂, Nat.add_zero,
      idx_val _ _ _ ha14]
  refine wp_sd (a := at' S (Layout.oFidx + 8 * t)) (by rw [oFidx_eq]; omega_using [ht, hk35])
    (by rw [O.get _ (by decide), h2]) (al_at hS (by rw [oFidx_eq]; omega_using [ht, hk35, hfit])
      (by rw [oFidx_eq]; omega_using []))
    (in_scr (by rw [O.wr]; exact hw) (by rw [oFidx_eq]; omega_using [ht, hk35])) fun u' m' => ?_
  exact k u' ((O.keep.trans (mupd_keep m')).mono (by simp)) (by rw [m'.mem, hv, hm])

/-- `ixv` reads only the digest. -/
theorem ixv_frame {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m') (a t : Nat)
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S Layout.oDigest, 64⟩ r) (ht : t * a / 8 + 3 ≤ 64) :
    ixv m' S a t = ixv m S a t := by
  have e : ∀ e < 3, m' (at' S (Layout.oDigest + t * a / 8 + e)) = m (at' S (Layout.oDigest + t * a / 8 + e)) :=
    fun e he => by
      have := hf.bytes (R := ⟨at' S Layout.oDigest, 64⟩) hd (by show 64 ≤ 2 ^ 64; decide) (i := t * a / 8 + e)
        (by show _ < 64; omega_using [ht, he])
      rwa [at_add, ← Nat.add_assoc] at this
  simp only [ixv]
  have e₀ := e 0 (by decide)
  rw [Nat.add_zero] at e₀
  rw [e₀, e 1 (by decide), e 2 (by decide)]

/-- The block of the indices: all `k`. -/
theorem indices_ok (hF : FP p) {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0) {u : State}
    (h2 : u.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) {is : List Instr} {Q : State → Prop}
    (K : ∀ v, Keep [.t0, .t2] u v →
      (∀ i < p.k, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S p.a i)) →
      Frame [⟨at' S Layout.oFidx, 8 * p.k⟩] u.mem v.mem → WP isa (.block is) v Q) :
    WP isa (.block (Fors.indices p.a p.k ++ is)) u Q := by
  have hk35 := hF.k35
  refine WP.block_append (WP.mono (wp_range_flatMap p.k (P := fun c v => Keep [.t0, .t2] u v ∧
      (∀ i < c, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S p.a i)) ∧
      Frame [⟨at' S Layout.oFidx, 8 * c⟩] u.mem v.mem)
    ⟨Keep.refl _ _, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩ fun c hc v ⟨kv, iv, fv⟩ => ?_)
    fun v ⟨kv, iv, fv⟩ => K v kv iv fv)
  rw [← List.append_nil (Fors.index p.a c)]
  refine index_ok hF hfit hS hc (by rw [kv.get _ (by decide), h2]) (by rw [kv.wr]; exact hw)
    fun v' kv' mv' => WP.block_nil ?_
  have hfv' : Frame [⟨at' S (Layout.oFidx + 8 * c), 8⟩] v.mem v'.mem := by
    rw [mv']; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hix : ixv v.mem S p.a c = ixv u.mem S p.a c :=
    ixv_frame fv p.a c (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inl (by rw [oDigest_eq, oFidx_eq]; decide)) (by rw [oDigest_eq]; decide)
        (by rw [oFidx_eq]; omega_using [hc, hk35])) (ixa hF hc)
  refine ⟨(kv.trans kv').mono (by simp), fun i hi => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [← iv i hi']
      exact readW_frame hfv' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (.inl (by omega_using [hi'])) (by rw [oFidx_eq]; omega_using [hi', hc, hk35])
          (by rw [oFidx_eq]; omega_using [hc, hk35])
    · rw [mv', Mem.readW_writeW_self64, hix]
  · refine (fv.sub fun r hr => ?_).trans (hfv'.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega_using []) (by omega_using [])⟩

/-- The entry state `σ`, with `scratch` at `S` and the signature at `sig`. -/
structure Ctx (p : Params) (σ : State) (S sig : Addr) : Prop where
  a0 : σ.gpr .a0 = S
  a1 : σ.gpr .a1 = sig
  R : Regions σ S [⟨sig, p.forsSigLen⟩] ⟨S, 0⟩
  kp : (σ.gpr .a2).toNat < 2 ^ 32

theorem fpro_eq : Verify.fpro = saveRegsAt 256 .a0 Verify.fsaved ++
    [Thash4.mov .s2 .a0, Thash4.mov .s4 .a1, Thash4.mov .s3 .a2] := rfl

/-- The prologue, the indices and the first group's first tree. -/
theorem entry_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    (hE : Env p σ.mem S pk a) :
    WP isa (.block (Verify.fpro ++ Fors.indices p.a p.k ++ ([.li .s5 0] : List Instr))) σ fun t =>
      FK p σ S sig pk a (Ix p σ.mem S) t ∧ t.gpr .s5 = BitVec.ofNat 64 0 := by
  have hn32 := hF.n32
  have hk35 := hF.k35
  have hR := c.R
  have hS := c.a0
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS := regions_scr hR
  rw [fpro_eq, List.append_assoc, List.append_assoc]
  refine saveRegsAt_ok (by decide) (by rw [hS]; exact al_at hR.scr_al (by omega) (by decide))
    (by rw [hS]; exact in_scr hwS (by decide)) fun s₁ k₁ sv₁ f₁ => ?_
  rw [hS] at sv₁ f₁
  have f₁' : Frame [⟨at' S 256, 80⟩] σ.mem s₁.mem := f₁
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => ?_
  have O₄ : Only [.s2, .s4, .s3] s₁ s₄ := ((upd_only u₂).trans ((upd_only u₃).trans (upd_only u₄))).mono (by decide)
  have g₁ : ∀ r, s₁.gpr r = σ.gpr r := fun r => k₁.get r (by simp)
  have h2 : s₄.gpr .s2 = S := by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁, hS]
  refine indices_ok hF hfit hR.scr_al h2 (by rw [O₄.wr, k₁.wr]; exact hwS) fun v kv iv fv => ?_
  refine wp_li (imm := 0) (by decide) fun v₁ w₁ => WP.block_nil ?_
  have K : Keep [.s2, .s4, .s3, .t0, .t2, .s5] s₁ v₁ := ((O₄.keep.trans kv).trans (upd_only w₁).keep).mono (by decide)
  have hm₄ : s₄.mem = s₁.mem := O₄.mem
  have hix : ∀ i < p.k, ixv s₄.mem S p.a i = ixv σ.mem S p.a i := fun i hi => by
    rw [hm₄]
    exact ixv_frame f₁' p.a i (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inr (by rw [oDigest_eq]; decide)) (by rw [oDigest_eq]; decide) (by decide)) (ixa hF hi)
  have gv : ∀ r, r ≠ .t0 → r ≠ .t2 → r ≠ .s5 → v₁.gpr r = s₄.gpr r := fun r a b c' => by
    rw [w₁.other r c', kv.get r (by simp [a, b])]
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 256 ∨ 336 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 256, 80⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by decide)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oFidx ∨ Layout.oFidx + 8 * p.k ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oFidx, 8 * p.k⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [oFidx_eq]; omega)
  have hFr : Frame ([(⟨at' S 256, 80⟩ : Region)] ++ [⟨at' S Layout.oFidx, 8 * p.k⟩]) σ.mem v₁.mem := by
    rw [w₁.mem]
    exact (f₁'.mono fun r hr => List.mem_append_left _ hr).trans (by
      rw [← hm₄]; exact fv.mono fun r hr => List.mem_append_right _ hr)
  refine ⟨⟨hR, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [gv _ (by decide) (by decide) (by decide), h2]
  · rw [gv _ (by decide) (by decide) (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁]
  · rw [gv _ (by decide) (by decide) (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁, c.a1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact (K.get _ (by decide)).trans (g₁ _)
  · rw [w₁.sp, kv.sp, O₄.sp, k₁.sp]
  · rw [w₁.rd, kv.rd, O₄.rd, k₁.rd]
  · rw [w₁.wr, kv.wr, O₄.wr, k₁.wr]
  · refine env_frame hn32 hE hFr fun he r hr => ?_
    have hp := env_prot (p := p) he
    rcases List.mem_append.mp hr with hr | hr
    · refine hd₁ ?_ (hp.lt hF.sz) r hr
      rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [laneA_eq, laneB_eq, oW_eq, oMid_eq] <;> omega
    · refine hd₂ ?_ (hp.lt hF.sz) r hr
      rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [laneA_eq, laneB_eq, oW_eq, oMid_eq, oFidx_eq]
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
      · omega
      · omega
  · have hi' : i < 10 := hi
    rw [w₁.mem, readW_frame fv (hd₂ (o := 256 + 8 * i) (l := 8) (by rw [oFidx_eq]; omega) (by omega)), hm₄]
    exact sv₁ i hi
  · rw [w₁.mem, iv i hi, hix i hi]
  · refine hFr.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp [Layout.oVars]) (by simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oFidx, 280⟩, List.mem_append_left _ (by simp [changes]),
        Region.sub_prefix (by omega)⟩
  · rw [w₁.gpr]

end VG.Proof.SlhDsa.RISCV64.ForsPk
