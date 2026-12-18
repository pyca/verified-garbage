module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopBase
public import VerifiedGarbage.Impl.SlhDsa.X86.Verify
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopBase
meta import VerifiedGarbage.Impl.SlhDsa.X86.Verify

-- separate module: the prologue's pieces, whose taint checks the kernel evaluates for each parameter set; apart so that editing a later piece does not re-check them

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `verify`: the keys, the lanes and `0 ‖ ctx_len`

The parts of `scratch` the body sets up first and keeps (`Prot`): the public
key's `PK.seed` and `PK.root`, `PK.seed` in every lane, and the two bytes
`0 ‖ ctx_len` of the formatted message (`KCP`), then also the table `thash4`
reads (`KC`: nothing for SHAKE, the hash value after `PK.seed`'s block,
which SHA2's `midState` computes, for SHA2). No call changes them
(`changes_apart`). `verifyPro` sets them up (`proP_piece`, `pro_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 frameR retR)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa.X86.XmssT (eLA eLB eN eRoots eDig eMsg eFidx eK eT eSk eVar eSlots Free)

/-! ## The parameter sets -/

section
variable {p : Params} (hP : PS3 p)
include hP

theorem PS3.n : p.n = 16 ∨ p.n = 32 := by rcases hP with rfl | rfl | rfl <;> decide
theorem PS3.n32 : p.n ≤ 32 := by rcases hP with rfl | rfl | rfl <;> decide
theorem PS3.n4 : p.n % 4 = 0 := by rcases hP with rfl | rfl | rfl <;> decide
theorem PS3.fam : p.family = .shake := by rcases hP with rfl | rfl | rfl <;> rfl
theorem PS3.psv : PSV p := .inl hP

end

section
variable {p : Params} (hP : PSV p)
include hP

theorem PSV.n : p.n = 16 ∨ p.n = 32 := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide
theorem PSV.n32 : p.n ≤ 32 := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide
theorem PSV.n4 : p.n % 4 = 0 := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide

end

/-! ## The inputs -/

section
variable (p : Params) (s₀ : State)

/-- `PK.seed` and `PK.root`, as the entry state holds them. -/
def seedB : List Byte := bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.n
def rootB : List Byte := bytesAt s₀.mem ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 p.n) p.n
/-- `0 ‖ ctx_len`. -/
abbrev hdrB : List Byte := [0, BitVec.ofNat 8 (arg s₀ 4).toNat]

end

theorem pkB_eq (p : Params) (s₀ : State) : pkB p s₀ = seedB p s₀ ++ rootB p s₀ := by
  simp only [pkB, seedB, rootB, Params.pkLen, Nat.two_mul, Proof.MlKem.bytesAt_add]

theorem seedB_length (p : Params) (s₀ : State) : (seedB p s₀).length = p.n := Proof.MlKem.bytesAt_length _ _ _
theorem rootB_length (p : Params) (s₀ : State) : (rootB p s₀).length = p.n := Proof.MlKem.bytesAt_length _ _ _

theorem chunk0 (p : Params) (s₀ : State) : chunk (pkB p s₀) p.n 0 = seedB p s₀ := by
  rw [pkB_eq, chunk, Nat.mul_zero, List.drop_zero, List.take_left' (seedB_length _ _)]

theorem chunk1 (p : Params) (s₀ : State) : chunk (pkB p s₀) p.n 1 = rootB p s₀ := by
  rw [pkB_eq, chunk, Nat.mul_one, List.drop_left' (seedB_length _ _),
    List.take_of_length_le (Nat.le_of_eq (rootB_length _ _))]

/-! ## The protected parts of `scratch` -/

/-- The bytes of `scratch` at `o` that no call changes: those `XmssT.Free`
names (the table, the keys, each lane's `PK.seed` and address), frame 3 and
the digest. -/
def Prot (n o l : Nat) : Prop :=
  Free n o l ∨ (2784 ≤ o ∧ o + l ≤ 2912) ∨ (30304 ≤ o ∧ o + l ≤ 30368)

theorem Prot.le {n o l : Nat} (hn : n ≤ 32) (h : Prot n o l) : o + l ≤ Layout.oSigTmp := by
  rw [eT]
  rcases h with h | h | h
  · have := h.le hn; omega
  · omega
  · omega

/-- No call changes the protected bytes. -/
theorem changes_apart {p : Params} (hn : p.n ≤ 32) (S : Addr) {o l : Nat} (hf : Prot p.n o l) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  rcases hf with hf | hf | hf
  · exact Proof.SlhDsa.X86.XmssT.changes_disj hn S hf
  all_goals
    intro r hr
    simp only [changes, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
      or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := Offset.disjoint S (d := o) (n := l) (e := 0) (k := 1600) (by omega) (by omega) (by omega)
      rwa [show S + BitVec.ofNat 64 0 = S from BitVec.add_zero S] at h
    · exact Offset.disjoint S (by omega) (by omega) (by omega)
    · exact Offset.disjoint S (by simp only [Layout.oVars]; omega) (by omega) (by simp only [Layout.oVars]; omega)
    · exact Offset.disjoint S (by simp only [Layout.oFrame, Layout.oVars]; omega) (by omega)
        (by simp only [Layout.oFrame, Layout.oVars]; omega)
    · rw [eLA]
      exact Offset.disjoint S (by simp only [Layout.strideA]; omega) (by omega) (by simp only [Layout.strideA]; omega)
    · rw [eLB]
      exact Offset.disjoint S (by simp only [Layout.strideB]; omega) (by omega) (by simp only [Layout.strideB]; omega)
    all_goals
      refine Offset.disjoint S ?_ (by omega) ?_
      all_goals simp only [eDig, eN, eRoots, eMsg, eFidx, eK, eSlots]; omega

theorem prot_keys {n c : Nat} (hn : n ≤ 32) (hc : c < 2) : Prot n (Layout.oPkSeed + 32 * c) n :=
  .inl (.inr (.inl ⟨by simp only [Layout.oPkSeed, Layout.oKeys]; omega, by simp only [Layout.oPkSeed, Layout.oKeys]; omega⟩))

/-- The protected bytes `KC` names: those `XmssT.Free` names and `0 ‖ ctx_len`. -/
def KP (n o l : Nat) : Prop := Free n o l ∨ (2808 ≤ o ∧ o + l ≤ 2810)

theorem KP.prot {n o l : Nat} (h : KP n o l) : Prot n o l := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl ⟨by omega, by omega⟩)

theorem KP.le {n o l : Nat} (hn : n ≤ 32) (h : KP n o l) : o + l ≤ 12640 := by
  rcases h with h | h
  · have := h.le hn; omega
  · omega

theorem prot_seed {n : Nat} (hn : n ≤ 32) : KP n Layout.oPkSeed n :=
  .inl (.inr (.inl ⟨by simp only [Layout.oPkSeed, Layout.oKeys]; omega, by simp only [Layout.oPkSeed, Layout.oKeys]; omega⟩))

theorem prot_root {n : Nat} (hn : n ≤ 32) : KP n Layout.oPkRoot n :=
  .inl (.inr (.inl ⟨by simp only [Layout.oPkRoot, Layout.oKeys]; omega, by simp only [Layout.oPkRoot, Layout.oKeys]; omega⟩))

theorem prot_laneA {n k : Nat} (hk : k < 4) : KP n (Layout.laneA k) n :=
  .inl (.inr (.inr (.inl ⟨k, hk, by rw [eLA], by rw [eLA]; omega⟩)))

theorem prot_laneB {n k : Nat} (hk : k < 4) : KP n (Layout.laneB k) n :=
  .inl (.inr (.inr (.inr ⟨k, hk, by rw [eLB], by rw [eLB]; omega⟩)))

theorem prot_hdr {n : Nat} : KP n Impl.SlhDsa.X86.Shake.oHdr 2 := .inr ⟨by decide, by decide⟩


/-! ## What the body keeps -/

section
variable (p : Params) (s₀ : State)

/-- After `verifyPro`: `ebx` is `scratch`, which holds the keys, every
lane's `PK.seed` and `0 ‖ ctx_len`. -/
structure KCP (s : State) : Prop where
  ctx : Ctx p s₀ s
  bx : s.gpr .ebx = arg s₀ 7
  seed : bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n = seedB p s₀
  root : bytesAt s.mem (at' (SA s₀) Layout.oPkRoot) p.n = rootB p s₀
  lA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k)) p.n = seedB p s₀
  lB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k)) p.n = seedB p s₀
  hdr : bytesAt s.mem (at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr) 2 = hdrB s₀

/-- From then on (for SHA2, from `midState` on): `KCP`, and the table
`thash4` of `p`'s family needs for `PK.seed`. -/
structure KC (s : State) : Prop where
  ctx : Ctx p s₀ s
  bx : s.gpr .ebx = arg s₀ 7
  seed : bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n = seedB p s₀
  root : bytesAt s.mem (at' (SA s₀) Layout.oPkRoot) p.n = rootB p s₀
  lA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k)) p.n = seedB p s₀
  lB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k)) p.n = seedB p s₀
  hdr : bytesAt s.mem (at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr) 2 = hdrB s₀
  tab : (famOf p).Tab (seedB p s₀) s.mem (SA s₀)

end

/-- `KC`, from `KCP` and the table. -/
theorem KCP.kc {p : Params} {s₀ s : State} (h : KCP p s₀ s) (ht : (famOf p).Tab (seedB p s₀) s.mem (SA s₀)) :
    KC p s₀ s :=
  ⟨h.ctx, h.bx, h.seed, h.root, h.lA, h.lB, h.hdr, ht⟩

/-- A memory that agrees with `m` on the bytes `KP` names agrees on the table. -/
theorem tab_keep {p : Params} {s₀ : State} {m m' : Mem} (h : (famOf p).Tab (seedB p s₀) m (SA s₀))
    {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, ∀ o l, KP p.n o l → Region.Disjoint ⟨at' (SA s₀) o, l⟩ r) :
    (famOf p).Tab (seedB p s₀) m' (SA s₀) :=
  (famOf p).tab_frame h hf fun q h₁ h₂ r hr => hd r hr q 1 (.inl (.inl ⟨h₁, by omega⟩))

/-- Code that changes memory only in parts of `W` apart from the protected
bytes keeps `KC`. -/
theorem KC.step {p : Params} {s₀ s s' : State} (hk : KC p s₀ s) (hn : p.n ≤ 32)
    (hb : s'.gpr .ebx = s.gpr .ebx) (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    {rs : List Region} (hf : Frame rs s.mem s'.mem) (hsub : ∀ r ∈ rs, ∃ R ∈ W p s₀, Region.Sub r R)
    (hd : ∀ r ∈ rs, ∀ o l, KP p.n o l → Region.Disjoint ⟨at' (SA s₀) o, l⟩ r) : KC p s₀ s' := by
  have keep : ∀ {o l : Nat}, KP p.n o l → bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l :=
    fun {o l} h => Proof.MlKem.bytesAt_frame hf (fun r hr => hd r hr o l h) (by have := h.le hn; omega)
  refine ⟨hk.ctx.step hs hrd hwr hf hsub, by rw [hb, hk.bx], ?_, ?_, fun k hk' => ?_, fun k hk' => ?_, ?_,
    tab_keep hk.tab hf hd⟩
  · rw [keep (prot_seed hn)]; exact hk.seed
  · rw [keep (prot_root hn)]; exact hk.root
  · rw [keep (prot_laneA hk')]; exact hk.lA k hk'
  · rw [keep (prot_laneB hk')]; exact hk.lB k hk'
  · rw [keep prot_hdr]; exact hk.hdr

/-- `KC` for code that writes only registers but `ebx` and `esp`. -/
theorem KC.regs {p : Params} {s₀ s s' : State} (hk : KC p s₀ s) (hb : s'.gpr .ebx = s.gpr .ebx)
    (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem) :
    KC p s₀ s' :=
  ⟨hk.ctx.regs hs hrd hwr hm, by rw [hb, hk.bx], by rw [hm]; exact hk.seed, by rw [hm]; exact hk.root,
    by rw [hm]; exact hk.lA, by rw [hm]; exact hk.lB, by rw [hm]; exact hk.hdr, by rw [hm]; exact hk.tab⟩

/-! ## Copies within `scratch` -/

theorem scr_off {p : Params} {s₀ : State} (he : Ent p s₀) {o j : Nat} (h : o + 4 * j < 65536) :
    addr (arg s₀ 7) (o + 4 * j) = at' (SA s₀) o + BitVec.ofNat 64 (4 * j) := by
  rw [addr_scr he h]
  show SA s₀ + BitVec.ofNat 64 (o + 4 * j) = SA s₀ + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * j)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- `copyWords` within `scratch`, with `ebx` its base. -/
theorem copy_scr {p : Params} {s₀ s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) (hb : s.gpr .ebx = arg s₀ 7)
    {o₁ o₂ w : Nat} (h₁ : o₁ + 4 * w ≤ 65536) (h₂ : o₂ + 4 * w ≤ 65536) (hd : o₂ + 4 * w ≤ o₁ ∨ o₁ + 4 * w ≤ o₂) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords .ebx o₂ .ebx o₁ w)) s
      fun s' => CopyPost s s' (at' (SA s₀) o₂) (at' (SA s₀) o₁) (4 * w) :=
  copyWords_ok (by decide) (by decide) (fun j hj => by rw [hb]; exact scr_off he (by omega))
    (fun j hj => by rw [hb]; exact scr_off he (by omega))
    (fun j hj => by rw [← scr_off he (by omega), addr_scr he (by omega)]; exact in_scr he hc (by omega))
    (fun j hj => by rw [← scr_off he (by omega), addr_scr he (by omega)]; exact in_scr' he hc (by omega))
    (Offset.disjoint _ hd (by omega) (by omega)) (by omega)


/-! ## Loading an argument -/

theorem wp_ldarg {p : Params} {s₀ s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) {d : Reg} {i : Nat} (hi : i < 8)
    {is : List Instr} {Q : State → Prop} (k : ∀ s', Upd s s' d (arg s₀ i) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.mem (Impl.SlhDsa.X86.argAt i)) :: is)) s Q :=
  wp_ldm (B := s.gpr .esp) rfl (by rw [addr_arg hc]; exact hc.argIn he hi)
    fun s' u => k s' (by rw [addr_arg hc, hc.arg he hi] at u; exact u)

/-! ## `verifyPro` -/

section Pro
variable {p : Params} {s₀ : State} (he : Ent p s₀)

/-- After the first two loads: `ebx` is `scratch`, `esi` the public key. -/
structure P1 (p : Params) (s₀ s : State) : Prop where
  ctx : Ctx p s₀ s
  bx : s.gpr .ebx = arg s₀ 7
  si : s.gpr .esi = arg s₀ 0

include he in
theorem pro1_wp {s : State} (hc : Ctx p s₀ s) :
    WP isa (.block [.mov .ebx (.mem Impl.SlhDsa.X86.Verify.vScr), .mov .esi (.mem Impl.SlhDsa.X86.Verify.vPk)]) s
      (P1 p s₀) := by
  refine wp_ldarg he hc (by decide) fun s₁ u₁ => ?_
  have hc₁ := hc.regs (by rw [u₁.other _ (by decide)]) u₁.rd u₁.wr u₁.mem
  refine wp_ldarg he hc₁ (by decide) fun s₂ u₂ => WP.block_nil ?_
  exact ⟨hc₁.regs (by rw [u₂.other _ (by decide)]) u₂.rd u₂.wr u₂.mem, by rw [u₂.other _ (by decide), u₁.gpr],
    u₂.gpr⟩

/-- The parts of the public key, apart from what the body changes. -/
theorem pk_part {c : Nat} (hc2 : c < 2) :
    Region.Sub ⟨(arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c), p.n⟩ (aR s₀ 0 p.pkLen) :=
  Offset.sub_base _ (by simp only [Params.pkLen]; have : p.n * c ≤ p.n * 1 := Nat.mul_le_mul_left _ (by omega); omega)

include he in
theorem pk_bytes {s : State} (hc : Ctx p s₀ s) {c : Nat} (hc2 : c < 2) :
    bytesAt s.mem ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c)) p.n =
      bytesAt s₀.mem ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c)) p.n :=
  hc.bytes he (he.pre.pkScr.symm.sub_right (pk_part hc2)) (he.pre.kPk.sub_right (pk_part hc2))
    (by have := he.pre.nPk; simp only [Params.pkLen] at this; omega)

include he in
/-- One half of the public key to `scratch`. -/
theorem pkCopy_wp {s : State} (h : P1 p s₀ s) {c : Nat} (hc2 : c < 2) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * c) .esi (p.n * c) (p.n / 4))) s
      fun s' => CopyPost s s' (at' (SA s₀) (Layout.oPkSeed + 32 * c))
        ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c)) (4 * (p.n / 4)) := by
  have hn := he.ps.n32
  have hn4 := he.ps.n4
  have hfit := he.pre.nPk
  simp only [Params.pkLen] at hfit
  have hnc : p.n * c ≤ p.n := by have : p.n * c ≤ p.n * 1 := Nat.mul_le_mul_left _ (by omega); omega
  have eP : Layout.oPkSeed = 3232 := rfl
  refine copyWords_ok (by decide) (by decide) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    ?_ (by omega)
  · rw [h.bx]; exact scr_off he (by rw [eP]; omega)
  · rw [h.si]
    have e := Proof.MlKem.X86.ea_off (x := arg s₀ 0) (d := p.n * c + 4 * j) (by omega)
    rw [addr, e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [← scr_off he (by rw [eP]; omega), addr_scr he (by rw [eP]; omega)]
    exact in_scr he h.ctx (by rw [eP]; omega)
  · refine ⟨aR s₀ 0 p.pkLen, List.mem_append_left _ (by rw [h.ctx.rd, he.pre.rd]; simp), ?_⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Offset.contains_base _ (by simp only [Params.pkLen]; omega) (by omega)
  · obtain h1 : Region.Sub ⟨(arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c), 4 * (p.n / 4)⟩ (aR s₀ 0 p.pkLen) :=
      Offset.sub_base _ (by simp only [Params.pkLen]; omega)
    obtain h2 : Region.Sub ⟨at' (SA s₀) (Layout.oPkSeed + 32 * c), 4 * (p.n / 4)⟩ (scR s₀) :=
      Offset.sub_base _ (by rw [eP]; simp only [scrLen, scratchWords]; omega)
    exact ((he.pre.pkScr.sub_left h1).sub_right h2).symm


end Pro

/-- The lanes' regions of `PK.seed`, for the first `K` lanes of `A` and `B`. -/
def lanesR (n : Nat) (S : Addr) (K : Nat) : List Region :=
  (List.range K).flatMap fun k => [⟨at' S (Layout.laneA k), n⟩, ⟨at' S (Layout.laneB k), n⟩]

/-- What copying `PK.seed` to the first `K` lanes does. -/
structure LanesPost (p : Params) (s₀ s : State) (K : Nat) (s' : State) : Prop where
  ctx : Ctx p s₀ s'
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  frame : Frame (lanesR p.n (SA s₀) K) s.mem s'.mem
  lA : ∀ k < K, bytesAt s'.mem (at' (SA s₀) (Layout.laneA k)) p.n = bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n
  lB : ∀ k < K, bytesAt s'.mem (at' (SA s₀) (Layout.laneB k)) p.n = bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n

theorem lanesR_seed {n : Nat} (hn : n ≤ 32) (S : Addr) {K : Nat} (hK : K ≤ 4) :
    ∀ r ∈ lanesR n S K, Region.Disjoint ⟨at' S Layout.oPkSeed, n⟩ r := by
  intro r hr
  have eP : Layout.oPkSeed = 3232 := rfl
  simp only [lanesR, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · rw [eLA, eP]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  · rw [eLB, eP]; exact Offset.disjoint S (by omega) (by omega) (by omega)

theorem lanesR_scr {n : Nat} (hn : n ≤ 32) (S : Addr) {K : Nat} (hK : K ≤ 4) :
    ∀ r ∈ lanesR n S K, Region.Sub r ⟨S, scrLen⟩ := by
  intro r hr
  simp only [lanesR, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · rw [eLA]; exact Offset.sub_base S (by simp only [scrLen, scratchWords]; omega)
  · rw [eLB]; exact Offset.sub_base S (by simp only [scrLen, scratchWords]; omega)

section Lanes
variable {p : Params} {s₀ : State} (he : Ent p s₀)
include he

theorem lanes_wp : ∀ K ≤ 4, ∀ {s : State}, Ctx p s₀ s → s.gpr .ebx = arg s₀ 7 →
    WP isa (.block ((List.range K).flatMap fun k =>
      Impl.SlhDsa.X86.copyWords .ebx (Layout.laneA k) .ebx Layout.oPkSeed (p.n / 4) ++
        Impl.SlhDsa.X86.copyWords .ebx (Layout.laneB k) .ebx Layout.oPkSeed (p.n / 4))) s (LanesPost p s₀ s K)
  | 0, _, s, hc, _ => WP.block_nil ⟨hc, fun _ _ => rfl, by simpa [lanesR] using Frame.refl ([] : List Region) s.mem,
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | K + 1, hK, s, hc, hb => by
    have hn := he.ps.n32
    have hn4 := he.ps.n4
    have e4 : 4 * (p.n / 4) = p.n := by omega
    have eP : Layout.oPkSeed = 3232 := rfl
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (lanes_wp K (by omega) hc hb) fun s₁ h₁ => ?_)
    have hb₁ : s₁.gpr .ebx = arg s₀ 7 := by rw [h₁.gpr _ (by decide), hb]
    refine WP.block_append (WP.mono (copy_scr he h₁.ctx hb₁ (o₁ := Layout.oPkSeed) (o₂ := Layout.laneA K)
      (w := p.n / 4) (by rw [eP]; omega) (by rw [eLA]; omega) (by rw [eLA, eP]; omega)) fun s₂ h₂ => ?_)
    have hc₂ : Ctx p s₀ s₂ := h₁.ctx.step (by rw [h₂.gpr _ (by decide)]) h₂.rd h₂.wr h₂.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨scR s₀, by simp [W], by rw [eLA]; exact Offset.sub_base _ (by simp only [scrLen, scratchWords]; omega)⟩
    have hb₂ : s₂.gpr .ebx = arg s₀ 7 := by rw [h₂.gpr _ (by decide), hb₁]
    refine WP.mono (copy_scr he hc₂ hb₂ (o₁ := Layout.oPkSeed) (o₂ := Layout.laneB K)
      (w := p.n / 4) (by rw [eP]; omega) (by rw [eLB]; omega) (by rw [eLB, eP]; omega)) fun s₃ h₃ => ?_
    have hdA : Region.Disjoint ⟨at' (SA s₀) Layout.oPkSeed, p.n⟩ ⟨at' (SA s₀) (Layout.laneA K), 4 * (p.n / 4)⟩ := by
      rw [eLA, e4]; exact Offset.disjoint _ (by rw [eP]; omega) (by omega) (by omega)
    have hdB : Region.Disjoint ⟨at' (SA s₀) Layout.oPkSeed, p.n⟩ ⟨at' (SA s₀) (Layout.laneB K), 4 * (p.n / 4)⟩ := by
      rw [eLB, e4]; exact Offset.disjoint _ (by rw [eP]; omega) (by omega) (by omega)
    have sd₁ : bytesAt s₁.mem (at' (SA s₀) Layout.oPkSeed) p.n = bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n :=
      Proof.MlKem.bytesAt_frame h₁.frame (lanesR_seed hn _ (by omega)) (by omega)
    have sd₂ : bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n = bytesAt s₁.mem (at' (SA s₀) Layout.oPkSeed) p.n :=
      Proof.MlKem.bytesAt_frame h₂.frame (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hdA)
        (by omega)
    have hAB : Region.Disjoint ⟨at' (SA s₀) (Layout.laneA K), p.n⟩ ⟨at' (SA s₀) (Layout.laneB K), 4 * (p.n / 4)⟩ := by
      rw [eLA, eLB, e4]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    have hlB : ∀ k < K, Region.Disjoint ⟨at' (SA s₀) (Layout.laneB k), p.n⟩ ⟨at' (SA s₀) (Layout.laneA K), 4 * (p.n / 4)⟩ ∧
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneB k), p.n⟩ ⟨at' (SA s₀) (Layout.laneB K), 4 * (p.n / 4)⟩ ∧
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k), p.n⟩ ⟨at' (SA s₀) (Layout.laneA K), 4 * (p.n / 4)⟩ ∧
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k), p.n⟩ ⟨at' (SA s₀) (Layout.laneB K), 4 * (p.n / 4)⟩ :=
      fun k hk => by
        rw [eLA, eLA, eLB, eLB, e4]
        exact ⟨Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega),
          Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega)⟩
    have b₂ := h₂.bytes
    have b₃ := h₃.bytes
    rw [e4] at b₂ b₃
    have fr₂ : Frame [⟨at' (SA s₀) (Layout.laneA K), p.n⟩] s₁.mem s₂.mem := by rw [← e4]; exact h₂.frame
    have fr₃ : Frame [⟨at' (SA s₀) (Layout.laneB K), p.n⟩] s₂.mem s₃.mem := by rw [← e4]; exact h₃.frame
    have dA : ∀ {r : Region}, r.Disjoint ⟨at' (SA s₀) (Layout.laneA K), 4 * (p.n / 4)⟩ →
        ∀ q ∈ [(⟨at' (SA s₀) (Layout.laneA K), p.n⟩ : Region)], r.Disjoint q := fun h q hq => by
      simp only [List.mem_singleton] at hq; subst hq; rw [← e4]; exact h
    have dB : ∀ {r : Region}, r.Disjoint ⟨at' (SA s₀) (Layout.laneB K), 4 * (p.n / 4)⟩ →
        ∀ q ∈ [(⟨at' (SA s₀) (Layout.laneB K), p.n⟩ : Region)], r.Disjoint q := fun h q hq => by
      simp only [List.mem_singleton] at hq; subst hq; rw [← e4]; exact h
    have eR : lanesR p.n (SA s₀) (K + 1) = lanesR p.n (SA s₀) K ++
        [⟨at' (SA s₀) (Layout.laneA K), p.n⟩, ⟨at' (SA s₀) (Layout.laneB K), p.n⟩] := by
      simp [lanesR, List.range_succ, List.flatMap_append]
    refine ⟨hc₂.step (by rw [h₃.gpr _ (by decide)]) h₃.rd h₃.wr h₃.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨scR s₀, by simp [W], by rw [eLB]; exact Offset.sub_base _ (by simp only [scrLen, scratchWords]; omega)⟩,
      fun r hr => by rw [h₃.gpr _ hr, h₂.gpr _ hr, h₁.gpr _ hr], ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [eR]
      exact ((h₁.frame.mono fun r hr => List.mem_append_left _ hr).trans
        (fr₂.mono fun r hr => by simp at hr; subst hr; simp)).trans (fr₃.mono fun r hr => by simp at hr; subst hr; simp)
    · rw [Proof.MlKem.bytesAt_frame fr₃ (by
        rcases (show k < K ∨ k = K by omega) with h | rfl
        · exact dB (hlB k h).2.2.2
        · exact dB hAB) (by omega)]
      rcases (show k < K ∨ k = K by omega) with h | rfl
      · rw [Proof.MlKem.bytesAt_frame fr₂ (dA (hlB k h).2.2.1) (by omega)]; exact h₁.lA k h
      · rw [b₂, sd₁]
    · rcases (show k < K ∨ k = K by omega) with h | rfl
      · rw [Proof.MlKem.bytesAt_frame fr₃ (dB (hlB k h).2.1) (by omega),
          Proof.MlKem.bytesAt_frame fr₂ (dA (hlB k h).1) (by omega)]
        exact h₁.lB k h
      · rw [b₃, sd₂, sd₁]

end Lanes

/-! ## `0 ‖ ctx_len` -/

theorem hdr_bytes (m : Mem) (a : Addr) {x : BitVec 32} (hx : x.toNat < 256) :
    bytesAt (m.writeW a (x * 256)) a 2 = [0, BitVec.ofNat 8 x.toNat] := by
  have e0 := writeW_byte m a (x * 256) (i := 0) (by decide)
  have e1 := writeW_byte m a (x * 256) (i := 1) (by decide)
  simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append]
  rw [e0, e1]
  have hm : (x * 256).toNat = x.toNat * 256 := by
    rw [BitVec.toNat_mul, show (256 : BitVec 32).toNat = 256 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [List.singleton_append]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hm, show (0 : BitVec 8).toNat = 0 from rfl, Nat.mul_zero, Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hm, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [Nat.mul_one]
    omega

section Pro2
variable {p : Params} {s₀ : State} (he : Ent p s₀) (hcl : (arg s₀ 4).toNat < 256)
include he hcl

theorem hdrIns_wp {s : State} (hc : Ctx p s₀ s) (hb : s.gpr .ebx = arg s₀ 7) {Q : State → Prop}
    (k : ∀ s', Ctx p s₀ s' → (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) →
      Frame [⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩] s.mem s'.mem →
      bytesAt s'.mem (at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr) 2 = hdrB s₀ → Q s') :
    WP isa (.block [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .imul3 .eax .eax 256,
      .store (Impl.SlhDsa.X86.at_ .ebx Impl.SlhDsa.X86.Shake.oHdr) .eax]) s Q := by
  have eH : Impl.SlhDsa.X86.Shake.oHdr = 2808 := rfl
  refine wp_ldarg he hc (by decide) fun s₁ u₁ => wp_imul3 fun s₂ u₂ => ?_
  have ha : addr (s.gpr .ebx) Impl.SlhDsa.X86.Shake.oHdr = at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr := by
    rw [hb]; exact addr_scr he (by rw [eH]; decide)
  refine wp_stm (B := s.gpr .ebx) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [ha, u₂.wr, u₁.wr]; exact in_scr he hc (by rw [eH]; decide)) fun s₃ u₃ => WP.block_nil ?_
  have hm : s₃.mem = s.mem.writeW (at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr) (arg s₀ 4 * 256) := by
    rw [u₃.mem, ha, u₂.mem, u₁.mem, u₂.gpr, u₁.gpr]
  have hf : Frame [⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩] s.mem s₃.mem := by
    rw [hm]; exact frame_writeW (w := 32) _ _ _
  refine k s₃ (hc.step (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) hf fun r hr => ?_)
    (fun r hr => by rw [u₃.gpr, u₂.other _ hr, u₁.other _ hr]) hf ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scR s₀, by simp [W], by rw [eH]; exact Offset.sub_base _ (by simp only [scrLen, scratchWords]; omega)⟩
  · rw [hm]; exact hdr_bytes _ _ hcl


/-- The keys, the lanes and `0 ‖ ctx_len`, after the first two loads. -/
theorem pro2_wp {s : State} (h : P1 p s₀ s) :
    WP isa (.block ((List.range 2).flatMap (fun c => Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * c) .esi
      (p.n * c) (p.n / 4)) ++ (Impl.SlhDsa.X86.Shake.seedLanes p ++
        ([.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .imul3 .eax .eax 256,
          .store (Impl.SlhDsa.X86.at_ .ebx Impl.SlhDsa.X86.Shake.oHdr) .eax] : List Instr)))) s (KCP p s₀) := by
  have hn := he.ps.n32
  have hn4 := he.ps.n4
  have e4 : 4 * (p.n / 4) = p.n := by omega
  have eP : Layout.oPkSeed = 3232 := rfl
  have eR : Layout.oPkRoot = 3264 := rfl
  have eH : Impl.SlhDsa.X86.Shake.oHdr = 2808 := rfl
  have eF : (List.range 2).flatMap (fun c => Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * c) .esi
      (p.n * c) (p.n / 4)) = Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * 0) .esi (p.n * 0) (p.n / 4) ++
        Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * 1) .esi (p.n * 1) (p.n / 4) := by
    simp [List.range_succ]
  rw [eF, List.append_assoc]
  refine WP.block_append (WP.mono (pkCopy_wp he h (c := 0) (by decide)) fun s₁ h₁ => ?_)
  have b₁ := h₁.bytes
  have f₁ := h₁.frame
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, e4] at b₁ f₁
  have hc₁ : Ctx p s₀ s₁ := h.ctx.step (by rw [h₁.gpr _ (by decide)]) h₁.rd h₁.wr f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scR s₀, by simp [W], by rw [eP]; exact Offset.sub_base _ (by simp only [scrLen, scratchWords]; omega)⟩
  have P1₁ : P1 p s₀ s₁ := ⟨hc₁, by rw [h₁.gpr _ (by decide), h.bx], by rw [h₁.gpr _ (by decide), h.si]⟩
  refine WP.block_append (WP.mono (pkCopy_wp he P1₁ (c := 1) (by decide)) fun s₂ h₂ => ?_)
  have b₂ := h₂.bytes
  have f₂ := h₂.frame
  simp only [Nat.mul_one, e4] at b₂ f₂
  have hc₂ : Ctx p s₀ s₂ := hc₁.step (by rw [h₂.gpr _ (by decide)]) h₂.rd h₂.wr f₂ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scR s₀, by simp [W], by rw [eP]; exact Offset.sub_base _ (by simp only [scrLen, scratchWords]; omega)⟩
  have hb₂ : s₂.gpr .ebx = arg s₀ 7 := by rw [h₂.gpr _ (by decide), P1₁.bx]
  -- the keys, after the copies
  have dSR : Region.Disjoint ⟨at' (SA s₀) Layout.oPkSeed, p.n⟩ ⟨at' (SA s₀) (Layout.oPkSeed + 32), p.n⟩ := by
    rw [eP]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  have seed₂ : bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n = seedB p s₀ := by
    rw [Proof.MlKem.bytesAt_frame f₂ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dSR)
      (by omega), b₁]
    have := pk_bytes he h.ctx (c := 0) (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    exact this
  have root₂ : bytesAt s₂.mem (at' (SA s₀) Layout.oPkRoot) p.n = rootB p s₀ := by
    rw [show Layout.oPkRoot = Layout.oPkSeed + 32 from rfl, b₂]
    have := pk_bytes he P1₁.ctx (c := 1) (by decide)
    simp only [Nat.mul_one] at this
    exact this
  refine WP.block_append (WP.mono (lanes_wp he 4 (by decide) hc₂ hb₂) fun s₃ h₃ => ?_)
  have hb₃ : s₃.gpr .ebx = arg s₀ 7 := by rw [h₃.gpr _ (by decide), hb₂]
  refine hdrIns_wp he hcl h₃.ctx hb₃ fun s₄ hc₄ g₄ f₄ hd₄ => ?_
  have dH : ∀ {o : Nat}, o + p.n ≤ 2808 ∨ (2812 ≤ o ∧ o + p.n ≤ 65536) → ∀ r ∈ [(⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩ : Region)],
      Region.Disjoint ⟨at' (SA s₀) o, p.n⟩ r := fun {o} ho r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [eH]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  refine ⟨hc₄, by rw [g₄ _ (by decide), hb₃], ?_, ?_, fun k hk => ?_, fun k hk => ?_, hd₄⟩
  · rw [Proof.MlKem.bytesAt_frame f₄ (dH (by rw [eP]; omega)) (by omega),
      Proof.MlKem.bytesAt_frame h₃.frame (lanesR_seed hn _ (by decide)) (by omega), seed₂]
  · rw [Proof.MlKem.bytesAt_frame f₄ (dH (by rw [eR]; omega)) (by omega),
      Proof.MlKem.bytesAt_frame h₃.frame (fun r hr => ?_) (by omega), root₂]
    simp only [lanesR, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨k, hk, rfl | rfl⟩ := hr
    · rw [eLA, eR]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    · rw [eLB, eR]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  · rw [Proof.MlKem.bytesAt_frame f₄ (dH (by rw [eLA]; omega)) (by omega), h₃.lA k hk, seed₂]
  · rw [Proof.MlKem.bytesAt_frame f₄ (dH (by rw [eLB]; omega)) (by omega), h₃.lB k hk, seed₂]

end Pro2


/-! ## As a piece -/

/-- The entry state of the body: `ctx_len < 256` and a signature of the right length. -/
def BPre (p : Params) (s₀ : State) : Prop := Ent p s₀ ∧ (arg s₀ 4).toNat < 256 ∧ (arg s₀ 6).toNat = p.sigLen

theorem pro1_taint :
    (VG.X86.taint.check (τr [.esp]) (.block [.mov .ebx (.mem Impl.SlhDsa.X86.Verify.vScr),
      .mov .esi (.mem Impl.SlhDsa.X86.Verify.vPk)]) (.block [] 1024)).isSome = true := by
  taint_decide

/-- The rest of `verifyPro`. -/
abbrev proRest (p : Params) : List Instr :=
  (List.range 2).flatMap (fun c => Impl.SlhDsa.X86.copyWords .ebx (Layout.oPkSeed + 32 * c) .esi
      (p.n * c) (p.n / 4)) ++ (Impl.SlhDsa.X86.Shake.seedLanes p ++
        [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .imul3 .eax .eax 256,
          .store (Impl.SlhDsa.X86.at_ .ebx Impl.SlhDsa.X86.Shake.oHdr) .eax])

theorem pro2_taint {p : Params} (hP : PSV p) :
    (VG.X86.taint.check (τr [.esp, .ebx, .esi]) (.block (proRest p)) (.block [] 1024)).isSome = true := by
  rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

theorem pro_eq (p : Params) : Impl.SlhDsa.X86.Verify.verifyPro p =
    ([.mov .ebx (.mem Impl.SlhDsa.X86.Verify.vScr), .mov .esi (.mem Impl.SlhDsa.X86.Verify.vPk)] : List Instr) ++
      proRest p := rfl

theorem proP_piece {p : Params} (hP : PSV p) :
    Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (KCP p) (.block (Impl.SlhDsa.X86.Verify.verifyPro p)) := by
  rw [pro_eq]
  refine Proof.SlhDsa.X86.XmssT.Piece.block_append (Piece.seq (B := P1 p) ?_ ?_)
  · exact Piece.taint [.esp] (fun s₀ s h₀ hc => pro1_wp h₀.1 hc)
      (fun s₀ s₀' s s' _ _ hq hc hc' r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hc.sp, hc'.sp, hq.esp]) pro1_taint
  · exact Piece.taint [.esp, .ebx, .esi] (fun s₀ s h₀ h => pro2_wp h₀.1 h₀.2.1 h)
      (fun s₀ s₀' s s' _ _ hq h h' r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [h.ctx.sp, h'.ctx.sp, hq.esp]
        · rw [h.bx, h'.bx, hq.args 7 (by decide)]
        · rw [h.si, h'.si, hq.args 0 (by decide)]) (pro2_taint hP)

/-- `verifyPro`, for SHAKE, whose table is nothing. -/
theorem pro_piece {p : Params} (hP : PS3 p) :
    Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (KC p) (.block (Impl.SlhDsa.X86.Verify.verifyPro p)) :=
  (proP_piece hP.psv).mono (fun _ _ _ h => h) fun _ _ _ h => h.kc (by rw [famOf_shake hP.fam]; trivial)


end VG.Proof.SlhDsa.X86.VerifyTop
