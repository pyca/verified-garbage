module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenPro
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Build
public import VerifiedGarbage.Proof.MdStream.X86_64.Common
public import VerifiedGarbage.Proof.Sha256.X86_64.Stream.Md
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsMain

/-!
# SLH-DSA (SHA2) on x86-64: the prologue of key generation

From `keygen`'s entry to its call of the compression function
(`kgPro_ok`): as SHAKE's (`KeyGen.pro_ok`), the callee-saved registers
saved, the keys at `oKeys` and `PK.seed` in every lane (`KMid`), then
SHA-256's initial hash value at `work + 1600`, the block
`PK.seed ‖ toByte(0, 48)` at `oBlk` and the call's arguments (`MidArgs`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout savedRegs copyWords)
open VG.Impl.SlhDsa.X86_64.Shake (oKgSave kgSave seedLanes)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr h0Word midPrep kgPro)
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_movm wp_addi wp_mov32i wp_store wp_movi64 ea_at)
open VG.Proof.SlhDsa.X86_64.Levels (in_scr in_scr' at_add disj_scr scr0)
open VG.Proof.SlhDsa.X86_64.KeyGen (SavePost save_ok KeysI keys_ok SeedI seed_ok lanesR lane)

/-- Between the keys and the call of `xmssTree`, from the entry `σ` with
`scratch = S` and `seeds = X`: what `KeyGen.KPro` says but the lanes'
addresses, the table and the arguments. -/
structure KMid (p : Params) (σ : State) (S X : Addr) (s : State) : Prop where
  bx : s.gpr .rbx = S
  r12 : s.gpr .r12 = σ.gpr .rsi
  r13 : s.gpr .r13 = σ.gpr .rdx
  sp : s.gpr .rsp = σ.gpr .rsp
  keep : ∀ r, r = .rbp ∨ r = .r14 ∨ r = .r15 → s.gpr r = σ.gpr r
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  saved : ∀ i < 5, s.mem.readW (at' S (oKgSave + 8 * i)) 64 = σ.gpr (savedRegs.getD i .rbx)
  keys : ∀ c < 3, bytesAt s.mem (at' S (Layout.oKeys + 32 * c)) p.n = bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n
  seeds : ∀ k < 4, ∀ b < 2, bytesAt s.mem (at' S (lane k b)) p.n = bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n
  frame : Frame [⟨S, 2 ^ 16⟩, below (σ.gpr .rsp) 8] σ.mem s.mem

/-- The 8 bytes below the stack pointer, outside `scratch`, hold nothing of `KMid`. -/
theorem KMid.patch {p : Params} (hn : p.n ≤ 32) {σ : State} {S X : Addr} (hd : (below (σ.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩)
    {b : State} (h : KMid p σ S X b) (hv : Mem) (u : Nat → BitVec 64) : KMid p σ S X (b.patch (hole (σ.gpr .rsp)) hv u) := by
  have eK : Layout.oKeys = 3168 := rfl
  have e2 : oKgSave = 34080 := rfl
  have eA : Layout.oA = 3296 := rfl
  have hf : Frame [below (σ.gpr .rsp) 8] b.mem (b.patch (hole (σ.gpr .rsp)) hv u).mem := frame_overlay _ _ _
  have hr : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → ∀ r ∈ [below (σ.gpr .rsp) 8], Region.Disjoint ⟨at' S o, l⟩ r :=
    fun h r hr => by simp only [List.mem_singleton] at hr; subst hr; exact (hd.sub_right (Levels.sub_scr S h)).symm
  exact ⟨h.bx, h.r12, h.r13, h.sp, h.keep, h.rd, h.wr,
    fun i hi => (Thash4Avx.readW_frame hf (hr (by omega))).trans (h.saved i hi),
    fun c hc => (bytesAt_frame hf (hr (by omega)) (by omega)).trans (h.keys c hc),
    fun k hk b hb => (bytesAt_frame hf (hr (by have := KeyGen.lane_lt (k := k) (b := b) hk; omega)) (by omega)).trans
      (h.seeds k hk b hb),
    h.frame.trans (hf.mono fun r h => by simp only [List.mem_singleton] at h; simp [h])⟩

/-- The registers saved, the keys and the lanes' `PK.seed`. -/
theorem front_ok {p : Params} (hn : p.n ≤ 32) (h8 : p.n % 8 = 0) {σ : State} {S X : Addr}
    (hS : σ.gpr .rcx = S) (hX : σ.gpr .rdi = X) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr)
    (hr : (⟨X, 3 * p.n⟩ : Region) ∈ σ.rd) (hXf : X.toNat + 3 * p.n ≤ 2 ^ 64)
    (hdis : Region.Disjoint ⟨X, 3 * p.n⟩ ⟨S, 2 ^ 16⟩) :
    WP isa (.block (kgSave .rcx ++ ([.mov .rbx (.reg .rcx), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx)] : List Instr) ++
      (List.range 3).flatMap (fun c => copyWords .rbx (Layout.oKeys + 32 * c) .rdi (p.n * c) (p.n / 8)) ++
      seedLanes p)) σ (fun t => KMid p σ S X t ∧ ∀ g, g ≠ .rax → g ≠ .rbx → g ≠ .r12 → g ≠ .r13 → t.gpr g = σ.gpr g) := by
  have eK : Layout.oKeys = 3168 := rfl
  have eA : Layout.oA = 3296 := rfl
  have eP : Layout.oPkSeed = 3232 := rfl
  have e2 : oKgSave = 34080 := rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (save_ok (s := σ) (by rw [hS]; exact hw)) fun t₁ h₁ => ?_)
  have sv₁ : ∀ i < 5, t₁.mem.readW (at' S (oKgSave + 8 * i)) 64 = σ.gpr (savedRegs.getD i .rbx) := by
    rw [← hS]; exact h₁.saved
  have f₁ : Frame [⟨at' S oKgSave, 48⟩] σ.mem t₁.mem := by rw [← hS]; exact h₁.frame
  refine wp_mov fun t₂ u₂ => wp_mov fun t₃ u₃ => wp_mov fun t₄ u₄ => ?_
  have hb₄ : t₄.gpr .rbx = S := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, h₁.gpr, hS]
  have hw₄ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₄.wr := by rw [u₄.wr, u₃.wr, u₂.wr, h₁.wr]; exact hw
  have hm₄ : t₄.mem = t₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  have hx₄ : t₄.gpr .rdi = X := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), h₁.gpr, hX]
  have hr₄ : (⟨X, 3 * p.n⟩ : Region) ∈ t₄.rd := by rw [u₄.rd, u₃.rd, u₂.rd, h₁.rd]; exact hr
  refine WP.block_append (WP.mono (keys_ok hn h8 hb₄ hx₄ hw₄ hr₄ hXf hdis) fun t₆ ⟨g₆, rd₆, w₆, k₆, f₆⟩ => ?_)
  have hb₆ : t₆.gpr .rbx = S := by rw [g₆ _ (by decide), hb₄]
  have hw₆ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₆.wr := by rw [w₆]; exact hw₄
  refine WP.mono (seed_ok hn h8 hb₆ hw₆) fun t₇ ⟨g₇, rd₇, w₇, s₇, f₇⟩ => ?_
  -- the seeds, outside `scratch`
  have hXs : ∀ c < 3, bytesAt t₄.mem (X + BitVec.ofNat 64 (p.n * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    have := Nat.mul_le_mul_left p.n (show c ≤ 2 by omega)
    rw [hm₄, bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hdis.sub_left (Offset.sub_base X (by omega))).sub_right (Offset.sub_base S (by omega))) (by omega)]
  have hkeys : ∀ c < 3, bytesAt t₇.mem (at' S (Layout.oKeys + 32 * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    have d₁ : ∀ r ∈ [lanesR S], Region.Disjoint ⟨at' S (Layout.oKeys + 32 * c), p.n⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (by omega) (by omega) (by omega)
    rw [bytesAt_frame f₇ d₁ (by omega), k₆ c hc, hXs c hc]
  have hpk : bytesAt t₆.mem (at' S Layout.oPkSeed) p.n = bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n := by
    rw [← hXs 2 (by decide), ← k₆ 2 (by decide)]; rfl
  have gu : ∀ g, g ≠ .rax → g ≠ .rbx → g ≠ .r12 → g ≠ .r13 → t₇.gpr g = σ.gpr g := fun g a b c d => by
    rw [g₇ _ a, g₆ _ a, u₄.other _ d, u₃.other _ c, u₂.other _ b, h₁.gpr]
  refine ⟨⟨by rw [g₇ _ (by decide)]; exact hb₆, ?_, ?_, gu _ (by decide) (by decide) (by decide) (by decide),
    fun r hr => by rcases hr with rfl | rfl | rfl <;> exact gu _ (by decide) (by decide) (by decide) (by decide),
    by rw [rd₇, rd₆, u₄.rd, u₃.rd, u₂.rd, h₁.rd], by rw [w₇, w₆, u₄.wr, u₃.wr, u₂.wr, h₁.wr], fun i hi => ?_,
    hkeys, fun k hk b hb => ?_, ?_⟩, gu⟩
  · rw [g₇ _ (by decide), g₆ _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), h₁.gpr]
  · rw [g₇ _ (by decide), g₆ _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), h₁.gpr]
  · rw [Thash4Avx.readW_frame f₇ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (by omega) (by omega) (by omega),
      Thash4Avx.readW_frame f₆ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (by omega) (by omega) (by omega), hm₄]
    exact sv₁ i hi
  · rw [← hpk]
    have := s₇ k hk
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact this.1
    · exact this.2
  · have hsub : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
        ∃ r' ∈ [(⟨S, 2 ^ 16⟩ : Region)], Region.Sub r r' := fun {o l} h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Levels.sub_scr S h⟩
    have r₄ : Frame [⟨S, 2 ^ 16⟩] t₁.mem t₄.mem := by rw [hm₄]; exact Frame.refl _ _
    exact ((f₁.sub (hsub (by omega))).trans (r₄.trans ((f₆.sub (hsub (by omega))).trans
      (f₇.sub (hsub (by omega)))))).mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr]

/-! ## The mid-state's arguments -/

open VG.Proof.SlhDsa.X86_64.Thash4Sha2 (Cont cont_zero cont_writeW64 cont_mono byte_readW64)

/-- Byte `j` of SHA-256's initial hash value as `[u32; 8]`. -/
def h0Byte (j : Nat) : Byte := (Spec.Sha256.H0[j / 4]!).extractLsb' (8 * (j % 4)) 8

theorem h0Word_bytes : ∀ k < 4, ∀ i < 8, (h0Word k).extractLsb' (8 * i) 8 = h0Byte (8 * k + i) := by decide

/-- SHA-256's initial hash value, from its bytes. -/
theorem stateAt_h0 {m : Mem} {p : Addr} (h : Cont m p h0Byte 32) : Spec.Sha256.stateAt m p = Spec.Sha256.H0 := by
  apply Vector.ext; intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW]
  have e : (m.read (p + BitVec.ofNat 64 (4 * j)) (32 / 8)) = Spec.Sha256.H0[j]! := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [Thash4Sha2.add_ofNat, h _ (by omega), h0Byte, show (4 * j + i) / 4 = j by omega,
      show (4 * j + i) % 4 = i by omega]
  rw [e, BitVec.setWidth_eq, getElem!_pos Spec.Sha256.H0 j hj]

/-- What a block of stores into `[B, B + len)` keeps, after its first `k` bytes are `f`'s. -/
def BufI (t : State) (B : Addr) (f : Nat → Byte) (len k : Nat) (u : State) : Prop :=
  (∀ g, g ≠ .rax → u.gpr g = t.gpr g) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ Cont u.mem B f k ∧ Frame [⟨B, len⟩] t.mem u.mem

theorem h0_ok {t : State} {S : Addr} (hb : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) :
    WP isa (.block ((List.range 4).flatMap fun k =>
        [.movImm64 .rax (h0Word k), .store (Impl.Sha3.X86_64.at_ .rbx (oMid + 8 * k)) .rax])) t
      (BufI t (at' S oMid) h0Byte 32 32) := by
  have o : oMid = 1600 := rfl
  refine KeyGen.wp_flatMap (P := fun k u => BufI t (at' S oMid) h0Byte 32 (8 * k) u) 4
    ⟨fun _ _ => rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩ fun k hk u ⟨g, r, w, c, f⟩ => ?_
  refine wp_movi64 fun u₁ v₁ => wp_store (a := at' S oMid + BitVec.ofNat 64 (8 * k))
    (by rw [ea_at, v₁.other _ (by decide), g _ (by decide), hb, Thash4Sha2.add_ofNat])
    (by rw [v₁.wr, w, Thash4Sha2.add_ofNat]; exact in_scr hw (by omega)) fun u₂ g₂ m₂ r₂ w₂ => WP.block_nil ?_
  refine ⟨fun g' h => by rw [g₂, v₁.other _ h, g _ h], by rw [r₂, v₁.rd, r], by rw [w₂, v₁.wr, w], ?_, ?_⟩
  · rw [m₂, v₁.gpr, v₁.mem, show 8 * (k + 1) = 8 * k + 8 by omega]
    exact cont_writeW64 c (by omega) (by omega) (by omega) fun i hi _ => h0Word_bytes k hk i hi
  · rw [m₂, v₁.mem]
    exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))

/-- The block `PK.seed ‖ toByte(0, 48)`, byte `j`. -/
abbrev blkByte (pk : List Byte) (j : Nat) : Byte := (pk ++ Spec.SlhDsa.toByte 0 48).getD j 0

theorem copy_ok {t : State} {S : Addr} (hb : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) {pk : List Byte}
    (hpk : ∀ j < 16, t.mem (at' S (Layout.oPkSeed + j)) = blkByte pk j) :
    WP isa (.block (copyWords .rbx oBlk .rbx Layout.oPkSeed 2)) t (BufI t (at' S oBlk) (blkByte pk) 64 16) := by
  have o : oBlk = 30560 := rfl
  have eP : Layout.oPkSeed = 3232 := rfl
  refine KeyGen.wp_flatMap (P := fun k u => BufI t (at' S oBlk) (blkByte pk) 64 (8 * k) u) 2
    ⟨fun _ _ => rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩ fun k hk u ⟨g, r, w, c, f⟩ => ?_
  refine wp_movm (a := at' S (Layout.oPkSeed + 8 * k)) (by rw [ea_at, g _ (by decide), hb])
    (by rw [r, w]; exact in_scr' hw (by omega)) fun u₁ v₁ => wp_store (a := at' S oBlk + BitVec.ofNat 64 (8 * k))
    (by rw [ea_at, v₁.other _ (by decide), g _ (by decide), hb, Thash4Sha2.add_ofNat])
    (by rw [v₁.wr, w, Thash4Sha2.add_ofNat]; exact in_scr hw (by omega)) fun u₂ g₂ m₂ r₂ w₂ => WP.block_nil ?_
  refine ⟨fun g' h => by rw [g₂, v₁.other _ h, g _ h], by rw [r₂, v₁.rd, r], by rw [w₂, v₁.wr, w], ?_, ?_⟩
  · rw [m₂, v₁.gpr, v₁.mem, show 8 * (k + 1) = 8 * k + 8 by omega]
    refine cont_writeW64 c (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, Thash4Sha2.add_ofNat, ← hpk _ (by omega), Nat.add_assoc]
    refine f _ fun r hr hc => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact Thash4Sha2.not_contains_off S (by omega) (by omega) (by omega) (by omega) hc
  · rw [m₂, v₁.mem]
    exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))

theorem zeros_ok {t : State} {S : Addr} (hb : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) {pk : List Byte}
    (hl : pk.length = 16) (h0 : t.gpr .rax = 0) (hc : Cont t.mem (at' S oBlk) (blkByte pk) 16) :
    WP isa (.block ((List.range 6).map fun i => .store (Impl.Sha3.X86_64.at_ .rbx (oBlk + 16 + 8 * i)) .rax)) t
      (BufI t (at' S oBlk) (blkByte pk) 64 64) := by
  have o : oBlk = 30560 := rfl
  refine WP.mono (Levels.wp_rangeMap (P := fun k u => BufI t (at' S oBlk) (blkByte pk) 64 (16 + 8 * k) u ∧
      u.gpr .rax = 0) 6 ⟨⟨fun _ _ => rfl, rfl, rfl, hc, Frame.refl _ _⟩, h0⟩ fun k hk u ⟨⟨g, r, w, c, f⟩, ha⟩ => ?_)
    fun _ h => h.1
  refine wp_store (a := at' S oBlk + BitVec.ofNat 64 (16 + 8 * k))
    (by rw [ea_at, g _ (by decide), hb, Thash4Sha2.add_ofNat, Nat.add_assoc])
    (by rw [w, Thash4Sha2.add_ofNat]; exact in_scr hw (by omega)) fun u₂ g₂ m₂ r₂ w₂ => WP.block_nil ?_
  refine ⟨⟨fun g' h => by rw [g₂, g _ h], by rw [r₂, r], by rw [w₂, w], ?_, ?_⟩, by rw [g₂, ha]⟩
  · rw [m₂, show 16 + 8 * (k + 1) = 16 + 8 * k + 8 by omega]
    refine cont_writeW64 c (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [ha]
    simp only [blkByte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hl]
    simp only [Spec.SlhDsa.toByte, List.getElem?_map, List.getElem?_range (show 16 + 8 * k + i - 16 < 48 by omega)]
    simp
  · rw [m₂]
    exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))

/-- `KMid` through stores into `work[1600, 1632)` and the block. -/
theorem KMid.frame_mid {p : Params} (hn : p.n = 16) {σ : State} {S X : Addr} {t u : State} (hk : KMid p σ S X t)
    (hg : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → u.gpr g = t.gpr g)
    (hr : u.rd = t.rd) (hw : u.wr = t.wr)
    (hf : Frame [⟨at' S oMid, 32⟩, ⟨at' S oBlk, 64⟩] t.mem u.mem) : KMid p σ S X u := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have eK : Layout.oKeys = 3168 := rfl
  have e2 : oKgSave = 34080 := rfl
  have eA : Layout.oA = 3296 := rfl
  have hd : ∀ {a l : Nat}, (a + l ≤ 1600 ∨ (1632 ≤ a ∧ a + l ≤ 30560) ∨ 30624 ≤ a) → a + l ≤ 2 ^ 16 →
      ∀ r ∈ [(⟨at' S oMid, 32⟩ : Region), ⟨at' S oBlk, 64⟩], Region.Disjoint ⟨at' S a, l⟩ r := fun {a l} h h' r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint S (by omega) (by omega) (by omega)
    · exact Offset.disjoint S (by omega) (by omega) (by omega)
  refine ⟨by rw [hg _ (by decide) (by decide) (by decide) (by decide) (by decide), hk.bx],
    by rw [hg _ (by decide) (by decide) (by decide) (by decide) (by decide), hk.r12],
    by rw [hg _ (by decide) (by decide) (by decide) (by decide) (by decide), hk.r13],
    by rw [hg _ (by decide) (by decide) (by decide) (by decide) (by decide), hk.sp],
    fun r h => by rcases h with rfl | rfl | rfl <;>
      (rw [hg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hk.keep _ (by simp)),
    by rw [hr, hk.rd], by rw [hw, hk.wr], fun i hi => ?_, fun c hc => ?_, fun k hk' b hb => ?_, ?_⟩
  · rw [Thash4Avx.readW_frame hf (hd (by omega) (by omega))]; exact hk.saved i hi
  · rw [bytesAt_frame hf (hd (by rw [hn]; omega) (by rw [hn]; omega)) (by omega)]; exact hk.keys c hc
  · have := KeyGen.lane_lt (k := k) (b := b) hk'
    rw [bytesAt_frame hf (hd (by rw [hn]; omega) (by rw [hn]; omega)) (by omega)]; exact hk.seeds k hk' b hb
  · exact hk.frame.trans (hf.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Levels.sub_scr S (by omega)⟩
      · exact ⟨_, List.mem_cons_self .., Levels.sub_scr S (by omega)⟩)

theorem cont_frame {m m' : Mem} {B : Addr} {f : Nat → Byte} {k : Nat} {rs : List Region} (h : Cont m B f k)
    (hf : Frame rs m m') (hd : ∀ j < k, ∀ r ∈ rs, ¬ r.Contains (B + BitVec.ofNat 64 j) 1) : Cont m' B f k :=
  fun j hj => (hf _ (hd j hj)).trans (h j hj)

/-- `Cont` through bytes written below the stack pointer. -/
theorem cont_patch {b : State} {S sp : Addr} (hd : (below sp 8).Disjoint ⟨S, 2 ^ 16⟩) {o : Nat} {f : Nat → Byte} {k : Nat}
    (ho : o + k ≤ 2 ^ 16) (h : Cont b.mem (at' S o) f k) (hv : Mem) (u : Nat → BitVec 64) :
    Cont (b.patch (hole sp) hv u).mem (at' S o) f k :=
  cont_frame h (frame_overlay _ _ _) fun j hj r hr hc => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hd _ hc (Levels.sub_scr S ho _ (Offset.contains_base _ (by omega) (by omega)))

/-- `midPrep` from any state with `scratch` in `rbx` and `PK.seed` (`pk`)
at `oPkSeed`: SHA-256's initial hash value at `work + 1600`, the block at
`oBlk`, and the compression function's arguments. -/
theorem midRaw_ok {p : Params} (hn : p.n = 16) {S : Addr} {t : State} (hb : t.gpr .rbx = S)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) {pk : List Byte} (hpkl : pk.length = 16)
    (hkey : bytesAt t.mem (at' S Layout.oPkSeed) 16 = pk) :
    WP isa (.block (midPrep p)) t (fun u => u.rd = t.rd ∧ u.wr = t.wr ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → u.gpr g = t.gpr g) ∧
      Frame [⟨at' S oMid, 32⟩, ⟨at' S oBlk, 64⟩] t.mem u.mem ∧
      u.gpr .rdi = at' S oMid ∧ u.gpr .rsi = at' S oBlk ∧ u.gpr .rdx = 1 ∧ u.gpr .rcx = at' S oCScr ∧
      Cont u.mem (at' S oMid) h0Byte 32 ∧ Cont u.mem (at' S oBlk) (blkByte pk) 64) := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have eP : Layout.oPkSeed = 3232 := rfl
  simp only [midPrep, hn, Nat.reduceDiv, Nat.reduceSub, List.append_assoc, List.cons_append]
  refine WP.block_append (WP.mono (h0_ok hb hw) fun t₁ ⟨g₁, r₁, w₁, c₁, f₁⟩ => ?_)
  have hb₁ : t₁.gpr .rbx = S := by rw [g₁ _ (by decide), hb]
  have hw₁ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₁.wr := by rw [w₁]; exact hw
  have hpk : ∀ j < 16, t₁.mem (at' S (Layout.oPkSeed + j)) = blkByte pk j := fun j hj => by
    have e := congrArg (fun l => l.getD j 0) hkey
    simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some] at e
    rw [blkByte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpkl]; exact hj), ← e,
      Thash4Sha2.add_ofNat]
    refine f₁ _ fun r hr hc => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact Thash4Sha2.not_contains_off S (by omega) (by omega) (by omega) (by omega) hc
  refine WP.block_append (WP.mono (copy_ok hb₁ hw₁ hpk) fun t₂ ⟨g₂, r₂, w₂, c₂, f₂⟩ => ?_)
  have hb₂ : t₂.gpr .rbx = S := by rw [g₂ _ (by decide), hb₁]
  have hw₂ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₂.wr := by rw [w₂]; exact hw₁
  refine wp_mov32i fun t₃ u₃ => ?_
  have hb₃ : t₃.gpr .rbx = S := by rw [u₃.other _ (by decide), hb₂]
  have hw₃ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₃.wr := by rw [u₃.wr]; exact hw₂
  refine WP.block_append (WP.mono (zeros_ok hb₃ hw₃ hpkl (by rw [u₃.gpr]; rfl) (by rw [u₃.mem]; exact c₂))
    fun t₄ ⟨g₄, r₄, w₄, c₄, f₄⟩ => ?_)
  have hb₄ : t₄.gpr .rbx = S := by rw [g₄ _ (by decide), hb₃]
  refine wp_mov fun t₅ u₅ => wp_addi fun t₆ u₆ => wp_mov fun t₇ u₇ => wp_addi fun t₈ u₈ => wp_mov32i fun t₉ u₉ =>
    wp_mov fun t₁₀ u₁₀ => wp_addi fun t₁₁ u₁₁ => WP.block_nil ?_
  have hm : t₁₁.mem = t₄.mem := by
    rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem]
  have gk : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → t₁₁.gpr g = t.gpr g :=
    fun g a b c d e => by
      rw [u₁₁.other _ e, u₁₀.other _ e, u₉.other _ d, u₈.other _ c, u₇.other _ c, u₆.other _ b, u₅.other _ b,
        g₄ _ a, u₃.other _ a, g₂ _ a, g₁ _ a]
  have hr : t₁₁.rd = t.rd := by
    rw [u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, r₄, u₃.rd, r₂, r₁]
  have hwr : t₁₁.wr = t.wr := by
    rw [u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, w₄, u₃.wr, w₂, w₁]
  have dmb : ∀ j < 32, ∀ r ∈ [(⟨at' S oBlk, 64⟩ : Region)], ¬ r.Contains (at' S oMid + BitVec.ofNat 64 j) 1 :=
    fun j hj r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [Thash4Sha2.add_ofNat] at hc
      exact Thash4Sha2.not_contains_off S (by omega) (by omega) (by omega) (by omega) hc
  have F : Frame [⟨at' S oMid, 32⟩, ⟨at' S oBlk, 64⟩] t.mem t₁₁.mem := by
    rw [hm]
    have e₃ : t₃.mem = t₂.mem := u₃.mem
    exact (f₁.mono fun r hr => by simp at hr ⊢; simp [hr]).trans ((f₂.mono fun r hr => by simp at hr ⊢; simp [hr]).trans
      (by rw [← e₃]; exact f₄.mono fun r hr => by simp at hr ⊢; simp [hr]))
  refine ⟨hr, hwr, gk, F, ?_, ?_, ?_, ?_, ?_, by rw [hm]; exact c₄⟩
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), u₆.gpr, u₅.gpr, hb₄, Levels.sx_ofNat (by omega)]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.gpr,
      u₆.other _ (by decide), u₅.other _ (by decide), hb₄, Levels.sx_ofNat (by omega)]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr]; rfl
  · rw [u₁₁.gpr, u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), hb₄, Levels.sx_ofNat (by omega)]
  · rw [hm]
    refine cont_frame (cont_frame c₁ f₂ dmb) (by rw [← u₃.mem]; exact f₄) dmb

/-- `midPrep` in key generation. -/
theorem mid_ok {p : Params} (hn : p.n = 16) {σ : State} {S X : Addr} (hwσ : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr)
    {t : State} (hk : KMid p σ S X t) :
    WP isa (.block (midPrep p)) t (fun u => KMid p σ S X u ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → u.gpr g = t.gpr g) ∧
      u.gpr .rdi = at' S oMid ∧ u.gpr .rsi = at' S oBlk ∧ u.gpr .rdx = 1 ∧ u.gpr .rcx = at' S oCScr ∧
      Cont u.mem (at' S oMid) h0Byte 32 ∧
      Cont u.mem (at' S oBlk) (blkByte (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n)) 64) := by
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr := by rw [hk.wr]; exact hwσ
  have hpkl : (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n).length = 16 := by simp [bytesAt, hn]
  have hkey := hk.keys 2 (by decide)
  rw [show Layout.oKeys + 32 * 2 = Layout.oPkSeed from rfl, hn] at hkey
  refine WP.mono (midRaw_ok hn hk.bx hw hpkl (by rw [hkey, hn])) fun u ⟨hr, hwr, gk, F, a1, a2, a3, a4, c1, c2⟩ =>
    ⟨hk.frame_mid hn gk hr hwr F, gk, a1, a2, a3, a4, c1, c2⟩

/-! ## The call -/

open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK callEntry_byte)

/-- The precondition of the call of the compression function on the block,
with its regions. -/
theorem midCall_pre {so : Nat} (hso : so ≤ 560) {S : Addr} {s : State}
    (hwr : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr) (hstk : (below (s.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩)
    (hdi : s.gpr .rdi = at' S oMid) (hsi : s.gpr .rsi = at' S oBlk) (hdx : s.gpr .rdx = 1)
    (hcx : s.gpr .rcx = at' S oCScr) :
    (compressK (P := Proof.Sha256.X86_64.Stream.paramsS so) md).pre
      (s.callEntry.withRegions [⟨at' S oBlk, 64 * 1⟩] [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩]) ∧
    Covers ([⟨at' S oBlk, 64 * 1⟩] ++ [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩]) (s.rd ++ s.wr) ∧
    Covers [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩] s.wr := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have hN : Proof.Sha256.X86_64.Stream.params.N = 32 := rfl
  have hB : Proof.Sha256.X86_64.Stream.params.B = 64 := rfl
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hne : ∀ r : Reg, r ≠ .rsp → s.callEntry.gpr r = s.gpr r := fun r h => State.callEntry_gpr _ h
  have hsk : ∀ {a n : Nat}, a + n ≤ 2 ^ 16 → (below (s.gpr .rsp) 8).Disjoint ⟨at' S a, n⟩ := fun h =>
    hstk.sub_right (Levels.sub_scr S h)
  have hwk : ∀ {a n : Nat}, a + n ≤ 2 ^ 16 → Covers [⟨at' S a, n⟩] s.wr := fun h =>
    Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, hwr, _, rfl, h⟩
  refine ⟨?_, Covers.right (Covers.append_left (hwk (a := oBlk) (n := 64 * 1) (by omega))
      (Covers.pair (hwk (a := oMid) (n := 32) (by omega)) (hwk (a := oCScr) (n := so) (by omega)))),
    Covers.pair (hwk (a := oMid) (n := 32) (by omega)) (hwk (a := oCScr) (n := so) (by omega))⟩
  simp only [compressK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.callEntry_rsp,
    hne _ (by decide : Reg.rdi ≠ .rsp), hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp),
    hne _ (by decide : Reg.rcx ≠ .rsp), hdi, hsi, hdx, hcx, hN, hB, h1]
  exact ⟨trivial, trivial, Offset.disjoint _ (by omega) (by omega) (by omega),
    Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega),
    hsk (a := oMid) (n := 32) (by omega), hsk (a := oCScr) (n := so) (by omega)⟩

/-- The call of the compression function on the block: `work + 1600` then
holds the hash value after it (`MidTable`). -/
theorem midCall_ok {so : Nat} (hso : so ≤ 560) {name : String} {code : Prog isa}
    (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) {S : Addr} {s : State}
    (hwr : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr)
    (hstk : (below (s.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩)
    (hdi : s.gpr .rdi = at' S oMid) (hsi : s.gpr .rsi = at' S oBlk) (hdx : s.gpr .rdx = 1)
    (hcx : s.gpr .rcx = at' S oCScr) {pk : List Byte} (hl : pk.length = 16)
    (hh0 : Cont s.mem (at' S oMid) h0Byte 32) (hblk : Cont s.mem (at' S oBlk) (blkByte pk) 64) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩, below (s.gpr .rsp) 8] s.mem s'.mem →
      MidTable pk s'.mem S → Q s') :
    WP isa (.call name code) s Q := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have hN : Proof.Sha256.X86_64.Stream.params.N = 32 := rfl
  have hB : Proof.Sha256.X86_64.Stream.params.B = 64 := rfl
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hne : ∀ r : Reg, r ≠ .rsp → s.callEntry.gpr r = s.gpr r := fun r h => State.callEntry_gpr _ h
  have hsk : ∀ {a n : Nat}, a + n ≤ 2 ^ 16 → (below (s.gpr .rsp) 8).Disjoint ⟨at' S a, n⟩ := fun h =>
    hstk.sub_right (Levels.sub_scr S h)
  have hwk : ∀ {a n : Nat}, a + n ≤ 2 ^ 16 → Covers [⟨at' S a, n⟩] s.wr := fun h =>
    Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, hwr, _, rfl, h⟩
  refine WP.call (k := compressK (P := Proof.Sha256.X86_64.Stream.paramsS so) md) hf.verified hf.nosp
    (by rw [hf.depth]; decide) (rd := [⟨at' S oBlk, 64 * 1⟩])
    (wr := [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩]) ?_ ?_ ?_ ?_
  · simp only [compressK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.callEntry_rsp,
      hne _ (by decide : Reg.rdi ≠ .rsp), hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp),
      hne _ (by decide : Reg.rcx ≠ .rsp), hdi, hsi, hdx, hcx, hN, hB, h1]
    refine ⟨trivial, trivial, Offset.disjoint _ (by omega) (by omega) (by omega),
      Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega),
      hsk (a := oMid) (n := 32) (by omega), hsk (a := oCScr) (n := so) (by omega)⟩
  · exact Covers.right (Covers.append_left (hwk (a := oBlk) (n := 64 * 1) (by omega))
      (Covers.pair (hwk (a := oMid) (n := 32) (by omega)) (hwk (a := oCScr) (n := so) (by omega))))
  · exact Covers.pair (hwk (a := oMid) (n := 32) (by omega)) (hwk (a := oCScr) (n := so) (by omega))
  intro s' hrd' hwr' hcs hfr _ ⟨s₃, hm₃, _, hpost⟩
  simp only [compressK, State.withRegions_gpr, State.withRegions_mem, hne _ (by decide : Reg.rdi ≠ .rsp),
    hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp), hdi, hsi, hdx, hm₃, hN, hB, h1] at hpost
  refine hQ s' hrd' hwr' hcs (by rw [hf.depth] at hfr; simpa using hfr) ?_
  show md.stateAt s'.mem (at' S oMid) = md.compressList Spec.Sha256.H0 (pk ++ toByte 0 (64 - pk.length)) 1
  have hst : md.stateAt s.callEntry.mem (at' S oMid) = Spec.Sha256.H0 := by
    rw [md.stateAt_congr fun i hi =>
      callEntry_byte s (R := ⟨at' S oMid, 32⟩) (hsk (a := oMid) (n := 32) (by omega)) (show 32 ≤ 2 ^ 64 by decide) hi]
    exact stateAt_h0 hh0
  refine hpost.trans ((congrArg (fun h => md.compressBlocks h s.callEntry.mem (at' S oBlk) 1) hst).trans ?_)
  rw [hl]
  refine md.compressBlocks_eq fun j hj => ?_
  rw [callEntry_byte s (R := ⟨at' S oBlk, 64⟩) (hsk (a := oBlk) (n := 64) (by omega)) (show 64 ≤ 2 ^ 64 by decide) (by omega),
    hblk j (by omega)]

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
