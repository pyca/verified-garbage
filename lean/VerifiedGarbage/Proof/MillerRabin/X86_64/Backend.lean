module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Impl.MillerRabin.X86_64.Round
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Framework.X86_64.ModeSim
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MillerRabin.Contract
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Contract
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Stack
public import VerifiedGarbage.Proof.MillerRabin.X86_64.StageFrame
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.RsaKeyGen.Slots
public import VerifiedGarbage.Proof.RsaKeyGen.Table
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrSq
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Impl.RsaKeyGen.X86_64.Candidate
import VerifiedGarbage.Proof.Bignum.CrtExp
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Bignum.X86_64.MontFnVerified
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineRel
import VerifiedGarbage.Proof.MillerRabin.Representation
import VerifiedGarbage.Proof.MillerRabin.X86_64.Context
import VerifiedGarbage.Proof.RsaKeyGen.Gcd
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.CTBase
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.GcdStep


/-! # Restore one saved bookkeeping word -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.MillerRabin.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.MlKem.X86_64

theorem restorePair_ok {s : State} {B S : Addr} {Z j d : Nat} {v : BitVec 64}
    (h : Scr s B Z) (hZ : 256 ≤ Z) (hB : s.gpr .rdi = B) (hS : s.gpr .rsp = S)
    (hj : j < 32) (hL : InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8)
    (hv : s.mem.readW (S + BitVec.ofNat 64 d) 64 = v) :
    WP isa (.block (restorePair j d)) s fun t =>
      t.mem = s.mem.writeW (off B (8 * j)) v ∧ Keep [.r11] s t := by
  have hW : InRegions s.wr (off B (8 * j)) 8 := h.st (by omega_arith)
  exact WP.keep [.r11] (by
    xrun [restorePair, State.ea, hB, hS, hdr, hdrOff, BitVec.ofInt_natCast, hL, hv, hW]) rfl

/-- Restore a list of slots; header stores keep every saved stack word. -/
theorem restorePairs_ok {s : State} {B S : Addr} {Z : Nat}
    (h : Scr s B Z) (hZ : 256 ≤ Z) : ∀ (ps : List (Nat × Nat)) (t : State),
    (∀ p ∈ ps, p.1 < 32 ∧ InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 p.2) 8 ∧
      ∀ m', Outside B 0 256 s.mem m' →
        m'.readW (S + BitVec.ofNat 64 p.2) 64 = s.mem.readW (S + BitVec.ofNat 64 p.2) 64) →
    t.gpr .rdi = B → t.gpr .rsp = S → t.rd = s.rd → t.wr = s.wr → Outside B 0 256 s.mem t.mem →
    WP isa (.block (restorePairs ps)) t fun u =>
      u.mem = ps.foldl (fun m p => m.writeW (off B (8 * p.1))
        (s.mem.readW (S + BitVec.ofNat 64 p.2) 64)) t.mem ∧ Keep [.r11] t u
  | [], t, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Keep.refl _ _⟩
  | p :: ps, t, hp, hB, hS, hrd, hwr, ho => by
    obtain ⟨hj, hL, hsrc⟩ := hp p List.mem_cons_self
    rw [show restorePairs (p :: ps) = restorePair p.1 p.2 ++ restorePairs ps from rfl, WP.block_append_iff]
    refine WP.mono (restorePair_ok (h.congr hwr) hZ hB hS hj (by rw [hrd, hwr]; exact hL) (hsrc _ ho))
      fun u ⟨hm, hk⟩ => ?_
    refine WP.mono (restorePairs_ok h hZ ps u (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
      ((hk.gpr (by decide)).trans hB) ((hk.gpr (by decide)).trans hS)
      (hk.2.1.trans hrd) (hk.2.2.trans hwr) (by
        rw [hm]
        exact ho.store_hdr (by omega_arith) (by decide) _)) fun v ⟨hv, k⟩ => ?_
    refine ⟨?_, (hk.trans k).mono (by decide)⟩
    rw [hv, hm]
    rfl

def restoredMem (m : Mem) (B S : Addr) : Mem :=
  restoreSlots.foldl (fun m' p => m'.writeW (off B (8 * p.1))
    (m.readW (S + BitVec.ofNat 64 p.2) 64)) m

private theorem fold_word (B : Addr) (j : Nat) (hj : j < 32)
    (v : Nat × Nat → BitVec 64) : ∀ (ps : List (Nat × Nat)) (m : Mem),
    (∀ p ∈ ps, p.1 < 32) → (∀ p ∈ ps, p.1 ≠ j) →
    word (ps.foldl (fun m p => m.writeW (off B (8 * p.1)) (v p)) m) B (8 * j) = word m B (8 * j)
  | [], _, _, _ => rfl
  | p :: ps, m, hps, hne => by
    rw [List.foldl_cons, fold_word B j hj v ps _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    exact hdrStore_hdr m B (v p) (hps p List.mem_cons_self) hj (hne p List.mem_cons_self)

theorem restored_header (m : Mem) (B S : Addr) {j : Nat} (hj : j < 16 ∨ j = kFlag) :
    word (restoredMem m B S) B (8 * j) = word m B (8 * j) := by
  apply fold_word B j (by rcases hj with hj | rfl; omega_arith; decide)
  · simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      rcases hj with hj | rfl
      all_goals simp only [kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kE, kI, kElen, kUsed, kFlag, kPlen, VG.Impl.Bignum.sFn] at *; omega_arith

theorem restored_values (m : Mem) (B S : Addr) : ∀ p ∈ restoreSlots,
    word (restoredMem m B S) B (8 * p.1) = m.readW (S + BitVec.ofNat 64 p.2) 64 := by
  simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [restoredMem, restoreSlots, List.foldl_cons, List.foldl_nil]
    repeat first
      | rw [hdrStore_hdr _ _ _ (by decide) (by decide) (by decide)]
      | rw [word_writeW_self]

private theorem fold_byte (B x : Addr) (v : Nat × Nat → BitVec 64) :
    ∀ (ps : List (Nat × Nat)) (m : Mem), (∀ p ∈ ps, p.1 < 32) →
      (∀ p ∈ ps, ofs B x < 8 * p.1 ∨ 8 * p.1 + 8 ≤ ofs B x) →
      (ps.foldl (fun m p => m.writeW (off B (8 * p.1)) (v p)) m) x = m x
  | [], _, _, _ => rfl
  | p :: ps, m, hp, hx => by
    have hj := hp p List.mem_cons_self
    exact (fold_byte B x v ps _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (fun q hq => hx q (List.mem_cons_of_mem _ hq))).trans
      (writeW_outside m B (v p) (d := 8 * p.1) (by omega_arith) x (hx p List.mem_cons_self))

theorem restored_byte (m : Mem) (B S x : Addr)
    (hx : ∀ p ∈ restoreSlots, ofs B x < 8 * p.1 ∨ 8 * p.1 + 8 ≤ ofs B x) :
    restoredMem m B S x = m x := by
  apply fold_byte B x _ restoreSlots m ?_ hx
  simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem fold_outside (B : Addr) (v : Nat × Nat → BitVec 64) :
    ∀ (ps : List (Nat × Nat)) (m : Mem), (∀ p ∈ ps, p.1 < 32) →
      Outside B 0 256 m (ps.foldl (fun m p => m.writeW (off B (8 * p.1)) (v p)) m)
  | [], m, _ => Outside.refl _ _ _ _
  | p :: ps, m, hp => by
    have hj := hp p List.mem_cons_self
    exact ((writeW_outside m B (v p) (d := 8 * p.1) (by omega_arith)).mono
      (Nat.zero_le _) (by omega_arith)).trans
      (fold_outside B v ps _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem restored_outside (m : Mem) (B S : Addr) : Outside B 0 256 m (restoredMem m B S) := by
  apply fold_outside
  simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem outside_frame {B : Addr} {Z : Nat} {m m' : Mem} (h : Outside B 0 Z m m') :
    Frame [⟨B, Z⟩] m m' := by
  intro x hx
  apply h
  right
  have := hx ⟨B, Z⟩ (List.mem_singleton_self _)
  simp only [Region.Contains, ofs] at *
  omega_arith

theorem restored_stack (m : Mem) {B S : Addr} {Z d : Nat} (hZ : 256 ≤ Z)
    (hd : Region.Disjoint ⟨B, Z⟩ ⟨S, 112⟩) (hread : d + 8 ≤ 112) :
    (restoredMem m B S).readW (S + BitVec.ofNat 64 d) 64 = m.readW (S + BitVec.ofNat 64 d) 64 := by
  apply (outside_frame (restored_outside m B S)).readW (r := ⟨S, 112⟩)
  · exact Offset.contains_base S hread (by omega_arith)
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact (hd.sub_left (Region.sub_prefix hZ)).symm
  · decide

theorem restoreBookkeeping_ok {s : State} {B S : Addr} {Z : Nat}
    (h : Scr s B Z) (hZ : 256 ≤ Z) (hB : s.gpr .rdi = B) (hS : s.gpr .rsp = S)
    (hd : Region.Disjoint ⟨B, Z⟩ ⟨S, 112⟩)
    (hl : ∀ d, 8 ≤ d → d + 8 ≤ 112 → InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8) :
    WP isa (.block restoreBookkeeping) s fun t => t.mem = restoredMem s.mem B S ∧ Keep [.r11] s t := by
  apply restorePairs_ok h hZ restoreSlots s
  · simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      refine ⟨by decide, hl _ (by decide) (by decide), fun m' ho => ?_⟩
      apply (outside_frame ho).readW (r := ⟨S, 112⟩)
      · exact Offset.contains_base S (by decide) (by decide)
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact (hd.sub_left (Region.sub_prefix hZ)).symm
      · decide
  · exact hB
  · exact hS
  · rfl
  · rfl
  · exact Outside.refl _ _ _ _

end VG.Proof.MillerRabin.X86_64

end

/-! # The prepared round never changes its caller's saved stack words -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.RsaKeyGen.X86_64.Candidate

theorem core_ranges_fit {B : Addr} {Z w : Nat} (h : MrDims B Z w) :
    ∀ r ∈ coreRanges w, r.1 + r.2 ≤ Z := by
  intro r hr
  obtain hr | hr := List.mem_append.mp hr
  · have he := tabRanges_lt w r hr
    have hm := VG.Proof.Bignum.slot_mono w (by decide : aE ≤ aRm1)
    have hx := h.x
    omega_arith
  · exact Nat.le_trans (expRanges_low w r hr) h.z

theorem core_frame {B : Addr} {Z w : Nat} {m m' : Mem} (h : MrDims B Z w)
    (hf : Frm B (coreRanges w) m m') : Frame [⟨B, Z⟩] m m' := by
  intro x hx
  have hn := hx ⟨B, Z⟩ (List.mem_singleton_self _)
  have hz : Z ≤ ofs B x := by
    simp only [Region.Contains, ofs] at hn ⊢
    omega_arith
  exact hf x fun r hr => Or.inr (Nat.le_trans (core_ranges_fit h r hr) hz)

end VG.Proof.MillerRabin.X86_64

end

/-! # Restore preserved registers and return the round's secret Boolean -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.MillerRabin.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.MlKem.X86_64

private theorem mask_one (p : Bool) : mask p &&& 1 = BitVec.ofNat 64 p.toNat := by
  cases p <;> decide

theorem restoreAndReturn_ok {s : State} {B S : Addr} {Z w : Nat} {mi : BitVec 64} {p : Bool}
    (h : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hsp : s.gpr .rsp = S)
    (hp : VG.Proof.Bignum.word s.mem B (8 * kFlag) = mask p)
    (hl : ∀ d ∈ [72, 80, 88, 96, 104], InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8) :
    WP isa (.block restoreAndReturn) s fun t =>
      t.mem = s.mem ∧ t.gpr .rax = BitVec.ofNat 64 p.toNat ∧
      t.gpr .rbx = s.mem.readW (S + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (S + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (S + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (S + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (S + 72#64) 64 ∧ Keep [.rbx, .r12, .r13, .r14, .r15, .rax] s t := by
  have hf : InRegions (s.rd ++ s.wr) (off B (8 * kFlag)) 8 :=
    h.scr.ld (by have := hdr_lt_slot w 8 (show kFlag < 32 by decide); omega_arith)
  refine WP.mono (WP.keep (c := .block restoreAndReturn) [.rbx, .r12, .r13, .r14, .r15, .rax]
    (Q := fun t => t.mem = s.mem ∧ t.gpr .rax = BitVec.ofNat 64 p.toNat ∧
      t.gpr .rbx = s.mem.readW (S + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (S + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (S + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (S + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (S + 72#64) 64) ?_ rfl)
    fun t ⟨⟨hm, hr, hbx, h12, h13, h14, h15⟩, hk⟩ => ⟨hm, hr, hbx, h12, h13, h14, h15, hk⟩
  xrun [restoreAndReturn, State.ea, hsp, hdr, h.rdi, hdrOff, hf, hp, mask_one,
    show BitVec.ofInt 64 72 = 72#64 from rfl, show BitVec.ofInt 64 80 = 80#64 from rfl,
    show BitVec.ofInt 64 88 = 88#64 from rfl, show BitVec.ofInt 64 96 = 96#64 from rfl,
    show BitVec.ofInt 64 104 = 104#64 from rfl,
    hl 72 (by simp), hl 80 (by simp), hl 88 (by simp), hl 96 (by simp), hl 104 (by simp)]

theorem finish_ok {s : State} {B S : Addr} {Z w : Nat} {mi : BitVec 64} {p : Bool}
    (h : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hsp : s.gpr .rsp = S)
    (hp : VG.Proof.Bignum.word s.mem B (8 * kFlag) = mask p)
    (hd : Region.Disjoint ⟨B, Z⟩ ⟨S, 112⟩)
    (hl : ∀ d, 8 ≤ d → d + 8 ≤ 112 → InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8) :
    WP isa (.block finish) s fun t =>
      t.mem = restoredMem s.mem B S ∧ t.gpr .rax = BitVec.ofNat 64 p.toNat ∧
      t.gpr .rbx = s.mem.readW (S + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (S + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (S + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (S + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (S + 72#64) 64 ∧ Keep [.r11, .rbx, .r12, .r13, .r14, .r15, .rax] s t := by
  have h256 : 256 ≤ Z := by have := VG.Proof.Bignum.hdr_lt_slot w 8 (show 31 < 32 by decide); omega_arith
  unfold VG.Impl.MillerRabin.X86_64.finish
  rw [WP.block_append_iff]
  refine WP.mono (restoreBookkeeping_ok h.scr h256 h.rdi hsp hd hl) fun u ⟨hm, hk⟩ => ?_
  have hg : Good u B Z w mi := by
    refine ⟨h.scr.congr hk.2.2, (hk.gpr (by decide)).trans h.rdi, ?_, ?_, ?_⟩
    · rw [hm, restored_header _ _ _ (Or.inl (by decide))]; exact h.hdr.hw
    · rw [hm, restored_header _ _ _ (Or.inl (by decide))]; exact h.hdr.hminv
    · intro j hj
      rw [hm, restored_header _ _ _ (Or.inl (by unfold sArr; omega_arith))]
      exact h.hdr.harr j hj
  have hp' : VG.Proof.Bignum.word u.mem B (8 * kFlag) = mask p := by
    rw [hm, restored_header _ _ _ (Or.inr rfl)]
    exact hp
  refine WP.mono (restoreAndReturn_ok hg hZ ((hk.gpr (by decide)).trans hsp) hp' (fun d hd' => by
    rw [hk.2.1, hk.2.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl
    all_goals exact hl _ (by decide) (by decide))) fun t ⟨hm', hr, hbx, h12, h13, h14, h15, k⟩ => ?_
  refine ⟨hm'.trans hm, hr, ?_, ?_, ?_, ?_, ?_, (hk.trans k).mono (by decide)⟩
  all_goals
    first
      | (rw [hbx, hm]; exact restored_stack s.mem h256 hd (by decide))
      | (rw [h12, hm]; exact restored_stack s.mem h256 hd (by decide))
      | (rw [h13, hm]; exact restored_stack s.mem h256 hd (by decide))
      | (rw [h14, hm]; exact restored_stack s.mem h256 hd (by decide))
      | (rw [h15, hm]; exact restored_stack s.mem h256 hd (by decide))

end VG.Proof.MillerRabin.X86_64

end

/-! # Correctness of the round body within its saved frame -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64

private theorem xm_fits {B : Addr} {Z w : Nat} (h : MrDims B Z w) : slot w aXm + 8 * w ≤ Z := by
  have hz := h.z
  have := slot_le (w := w) (show aXm < 8 by decide)
  omega_arith

private theorem exponent_fits {s : State} {B : Addr} {Z w c bm : Nat} {mi : BitVec 64}
    (h : MrCtx s B Z w mi c bm) : mrE c < 16 ^ (16 * w) := by
  change mrE c < (2 ^ 4) ^ (16 * w)
  rw [← Nat.pow_mul, show 4 * (16 * w) = 64 * w by omega_arith]
  have hc : c < 2 ^ (64 * w) := h.n ▸ wv_lt s.mem B (slot w aN) w
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc)

theorem body_ok (M : Mont) {s : State} {B S : Addr} {Z w c bm b : Nat} {mi : BitVec 64}
    (hc : MrCtx s B Z w mi c bm) (h : MrDims B Z w) (he : ECtx s.mem B w c)
    (hodd : c % 2 = 1) (h3 : 3 ≤ c)
    (hX : wv s.mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c)
    (hsp : s.gpr .rsp = S) (hd : Region.Disjoint ⟨B, Z⟩ ⟨S, 112⟩)
    (hl : ∀ d, 8 ≤ d → d + 8 ≤ 112 → InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8) :
    WP isa (VG.Impl.MillerRabin.X86_64.body M.mm) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Proof.MillerRabin.Round.round c b).toNat ∧
      t.gpr .rbx = s.mem.readW (S + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (S + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (S + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (S + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (S + 72#64) 64 ∧ Keep mmRegs s t ∧
      Frame [⟨B, Z⟩] s.mem t.mem ∧
      ∃ u : State, t.mem = restoredMem u.mem B S ∧ Frame [⟨B, Z⟩] s.mem u.mem ∧
        Frm B (coreRanges w) (normalizedMem s.mem B w) u.mem := by
  have h256 : 256 ≤ Z := by have := hdr_lt_slot w 8 (show 31 < 32 by decide); have := h.z; omega_arith
  have hn := hc.good.scr.nowrap
  unfold VG.Impl.MillerRabin.X86_64.body
  refine WP.seq (WP.mono (normalize_ok hc.good h.z) fun u ⟨hm, hk⟩ => ?_)
  obtain ⟨hu, hEu⟩ := normalized_ctx hc h he hm hk
  have hf0 : Frame [⟨B, Z⟩] s.mem u.mem := by
    rw [hm]
    exact outside_frame ((normalized_outside s.mem B w).mono (Nat.zero_le _) (by omega_arith))
  have hXu : wv u.mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c := by
    rw [hm, (normalized_outside s.mem B w).wv (Or.inr (by simp only [slot, hdrBytes]; omega_arith))
      (by have := xm_fits h; omega_arith)]
    exact hX
  refine WP.seq (WP.mono (core_ok M h hu hEu hodd h3 (exponent_fits hu) hXu)
    fun v ⟨hv, hEv, hp, hf, kv⟩ => ?_)
  have ksv := hk.trans kv
  have hfv : Frame [⟨B, Z⟩] s.mem v.mem := hf0.trans (core_frame h hf)
  refine WP.mono (finish_ok hv.good h.z ((ksv.gpr (by decide)).trans hsp) hp hd (fun d h8 h112 => by
    rw [ksv.2.1, ksv.2.2]
    exact hl d h8 h112)) fun t ⟨mt, hr, hbx, h12, h13, h14, h15, kt⟩ => ?_
  have hstack : ∀ d, d + 8 ≤ 112 → v.mem.readW (S + BitVec.ofNat 64 d) 64 = s.mem.readW (S + BitVec.ofNat 64 d) 64 := by
    intro d hread
    apply hfv.readW (r := ⟨S, 112⟩)
    · exact Offset.contains_base S hread (by omega_arith)
    · intro r hr'
      simp only [List.mem_singleton] at hr'
      subst hr'
      exact hd.symm
    · decide
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, (ksv.trans kt).mono (by decide), ?_, v, mt, hfv, ?_⟩
  · exact hbx.trans (hstack 104 (by decide))
  · exact h12.trans (hstack 96 (by decide))
  · exact h13.trans (hstack 88 (by decide))
  · exact h14.trans (hstack 80 (by decide))
  · exact h15.trans (hstack 72 (by decide))
  · rw [mt]
    exact hfv.trans (outside_frame ((restored_outside v.mem B S).mono (Nat.zero_le _) (by omega_arith)))
  · rw [← hm]
    exact hf

end VG.Proof.MillerRabin.X86_64

end

/-! # Leave the two fixed frames -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64

def exited (s : State) : State := popped .r11 13 (popped .rbp 1 s)

theorem exited_mem (s : State) : (exited s).mem = s.mem := by simp only [exited, popped_mem]

theorem exited_rsp (s : State) : (exited s).gpr .rsp = s.gpr .rsp + 112#64 := by
  simp only [exited, popped_rsp]
  bv_omega

theorem exited_gpr (s : State) {r : Reg} (hsp : r ≠ .rsp) (hbp : r ≠ .rbp) (h11 : r ≠ .r11) :
    (exited s).gpr r = s.gpr r :=
  (popped_gpr _ _ _ hsp h11).trans (popped_gpr _ _ _ hsp hbp)

theorem exited_rbp (s : State) : (exited s).gpr .rbp = s.mem.readW (s.gpr .rsp) 64 := by
  unfold exited
  rw [popped_gpr _ _ _ (by decide : Reg.rbp ≠ Reg.rsp) (by decide : Reg.rbp ≠ Reg.r11), popped_rbp]

end VG.Proof.MillerRabin.X86_64

end

/-!
# Constant time of the round with Montgomery calls

The round's body `code` calls the Montgomery multiplication where
`body M.mm` runs it inline (`code.inline = body M.mm`). Within the frames,
the body's run exists (`body_ok`) and keeps every buffer off the calls'
return address (`FramePreC`), so `RelCT.of_inline` gives `code` the
leakage of `body M.mm` (`body_ct`).
-/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Impl.MillerRabin.X86_64 VG.Proof.Bignum.X86_64

/-- `WP.of_inline` for code whose calls nest `d` deep. -/
theorem wp_of_inlineAll {c : Prog isa} {d : Nat} (hc : c.InlineOkN d = true) (hD : 8 * d < 2 ^ 64) {s : State}
    (hs : Clear (holeN (s.gpr .rsp) d) s) {Q : State → Prop} (h : WP isa c.inlineAll s Q) :
    WP isa c s fun s' => ∃ b hv u, s' = b.patch (holeN (s.gpr .rsp) d) hv u ∧ b.gpr .rsp = s.gpr .rsp ∧ Q b := by
  obtain ⟨t, b, he, hq⟩ := h
  obtain ⟨hv, u, ta, ha, hr, _⟩ := Exec.of_inlineAll hc hD he hs
  exact ⟨ta, _, ha, b, hv, u, rfl, hr, hq⟩

/-- `RelCT.of_inline` for code whose calls nest `d` deep. -/
theorem relCT_of_inlineAll {c : Prog isa} {d : Nat} (hc : c.InlineOkN d = true) (hD : 8 * d < 2 ^ 64)
    {P : State → State → Prop}
    (hrun : ∀ s₁ s₂, P s₁ s₂ → (∃ t s', Exec isa c.inlineAll s₁ t s') ∧ ∃ t s', Exec isa c.inlineAll s₂ t s')
    (hclear : ∀ s₁ s₂, P s₁ s₂ → Clear (holeN (s₁.gpr .rsp) d) s₁ ∧ Clear (holeN (s₂.gpr .rsp) d) s₂)
    (hrsp : ∀ s₁ s₂, P s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp)
    (hct : RelCT isa P c.inlineAll fun _ _ => True) : RelCT isa P c fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨⟨tb₁, b₁, f₁⟩, ⟨tb₂, b₂, f₂⟩⟩ := hrun s₁ s₂ hp
  obtain ⟨c₁, c₂⟩ := hclear s₁ s₂ hp
  obtain ⟨_, _, ta₁, a₁, _, l₁⟩ := Exec.of_inlineAll hc hD f₁ c₁
  obtain ⟨_, _, ta₂, a₂, _, l₂⟩ := Exec.of_inlineAll hc hD f₂ c₂
  obtain ⟨rfl, -⟩ := Exec.det e₁ a₁
  obtain ⟨rfl, -⟩ := Exec.det e₂ a₂
  have ht := (hct s₁ s₂ tb₁ tb₂ b₁ b₂ hp f₁ f₂).1
  subst ht
  rw [hrsp s₁ s₂ hp] at l₁
  exact ⟨l₁.unique (l₂.congr (fun _ h => absurd h List.not_mem_nil) hc), trivial⟩

private theorem framec_sp {s t : State} (h : Two FramePreC s t) : s.gpr .rsp = t.gpr .rsp := by
  obtain ⟨p, hs, ht⟩ := h
  have h1 := hs.1.1.1
  have h2 := ht.1.1.1
  rw [entered_rsp] at h1 h2
  bv_omega

private theorem framec_run (M : Mont) {code : Prog isa}
    (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm) {p : BodyPub} {s : State} (h : FramePreC p s) :
    ∃ t s', Exec isa code.inlineAll (entered s) t s' := by
  obtain ⟨⟨⟨hsp, _, hdim, mi, c, bm, b, hc, he, ho, h3, hx⟩, _⟩, hd, _⟩ := h
  rw [hcode]
  obtain ⟨t, s', he', _⟩ := body_ok M hc hdim he ho h3 hx hsp hd fun d hlo hhi => by
    rw [← hsp]
    exact entered_load s hlo hhi
  exact ⟨t, s', he'⟩

private theorem framec_clear {p : BodyPub} {s : State} (h : FramePreC p s) :
    Clear (holeN ((entered s).gpr .rsp) 2) (entered s) := by
  rw [h.1.1.1]
  exact h.2.2

theorem frames_call_ct (M : Mont) {code : Prog isa} (hi : code.InlineOkN 2 = true)
    (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm) :
    RelCT isa (Two FramePreC)
      (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13)) fun _ _ => True := by
  apply RelCT.frame (fun _ _ h => framec_sp h)
  apply RelCT.frame (fun a b h => by
    obtain ⟨s, t, hp, rfl, rfl⟩ := h
    rw [pushed_rsp, pushed_rsp, framec_sp hp])
  refine relCT_of_inlineAll hi (by decide) ?_ ?_ ?_ ?_
  · rintro a b ⟨u, v, ⟨s, t, ⟨p, hs, ht⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨framec_run M hcode hs, framec_run M hcode ht⟩
  · rintro a b ⟨u, v, ⟨s, t, ⟨p, hs, ht⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨framec_clear hs, framec_clear ht⟩
  · rintro a b ⟨u, v, ⟨s, t, ⟨p, hs, ht⟩, rfl, rfl⟩, rfl, rfl⟩
    exact hs.1.1.1.trans ht.1.1.1.symm
  · rw [hcode]
    refine (body_ct M).mono ?_ (fun _ _ h => h)
    rintro a b ⟨u, v, ⟨s, t, ⟨p, hs, ht⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨p, hs.1, ht.1⟩

private def RoundState (p : BodyPub) (s : State) : Prop :=
  roundPre s ∧ inputPub s = p

private theorem inputPub_eq {s t : State} (hp : roundPub s t) : inputPub s = inputPub t := by
  obtain ⟨hsp, hdi, hsi, hw⟩ := hp
  unfold inputPub
  congr 1
  · rw [hsi]
  · rw [hsp, hdi, hsi]
  · rw [hsp]

/-- The round, with the body `code`, is constant time. -/
theorem round_call_ct (M : Mont) {code : Prog isa} (hi : code.InlineOkN 2 = true)
    (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm) :
    ConstantTime isa roundPre roundPub
      (.seq (.block stage) (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13))) := by
  have hrel : RelCT isa (Two RoundState)
      (.seq (.block stage) (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13)))
      fun _ _ => True := by
    refine RelCT.seq (two_post (Ψ := FramePreC) ?_ ?_) (frames_call_ct M hi hcode)
    · refine stage_ct.mono ?_ (fun _ _ h => h)
      rintro s t ⟨p, hs, ht⟩
      refine ⟨p.B, ?_, ?_⟩
      · exact congrArg BodyPub.B hs.2
      · exact congrArg BodyPub.B ht.2
    · intro p s h
      rw [← h.2]
      exact stage_frame_call_ok h.1
  apply RelCT.constantTime
  refine hrel.mono ?_ (fun _ _ h => h)
  rintro s t ⟨hs, ht, hp⟩
  exact ⟨inputPub s, ⟨hs, rfl⟩, ht, (inputPub_eq hp).symm⟩

end VG.Proof.MillerRabin.X86_64

end

/-! ### `MillerRabin.X86_64.StackBookkeeping`, which only this module used -/

section

/-! # The saved bookkeeping corresponds to the caller's original header -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Impl.MillerRabin.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate

theorem entered_bookkeeping {s t : State} {B : Addr} (h : Staged B s t)
    (hn : 120 ≤ (t.gpr .rsp).toNat) : ∀ p ∈ restoreSlots,
    (entered t).mem.readW ((entered t).gpr .rsp + BitVec.ofNat 64 p.2) 64 = word s.mem B (8 * p.1) := by
  simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · have ha : (entered t).gpr .rsp + 64#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (5 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[5] = t.gpr .rsi := rfl
    exact (entered_saved t hn (j := 5) (by decide +kernel)).trans
      (hg.trans (h (kOut, Reg.rsi) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 56#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (6 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[6] = t.gpr .rdx := rfl
    exact (entered_saved t hn (j := 6) (by decide +kernel)).trans
      (hg.trans (h (kLen, Reg.rdx) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 48#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (7 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[7] = t.gpr .rcx := rfl
    exact (entered_saved t hn (j := 7) (by decide +kernel)).trans
      (hg.trans (h (kUsedP, Reg.rcx) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 40#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (8 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[8] = t.gpr .r8 := rfl
    exact (entered_saved t hn (j := 8) (by decide +kernel)).trans
      (hg.trans (h (kRand, Reg.r8) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 32#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (9 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[9] = t.gpr .r9 := rfl
    exact (entered_saved t hn (j := 9) (by decide +kernel)).trans
      (hg.trans (h (kRandLen, Reg.r9) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 24#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (10 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[10] = t.gpr .rax := rfl
    exact (entered_saved t hn (j := 10) (by decide +kernel)).trans
      (hg.trans (h (kChecks, Reg.rax) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 16#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (11 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[11] = t.gpr .r10 := rfl
    exact (entered_saved t hn (j := 11) (by decide +kernel)).trans
      (hg.trans (h (kI, Reg.r10) (by simp [bookkeeping])))
  · have ha : (entered t).gpr .rsp + 8#64 = t.gpr .rsp - BitVec.ofNat 64 (8 * (12 + 1)) := by
      rw [entered_rsp]
      bv_omega
    rw [ha]
    have hg : t.gpr saved[12] = t.gpr .r11 := rfl
    exact (entered_saved t hn (j := 12) (by decide +kernel)).trans
      (hg.trans (h (kUsed, Reg.r11) (by simp [bookkeeping])))

end VG.Proof.MillerRabin.X86_64

end

end

/-! # Saved words agree with the workspace after entering the round -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Impl.MillerRabin.X86_64

theorem entered_saved_headers {s t : State} {B : Addr} {Z : Nat}
    (h : Staged B s t) (hm : t.mem = s.mem)
    (hs : 120 ≤ (t.gpr .rsp).toNat) (hn : B.toNat + Z ≤ 2 ^ 64) (hz : 256 ≤ Z)
    (hd : Region.Disjoint ⟨t.gpr .rsp - 112#64, 112⟩ ⟨B, Z⟩) :
    ∀ p ∈ restoreSlots, (entered t).mem.readW
      ((entered t).gpr .rsp + BitVec.ofNat 64 p.2) 64 = word (entered t).mem B (8 * p.1) := by
  intro p hp
  have hj : p.1 < 32 := by
    simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [entered_word hs hn hd (by omega_arith), hm]
  exact entered_bookkeeping h hs p hp

end VG.Proof.MillerRabin.X86_64

end

/-! # The shared round preserves the prepared modulus and exponent -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.Impl.Bignum VG.Proof.Bignum VG.Proof.RsaKeyGen.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate VG.Impl.Bignum.Public
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public

theorem core_keeps {B : Addr} {n w : Nat} {m m' : Mem}
    (hn : 8 * n ≤ 2 ^ 64) (hf : Frm B (coreRanges w) m m') :
    Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w m m' := by
  intro i hi hh ha ht
  have h22h := hh 22 (by simp [Proof.MillerRabin.Round.extended])
  have h26h := hh 26 (by simp [Proof.MillerRabin.Round.extended])
  have h27h := hh 27 (by simp [Proof.MillerRabin.Round.extended])
  have h28h := hh 28 (by simp [Proof.MillerRabin.Round.extended])
  have h31h := hh 31 (by simp [Proof.MillerRabin.Round.extended])
  have h2a := ha 2 (by simp [Proof.MillerRabin.Round.extended])
  have h3a := ha 3 (by simp [Proof.MillerRabin.Round.extended])
  have h5a := ha 5 (by simp [Proof.MillerRabin.Round.extended])
  have h6a := ha 6 (by simp [Proof.MillerRabin.Round.extended])
  have h9a := ha 9 (by simp [Proof.MillerRabin.Round.extended])
  apply hf
  simp only [ofs, Mem.sub_ofNat_toNat B (by omega_using [hn, hi, ht, h22h, h26h, h27h, h28h, h31h, h2a, h3a, h5a, h6a, h9a] : i < 2 ^ 64)]
  intro r hr
  simp only [coreRanges, tabRanges, VG.Proof.RsaKeyGen.X86_64.expRanges, winRanges, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl)
  all_goals
    simp only [Proof.MillerRabin.Round.extended, Proof.Rsa.Mont.arrAt, Proof.Rsa.Mont.hdrBytes] at ht
    simp only [Proof.Rsa.Mont.arrAt, Proof.Rsa.Mont.hdrBytes] at h2a h3a h5a h6a h9a
    simp only [slot, hdrBytes, tabBytes, aAcc, aTmp, aY, aXm, kG, kFlag, kPlen,
      kV, kT0, kBits, kT2, kWords, kT1, sFn]
    omega_arith

end VG.Proof.MillerRabin.X86_64

end

/-! ### `MillerRabin.X86_64.NormalizeByte`, which only this module used -/

section

/-! # Only bookkeeping bytes change during normalization -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.Proof.Bignum VG.Impl.Bignum
open VG.Impl.MillerRabin.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate

theorem normalized_byte (m : Mem) (B x : Addr) (w : Nat)
    (hx : ∀ j ∈ bookkeeping.map (·.1), ofs B x < 8 * j ∨ 8 * j + 8 ≤ ofs B x) :
    normalizedMem m B w x = m x := by
  have hk : ∀ j ∈ bookkeeping.map (·.1), j < 32 := by
    simp only [bookkeeping, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  have h : ∀ j ∈ bookkeeping.map (·.1), ∀ (m' : Mem) (v : BitVec 64),
      (m'.writeW (off B (8 * j)) v) x = m' x := fun j hj m' v =>
    writeW_outside m' B v (by have := hk j hj; omega_arith) x (hx j hj)
  simp only [normalizedMem, zeroWords, List.foldl_cons, List.foldl_nil]
  rw [h kI (by simp [bookkeeping]), h kChecks (by simp [bookkeeping]), h kRandLen (by simp [bookkeeping]),
    h kRand (by simp [bookkeeping]), h kUsedP (by simp [bookkeeping]), h kOut (by simp [bookkeeping]),
    h kUsed (by simp [bookkeeping]), h kLen (by simp [bookkeeping])]

end VG.Proof.MillerRabin.X86_64

end

end

/-! # Restore bookkeeping without changing the reusable round contract -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.Proof.Bignum VG.Impl.MillerRabin.X86_64

private theorem slot_keys : restoreSlots.map (·.1) = bookkeeping.map (·.1) := rfl

theorem restored_core_keeps {B S : Addr} {n w : Nat} {m m' : Mem}
    (hn : 8 * n ≤ 2 ^ 64) (hf : Frm B (coreRanges w) (normalizedMem m B w) m')
    (hs : ∀ p ∈ restoreSlots, m'.readW (S + BitVec.ofNat 64 p.2) 64 = word m B (8 * p.1)) :
    Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w m (restoredMem m' B S) := by
  classical
  intro i hi hh ha ht
  by_cases hb : ∃ p ∈ restoreSlots, 8 * p.1 ≤ i ∧ i < 8 * p.1 + 8
  · obtain ⟨p, hp, hlo, hhi⟩ := hb
    have hw : word (restoredMem m' B S) B (8 * p.1) = word m B (8 * p.1) :=
      (restored_values m' B S p hp).trans (hs p hp)
    have hbyte := VG.Proof.RsaKeyGen.X86_64.word_bytes hw (j := i - 8 * p.1) (by omega_arith)
    rw [off, Offset.add_ofNat_add_ofNat, show 8 * p.1 + (i - 8 * p.1) = i by omega_arith] at hbyte
    exact hbyte
  · have hslots : ∀ p ∈ restoreSlots, i < 8 * p.1 ∨ 8 * p.1 + 8 ≤ i := by
      intro p hp
      by_cases hlo : i < 8 * p.1
      · exact Or.inl hlo
      · right
        by_contra hhi
        exact hb ⟨p, hp, by omega_arith, by omega_arith⟩
    have ho : ∀ p ∈ restoreSlots, ofs B (B + BitVec.ofNat 64 i) < 8 * p.1 ∨ 8 * p.1 + 8 ≤ ofs B (B + BitVec.ofNat 64 i) := by
      simpa only [ofs, Mem.sub_ofNat_toNat B (by omega_arith : i < 2 ^ 64)] using hslots
    rw [restored_byte m' B S _ ho, core_keeps hn hf i hi hh ha ht]
    apply normalized_byte
    intro j hj
    rw [← slot_keys] at hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact ho p hp

end VG.Proof.MillerRabin.X86_64

end

/-! # The saved round body preserves the reusable caller's workspace -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64

theorem body_keeps_ok (M : Mont) {s : State} {B S : Addr} {n w c bm b : Nat} {mi : BitVec 64}
    (hc : MrCtx s B (8 * n) w mi c bm) (h : MrDims B (8 * n) w)
    (he : ECtx s.mem B w c) (hodd : c % 2 = 1) (h3 : 3 ≤ c)
    (hX : wv s.mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c)
    (hsp : s.gpr .rsp = S) (hd : Region.Disjoint ⟨B, 8 * n⟩ ⟨S, 112⟩)
    (hl : ∀ d, 8 ≤ d → d + 8 ≤ 112 → InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 d) 8)
    (hs : ∀ p ∈ restoreSlots, s.mem.readW (S + BitVec.ofNat 64 p.2) 64 = word s.mem B (8 * p.1)) :
    WP isa (VG.Impl.MillerRabin.X86_64.body M.mm) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Proof.MillerRabin.Round.round c b).toNat ∧
      t.gpr .rbx = s.mem.readW (S + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (S + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (S + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (S + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (S + 72#64) 64 ∧ Keep mmRegs s t ∧
      Frame [⟨B, 8 * n⟩] s.mem t.mem ∧
      Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w s.mem t.mem := by
  refine WP.mono (body_ok M hc h he hodd h3 hX hsp hd hl) ?_
  rintro t ⟨hr, hbx, h12, h13, h14, h15, hk, hf, u, hm, hu, hcore⟩
  refine ⟨hr, hbx, h12, h13, h14, h15, hk, hf, ?_⟩
  rw [hm]
  apply restored_core_keeps (by have := hc.good.scr.nowrap; omega_arith) hcore
  intro p hp
  have hb : p.2 + 8 ≤ 112 := by
    simp only [restoreSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine Eq.trans ?_ (hs p hp)
  apply hu.readW (r := ⟨S, 112⟩)
  · exact Offset.contains_base S hb (by omega_arith)
  · intro r hr'
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hd.symm
  · decide

end VG.Proof.MillerRabin.X86_64

end

/-! # Lift the saved arithmetic body to actual Montgomery calls -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen.X86_64 VG.Proof.MlKem.X86_64

theorem call_body_ok {code : Prog isa} {s : State} {B : Addr} {n w c b : Nat}
    (hi : code.InlineOkN 2 = true) (hc : Clear (holeN (s.gpr .rsp) 2) s)
    (hd : Region.Disjoint ⟨B, 8 * n⟩ (holeN (s.gpr .rsp) 2)) (hn : 8 * n ≤ 2 ^ 64)
    (h : WP isa code.inlineAll s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Proof.MillerRabin.Round.round c b).toNat ∧
      t.gpr .rbx = s.mem.readW (s.gpr .rsp + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (s.gpr .rsp + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (s.gpr .rsp + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (s.gpr .rsp + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (s.gpr .rsp + 72#64) 64 ∧ Keep mmRegs s t ∧
      Frame [⟨B, 8 * n⟩] s.mem t.mem ∧
      Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w s.mem t.mem) :
    WP isa code s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Proof.MillerRabin.Round.round c b).toNat ∧
      t.gpr .rbx = s.mem.readW (s.gpr .rsp + 104#64) 64 ∧
      t.gpr .r12 = s.mem.readW (s.gpr .rsp + 96#64) 64 ∧
      t.gpr .r13 = s.mem.readW (s.gpr .rsp + 88#64) 64 ∧
      t.gpr .r14 = s.mem.readW (s.gpr .rsp + 80#64) 64 ∧
      t.gpr .r15 = s.mem.readW (s.gpr .rsp + 72#64) 64 ∧ Keep mmRegs s t ∧
      Frame [holeN (s.gpr .rsp) 2, ⟨B, 8 * n⟩] s.mem t.mem ∧
      Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w s.mem t.mem := by
  refine WP.mono (wp_of_inlineAll hi (by decide) hc h) ?_
  rintro t ⟨u, hv, unk, rfl, _, hr, hbx, h12, h13, h14, h15, hk, hf, hp⟩
  refine ⟨hr, hbx, h12, h13, h14, h15, ?_, ?_, ?_⟩
  · exact ⟨hk.1, hk.2.1, hk.2.2⟩
  · intro x hx
    refine (State.patch_mem (hx _ (by simp))).trans (hf x ?_)
    intro r hr'
    exact hx r (by simp only [List.mem_singleton] at hr'; subst hr'; simp)
  · intro i hi' hh ha ht
    have hx : ¬ (holeN (s.gpr .rsp) 2).Contains (B + BitVec.ofNat 64 i) 1 := by
      apply hd _ (Offset.contains_base B (by omega_arith) (by omega_arith))
    exact (State.patch_mem hx).trans (hp i hi' hh ha ht)

end VG.Proof.MillerRabin.X86_64

end

/-! # All six saved registers and the stack pointer return to their caller -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Impl.MillerRabin.X86_64

theorem exited_registers {s t : State} {writes : List Region}
    (hs : 120 ≤ (s.gpr .rsp).toNat)
    (hd : ∀ r ∈ writes, Region.Disjoint ⟨s.gpr .rsp - 112#64, 112⟩ r)
    (hf : Frame writes (entered s).mem t.mem)
    (hsp : t.gpr .rsp = (entered s).gpr .rsp)
    (hbx : t.gpr .rbx = (entered s).mem.readW ((entered s).gpr .rsp + 104#64) 64)
    (h12 : t.gpr .r12 = (entered s).mem.readW ((entered s).gpr .rsp + 96#64) 64)
    (h13 : t.gpr .r13 = (entered s).mem.readW ((entered s).gpr .rsp + 88#64) 64)
    (h14 : t.gpr .r14 = (entered s).mem.readW ((entered s).gpr .rsp + 80#64) 64)
    (h15 : t.gpr .r15 = (entered s).mem.readW ((entered s).gpr .rsp + 72#64) 64) :
    ∀ r ∈ calleeSaved, (exited t).gpr r = s.gpr r := by
  have hbp : t.mem.readW (t.gpr .rsp) 64 = s.gpr .rbp := by
    rw [hsp, entered_rsp]
    refine Eq.trans ?_ (entered_rbp s hs)
    apply hf.readW (r := ⟨s.gpr .rsp - 112#64, 112⟩)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        Offset.contains_base (s.gpr .rsp - 112#64) (d := 0) (n := 8) (k := 112) (by decide) (by decide)
    · exact hd
    · decide
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · rw [exited_gpr _ (by decide) (by decide) (by decide), hbx]
    exact entered_saved_at s hs (j := 0) (by decide +kernel)
  · exact (exited_rbp t).trans hbp
  · rw [exited_rsp, hsp, entered_rsp]
    bv_omega
  · rw [exited_gpr _ (by decide) (by decide) (by decide), h12]
    exact entered_saved_at s hs (j := 1) (by decide +kernel)
  · rw [exited_gpr _ (by decide) (by decide) (by decide), h13]
    exact entered_saved_at s hs (j := 2) (by decide +kernel)
  · rw [exited_gpr _ (by decide) (by decide) (by decide), h14]
    exact entered_saved_at s hs (j := 3) (by decide +kernel)
  · rw [exited_gpr _ (by decide) (by decide) (by decide), h15]
    exact entered_saved_at s hs (j := 4) (by decide +kernel)

end VG.Proof.MillerRabin.X86_64

end

/-! # Compose the round's two saved frames -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Impl.MillerRabin.X86_64

/-- The round's two frames, of which the postcondition may rely on nothing
their bytes hold once released, nor on the unknowns: it holds whatever
memory `m` that differs from the body's only in the 112 bytes below `rsp`
the frames take, and whatever unknowns `u`, the state then has. -/
theorem round_frames {s : State} {body : Prog isa} {Q : State → Prop}
    (hs : 120 ≤ (s.gpr .rsp).toNat)
    (hb : WP isa body (entered s) fun t =>
      t.gpr .rsp = (entered s).gpr .rsp ∧ t.wr = (entered s).wr ∧ ∀ m u,
        Frame [⟨(entered s).gpr .rsp, 112⟩] t.mem m → Q { exited t with mem := m, unknowns := u }) :
    WP isa (.frame (.push saved) (.frame (.push [.rbp]) body (.pop .rbp 1))
      (.pop .r11 13)) s Q := by
  have hn : saved.length = 13 := by decide +kernel
  have h104 : 8 * saved.length ≤ (s.gpr .rsp).toNat := by rw [hn]; omega_arith
  have hi : 8 * ([Reg.rbp] : List Reg).length ≤ ((pushed saved s).gpr .rsp).toNat := by
    rw [pushed_rsp, hn, toNat_sub_ofNat (by omega_arith : 8 * 13 ≤ (s.gpr .rsp).toNat)]
    simp only [List.length_cons, List.length_nil]
    omega_arith
  have hE : (pushed saved s).gpr .rsp - BitVec.ofNat 64 (8 * ([Reg.rbp] : List Reg).length) =
      (entered s).gpr .rsp := (pushed_rsp _ _).symm
  have hES : (entered s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 112 := entered_rsp s
  apply WP.frame (by decide +kernel) (by decide +kernel) (by decide) h104
  apply WP.frame (by decide) (by decide) (by decide) hi
  refine WP.mono hb ?_
  rintro t ⟨hsp, hw, hq⟩
  refine ⟨hsp, hw, fun m₁ u₁ f₁ => ⟨?_, ?_, fun m u f => ?_⟩⟩
  · dsimp only
    rw [popped_rsp, hsp, entered_rsp, pushed_rsp, hn]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
    bv_omega
  · dsimp only
    rw [popped_wr, hw]
    rfl
  · -- The outer pop reads its own frame, which the inner frame's loss leaves
    -- alone, and both frames are in the 112 bytes below `rsp`.
    rw [hE] at f₁
    have hP : (popped .rbp ([Reg.rbp] : List Reg).length t).gpr .rsp = (entered s).gpr .rsp + 8 := by
      rw [popped_rsp, hsp]; rfl
    have hr : ∀ i < saved.length,
        m₁.readW ((popped .rbp ([Reg.rbp] : List Reg).length t).gpr .rsp + BitVec.ofNat 64 (8 * i)) 64 =
          (popped .rbp ([Reg.rbp] : List Reg).length t).mem.readW
            ((popped .rbp ([Reg.rbp] : List Reg).length t).gpr .rsp + BitVec.ofNat 64 (8 * i)) 64 := by
      intro i hi'
      rw [hn] at hi'
      rw [popped_mem, hP, show (entered s).gpr .rsp + 8 + BitVec.ofNat 64 (8 * i) =
        (entered s).gpr .rsp + BitVec.ofNat 64 (8 + 8 * i) by
          rw [BitVec.add_assoc]; refine congrArg (HAdd.hAdd ((entered s).gpr .rsp)) ?_; bv_omega_arith]
      exact f₁.readW (Region.contains_self _ _) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base _ (by simp only [List.length_singleton]; omega_arith)
          (by omega_arith)) (by decide)
    rw [popped_withMem hr]
    have fm : Frame [⟨(entered s).gpr .rsp, 112⟩] t.mem m := by
      refine (f₁.sub fun r hr => ?_).trans (f.sub fun r hr => ?_)
      · rw [List.mem_singleton.mp hr]
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hES]; exact Offset.sub_below _ (Nat.le_refl _) (by simp only [List.length_singleton]; omega_arith)
      · rw [List.mem_singleton.mp hr]
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hES, hn]; exact Offset.sub_below _ (by omega_arith) (by omega_arith)
    simpa only [hn, exited, List.length_cons, List.length_nil, Nat.reduceAdd] using hq m u fm

end VG.Proof.MillerRabin.X86_64

end

/-! # Actual Montgomery calls within the saved round frames -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64

theorem framed_call_ok (M : Mont) {code : Prog isa} {s : State} {B : Addr}
    {n w c bm b : Nat} {mi : BitVec 64}
    (hi : code.InlineOkN 2 = true) (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm)
    (hclear : Clear (holeN ((entered s).gpr .rsp) 2) (entered s))
    (hhole : Region.Disjoint ⟨B, 8 * n⟩ (holeN ((entered s).gpr .rsp) 2))
    (hs : 128 ≤ (s.gpr .rsp).toNat)
    (hc : MrCtx (entered s) B (8 * n) w mi c bm) (h : MrDims B (8 * n) w)
    (he : ECtx (entered s).mem B w c) (hodd : c % 2 = 1) (h3 : 3 ≤ c)
    (hX : wv (entered s).mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c)
    (hd : Region.Disjoint ⟨B, 8 * n⟩ ⟨s.gpr .rsp - 112#64, 112⟩)
    (hv : ∀ p ∈ restoreSlots, (entered s).mem.readW
      ((entered s).gpr .rsp + BitVec.ofNat 64 p.2) 64 = word (entered s).mem B (8 * p.1)) :
    WP isa (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1))
      (.pop .r11 13)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Proof.MillerRabin.Round.round c b).toNat ∧
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧
      Proof.MillerRabin.Round.Keeps Proof.MillerRabin.Round.extended B n w s.mem t.mem ∧
      Frame [⟨s.gpr .rsp - 128#64, 128⟩, ⟨B, 8 * n⟩] s.mem t.mem := by
  have hs120 : 120 ≤ (s.gpr .rsp).toNat := by omega_arith
  apply round_frames hs120
  have hd' : Region.Disjoint ⟨B, 8 * n⟩ ⟨(entered s).gpr .rsp, 112⟩ := by
    rw [entered_rsp]
    exact hd
  have hb := body_keeps_ok M hc h he hodd h3 hX rfl hd'
    (fun _ hlo hhi => entered_load s hlo hhi) hv
  rw [← hcode] at hb
  refine WP.mono (call_body_ok hi hclear hhole
    (by have := hc.good.scr.nowrap; omega_arith) hb) ?_
  rintro t ⟨hr, hbx, h12, h13, h14, h15, hk, hf, hp⟩
  have hsp : t.gpr .rsp = (entered s).gpr .rsp := hk.gpr (by decide)
  refine ⟨hsp, hk.2.2, fun m u fm => ?_⟩
  -- The frames lose their bytes, which are apart from the workspace.
  have hB : ∀ i < 8 * n, m (B + BitVec.ofNat 64 i) = t.mem (B + BitVec.ofNat 64 i) := fun i hi =>
    fm.bytes (R := ⟨B, 8 * n⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hd')
      (by change 8 * n ≤ 2 ^ 64; have := hc.good.scr.nowrap; omega_arith) hi
  have hF : Region.Sub ⟨(entered s).gpr .rsp, 112⟩ ⟨s.gpr .rsp - BitVec.ofNat 64 128, 128⟩ := by
    rw [entered_rsp]; exact Offset.sub_below _ (by decide) (by decide)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exited_gpr _ (by decide) (by decide) (by decide)]
    exact hr
  · apply exited_registers hs120 ?_ hf hsp hbx h12 h13 h14 h15
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · rw [entered_holeN, Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 112 ≤ 128)]
      exact Offset.disjoint_base _ (by decide) (by decide)
    · exact hd.symm
  · intro i hi' hh ha ht
    refine (hB i hi').trans ((hp i hi' hh ha ht).trans ?_)
    apply (entered_frame s hs120).bytes (R := ⟨B, 8 * n⟩) ?_ ?_ hi'
    · intro r hr'
      simp only [List.mem_singleton] at hr'
      subst hr'
      exact hd
    · change 8 * n ≤ 2 ^ 64
      have := hc.good.scr.nowrap
      omega_arith
  · -- The frames' 112 bytes and the calls' return address below them.
    refine Frame.trans ?_ (fm.sub fun r hr => ?_)
    rotate_left
    · rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_cons_self .., hF⟩
    refine ((entered_frame s hs120).sub ?_).trans (hf.sub ?_)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub_below _ (by decide : 112 ≤ 128) (by decide : 128 - 112 + 112 ≤ 128)⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [entered_holeN]
        exact ⟨_, List.mem_cons_self .., Offset.sub_below _ (by decide : 128 ≤ 128) (by decide : 128 - 128 + 16 ≤ 128)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩

end VG.Proof.MillerRabin.X86_64

end

/-!
# Correctness of the round with Montgomery calls

`round_call_math_ok` and `round_call_correct`: the round's correctness for a body `code` that calls the
Montgomery multiplication where `body M.mm` runs it inline
(`code.inline = body M.mm`): the calls' return address is 120 bytes below
`rsp`, under the frames' 112, which the precondition keeps from the
workspace (`framed_call_ok`).
-/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.Bignum.X86_64.MontFn (numAt_eq)

private theorem result32' (p : Bool) :
    ((BitVec.ofNat 64 p.toNat).setWidth 32).toNat = if p then 1 else 0 := by
  cases p <;> decide

theorem round_call_math_ok (M : Mont) {code : Prog isa} (hi : code.InlineOkN 2 = true)
    (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm) {s : State} (hpre : roundPre s) :
    WP isa (.seq (.block stage) (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13)))
      s fun t =>
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ roundPost s t ∧
      Frame [⟨s.gpr .rsp - 128#64, 128⟩, ⟨s.gpr .rdi, (s.gpr .rsi).toNat * 8⟩] s.mem t.mem := by
  obtain ⟨hdim, bm, hc, he, hodd, h3, hx⟩ := initial_ctx hpre
  rcases hpre with ⟨hrd, hwr, hn, hsp, hret, hstack, hL, hP⟩
  rw [Nat.mul_comm (s.gpr .rsi).toNat 8] at hdim hc hn hwr hstack
  let B := s.gpr .rdi
  let n := (s.gpr .rsi).toNat
  let w := Proof.Rsa.Mont.wOf s.mem B
  let c := Proof.Rsa.Mont.numAt s.mem B w 0
  have hR := coprime_pow2 hodd (64 * w)
  obtain ⟨b, _, hb⟩ := witness_exists hR hx
  have hX : wv s.mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c := by
    simpa only [VG.Proof.Bignum.powMod_eq, Nat.pow_one] using hb
  have hz : 256 ≤ 8 * n := by
    have := hdr_lt_slot w 8 (show 31 < 32 by decide)
    have hz0 : slot w 8 ≤ 8 * n := hdim.z
    change 256 ≤ 8 * n
    omega_arith
  refine WP.seq (WP.mono (stage_ok hc.good hdim.z) fun u ⟨hm, hv, hk⟩ => ?_)
  have hu : u.gpr .rsp = s.gpr .rsp := hk.gpr (by decide)
  have hsu128 : 128 ≤ (u.gpr .rsp).toNat := hu ▸ hsp
  have hsu : 120 ≤ (u.gpr .rsp).toNat := by omega_arith
  have hdu : Region.Disjoint ⟨u.gpr .rsp - 112#64, 112⟩ ⟨B, 8 * n⟩ := by
    rw [hu]
    exact hstack.sub_left (Offset.sub_below _ (a := 112) (n := 112) (b := 128) (m := 128) (by decide) (by decide))
  have ⟨hcu, heu⟩ := staged_context hc he hm hk
  have hce := entered_ctx hcu hdim hsu hdu
  have hee := entered_exp heu hdim hsu hc.good.scr.nowrap hdu
  have hXe : wv (entered u).mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c := by
    rw [entered_wv hsu hc.good.scr.nowrap hdu (by
      have := slot_le (w := w) (show aXm < 8 by decide)
      have hz0 : slot w 8 ≤ 8 * n := hdim.z
      omega_arith), hm]
    exact hX
  have hdu128 : Region.Disjoint ⟨u.gpr .rsp - 128#64, 128⟩ ⟨B, 8 * n⟩ := by
    rw [hu]
    exact hstack
  have hclear := entered_clear (hk.2.1.trans hrd) (hk.2.2.trans hwr) hdu128
  have hhole : Region.Disjoint ⟨B, 8 * n⟩ (holeN ((entered u).gpr .rsp) 2) := by
    rw [entered_holeN]
    exact (hdu128.sub_left (Offset.sub_below _ (by decide : 128 ≤ 128) (by decide : 128 - 128 + 16 ≤ 128))).symm
  refine WP.mono (framed_call_ok M hi hcode hclear hhole hsu128 hce hdim hee hodd h3 hXe hdu.symm
    (entered_saved_headers hv hm hsu hc.good.scr.nowrap hz hdu)) ?_
  rintro t ⟨hout, hregs, hkeep, hframe⟩
  refine ⟨fun r hr => (hregs r hr).trans (hk.gpr (by revert r; decide)), ⟨?_, ?_⟩, ?_⟩
  · intro b' hb'
    have heq : Proof.MillerRabin.Round.round c b = Proof.MillerRabin.Round.round c b' := by
      apply round_eq_of_mont (by have hc3 : 3 ≤ c := h3; omega_arith) hR
      rw [← hb, ← hb']
      exact (numAt_eq s.mem B w aXm).symm
    have hr32 := congrArg (fun x : BitVec 64 => (x.setWidth 32).toNat) hout
    exact hr32.trans ((result32' _).trans (congrArg (fun p : Bool => if p then 1 else 0) heq))
  · intro i hi hh ha ht
    exact (hkeep i hi hh ha ht).trans (congrArg (fun m : Mem => m (B + BitVec.ofNat 64 i)) hm)
  · intro x hx'
    refine (hframe x ?_).trans (congrArg (fun m : Mem => m x) hm)
    simpa only [hu, B, n, Nat.mul_comm] using hx'

/-- The round, with the body `code`, preserves the calling convention. -/
theorem round_call_correct (M : Mont) {code : Prog isa} (hi : code.InlineOkN 2 = true)
    (hcode : code.inlineAll = VG.Impl.MillerRabin.X86_64.body M.mm)
    (hload : ∀ i ∈ instrs (.seq (.block stage)
      (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13)) : Prog isa),
        loadsMxcsr i = false)
    (s : State) (h : roundPre s) :
    ∃ tr t, Exec isa (.seq (.block stage)
      (.frame (.push saved) (.frame (.push [.rbp]) code (.pop .rbp 1)) (.pop .r11 13))) s tr t ∧
      abiPreserved s t ∧ roundPost s t := by
  obtain ⟨tr, t, he, hregs, hp, hf⟩ := round_call_math_ok M hi hcode h
  refine ⟨tr, t, he, ⟨hregs, ?_, ?_⟩, hp⟩
  · apply hf.readW (r := ⟨s.gpr .rsp, 8⟩)
    · simp only [Region.Contains, BitVec.sub_self]
      decide
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have ha : s.gpr .rsp = (s.gpr .rsp - 128#64) + 128#64 := by bv_omega
        conv => lhs; rw [ha]
        exact Offset.disjoint_base (s.gpr .rsp - 128#64) (by decide : 128 ≤ 128) (by decide : 128 + 8 ≤ 2 ^ 64)
      · exact h.2.2.2.2.1
    · decide
  · rw [VG.X86_64.Exec.mxcsr hload he]

end VG.Proof.MillerRabin.X86_64

end

/-!
# The round's body over a Montgomery multiplication with calls

The round's body has no calls of its own: it commutes with inlining
(`body_inline`), and its calls can be inlined if the multiplication's can
(`body_inlineOk`).
-/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.MillerRabin.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum.X86_64 (inlineOk_seqs inline_seqs inline_of_noCalls map_inline_of_noCalls)

private theorem k_seq (a b : Prog isa) : (Code.seq a b).InlineOk = (a.InlineOk && b.InlineOk) := rfl
private theorem k_ite (c : Cond) (a b : Prog isa) : (Code.ite c a b).InlineOk = (a.InlineOk && b.InlineOk) := rfl
private theorem k_loop (a : Prog isa) (c : Cond) : (Code.loop a c).InlineOk = a.InlineOk := rfl
private theorem k_empty : (Code.block ([] : List Instr) : Prog isa).InlineOk = true := rfl

theorem body_inlineOk (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOk = true) :
    (VG.Impl.MillerRabin.X86_64.body mul).InlineOk = true := by
  have hp : (VG.Impl.MillerRabin.X86_64.body (fun _ _ _ => .block [])).InlineOk = true := by decide +kernel
  unfold VG.Impl.MillerRabin.X86_64.body preparedRound tabBuild mrExpLoop mrWin mrSq mrLast at hp ⊢
  repeat' first
    | rw [inlineOk_seqs] at *
    | rw [k_seq] at *
    | rw [k_ite] at *
    | rw [k_loop] at *
    | rw [List.all_append] at *
    | rw [List.all_cons] at *
  repeat' rw [hm]
  repeat' rw [k_empty] at hp
  exact hp

theorem body_inline (mul : Nat → Nat → Nat → Prog isa) :
    (VG.Impl.MillerRabin.X86_64.body mul).inline =
      VG.Impl.MillerRabin.X86_64.body (fun o a b => (mul o a b).inline) := by
  unfold VG.Impl.MillerRabin.X86_64.body preparedRound tabBuild mrExpLoop mrWin mrSq mrLast
  simp only [Code.inline, inline_seqs, List.map_append, List.map_cons, List.map_nil]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

private theorem n_seq (a b : Prog isa) : (Code.seq a b).InlineOkN 2 = (a.InlineOkN 2 && b.InlineOkN 2) := rfl
private theorem n_ite (c : Cond) (a b : Prog isa) : (Code.ite c a b).InlineOkN 2 = (a.InlineOkN 2 && b.InlineOkN 2) := rfl
private theorem n_loop (a : Prog isa) (c : Cond) : (Code.loop a c).InlineOkN 2 = a.InlineOkN 2 := rfl
private theorem n_empty : (Code.block ([] : List Instr) : Prog isa).InlineOkN 2 = true := rfl

private theorem okN_seqs (l : List (Prog isa)) :
    (VG.Impl.Bignum.X86_64.seqs l).InlineOkN 2 = l.all (Code.InlineOkN 2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp only [VG.Impl.Bignum.X86_64.seqs, List.all_cons, List.all_nil, Bool.and_true]
    | cons b l => simp only [VG.Impl.Bignum.X86_64.seqs, n_seq, List.all_cons] at ih ⊢; rw [ih]

/-- `body_inlineOk` for multiplications whose calls nest two deep. -/
theorem body_inlineOkN (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOkN 2 = true) :
    (VG.Impl.MillerRabin.X86_64.body mul).InlineOkN 2 = true := by
  have hp : (VG.Impl.MillerRabin.X86_64.body (fun _ _ _ => .block [])).InlineOkN 2 = true := by decide +kernel
  unfold VG.Impl.MillerRabin.X86_64.body preparedRound tabBuild mrExpLoop mrWin mrSq mrLast at hp ⊢
  repeat' first
    | rw [okN_seqs] at *
    | rw [n_seq] at *
    | rw [n_ite] at *
    | rw [n_loop] at *
    | rw [List.all_append] at *
    | rw [List.all_cons] at *
  repeat' rw [hm]
  repeat' rw [n_empty] at hp
  exact hp

private theorem inlineAll_seqs (l : List (Code Instr Cond)) :
    @Code.inlineAll Instr Cond (VG.Impl.Bignum.X86_64.seqs l) =
      VG.Impl.Bignum.X86_64.seqs (l.map (@Code.inlineAll Instr Cond)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [VG.Impl.Bignum.X86_64.seqs, Code.inlineAll, List.map_cons] at ih ⊢; rw [ih]

private theorem inlineAll_of_noCalls {c : Code Instr Cond} (h : c.noCalls = true) :
    @Code.inlineAll Instr Cond c = c := by
  induction c with
  | block l => rfl
  | seq a b iha ihb =>
    simp only [Code.noCalls, Bool.and_eq_true] at h
    simp only [Code.inlineAll, iha h.1, ihb h.2]
  | ite c t e iht ihe =>
    simp only [Code.noCalls, Bool.and_eq_true] at h
    simp only [Code.inlineAll, iht h.1, ihe h.2]
  | loop b c ih =>
    simp only [Code.noCalls] at h
    simp only [Code.inlineAll, ih h]
  | call _ _ _ => simp only [Code.noCalls, Bool.false_eq_true] at h
  | frame _ _ _ _ => simp only [Code.noCalls, Bool.false_eq_true] at h
  | icall _ _ _ _ _ _ => simp only [Code.noCalls, Bool.false_eq_true] at h

private theorem map_inlineAll_of_noCalls {l : List (Code Instr Cond)} (h : l.all Code.noCalls = true) :
    @List.map (Code Instr Cond) (Prog isa) (@Code.inlineAll Instr Cond) l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, inlineAll_of_noCalls h.1, ih h.2]

/-- `body_inline` for `Code.inlineAll`. -/
theorem body_inlineAll (mul : Nat → Nat → Nat → Prog isa) :
    (VG.Impl.MillerRabin.X86_64.body mul).inlineAll =
      VG.Impl.MillerRabin.X86_64.body (fun o a b => (mul o a b).inlineAll) := by
  unfold VG.Impl.MillerRabin.X86_64.body preparedRound tabBuild mrExpLoop mrWin mrSq mrLast
  simp only [Code.inlineAll, inlineAll_seqs, List.map_append, List.map_cons, List.map_nil]
  simp (disch := decide) only [inlineAll_of_noCalls, map_inlineAll_of_noCalls]

end VG.Proof.MillerRabin.X86_64

end

/-! # Shared round implementations for generic RSA and FFDH callers -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Impl.MillerRabin.X86_64

/-- The arithmetic a backend gives the round's callers, and the round they
inline: Montgomery multiplication by `mm`, which inlines to `mont.mm`. -/
structure RoundArith where
  /-- The arithmetic backend's suffix, shared by rounds using the same arithmetic. -/
  arithSuffix : String := ""
  mont : Mont
  /-- Arithmetic specialized for callers that inline their multiplication.
  The callable kernel may dispatch on operand indices at run time; this
  form can select that operation while constructing the caller. -/
  inlineMont : Mont := mont
  inlineDepth : ∀ o a b, (inlineMont.mm o a b).x86_64Depth = 0
  inlineSafe : ∀ o a b, (inlineMont.mm o a b).allInstrs
    (fun i => !loadsMxcsr i && !isa.writesSp i) = true
  /-- The callers' inlined multiplication never touches MXCSR. -/
  inlineNoMx : ∀ o a b, (inlineMont.mm o a b).allInstrs (fun i => !touchesMxcsr i) = true
  /-- Montgomery multiplication as the round and its callers emit it: calls
  of a function, which inline to `mont.mm` (`Verified.of_inline`), or
  `mont.mm`. -/
  mm : Nat → Nat → Nat → Prog isa
  /-- The function it calls. -/
  mmName : String
  mmBody : Prog isa
  mmEq : mm = VG.Impl.Bignum.X86_64.MontFn.call mmName mmBody
  mmOk : ∀ o a b, (mm o a b).InlineOkN 2 = true
  mmInline : ∀ o a b, (mm o a b).inlineAll = mont.mm o a b
  /-- It never touches MXCSR. -/
  mmNoMx : ∀ o a b, (mm o a b).allInstrs (fun i => !touchesMxcsr i) = true
  /-- The round never touches MXCSR (so never loads it). -/
  mxSafe : (round mm).allInstrs (fun i => !touchesMxcsr i) = true
  arithDepth : ∀ o a b, (mont.mm o a b).x86_64Depth = 0
  arithSafe : ∀ o a b, (mont.mm o a b).allInstrs (fun i => !loadsMxcsr i && !isa.writesSp i) = true

theorem RoundArith.body_inlineOk (v : RoundArith) : (body v.mm).InlineOkN 2 = true :=
  VG.Proof.MillerRabin.X86_64.body_inlineOkN v.mm v.mmOk

theorem RoundArith.body_inline (v : RoundArith) : (body v.mm).inlineAll = body v.mont.mm := by
  rw [VG.Proof.MillerRabin.X86_64.body_inlineAll]
  simp only [v.mmInline]

/-- An instruction that does not touch MXCSR does not load it. -/
theorem noLoad_of_noTouch_instr (i : Instr) (h : (!touchesMxcsr i) = true) : (!loadsMxcsr i) = true := by
  unfold loadsMxcsr
  split
  · exact h
  · rfl

/-- Code that never touches MXCSR never loads it. -/
theorem noLoad_of_noTouch {c : Prog isa} (h : c.allInstrs (fun i => !touchesMxcsr i) = true) :
    c.allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [Code.allInstrs_eq, List.all_eq_true] at h ⊢
  exact fun i hi => noLoad_of_noTouch_instr i (h i hi)

theorem RoundArith.no_mx_load (v : RoundArith) : ∀ i ∈ instrs (round v.mm), loadsMxcsr i = false := by
  have h := noLoad_of_noTouch v.mxSafe
  rw [Code.allInstrs_eq] at h
  intro i hi
  have := List.all_eq_true.mp h i hi
  simpa only [Bool.not_eq_true'] using this

/-- `round v.mm` is correct. -/
theorem RoundArith.round_correct (v : RoundArith) (s : State) (h : roundPre s) :
    ∃ tr t, Exec isa (round v.mm) s tr t ∧ abiPreserved s t ∧ roundPost s t :=
  round_call_correct v.mont v.body_inlineOk v.body_inline v.no_mx_load s h

theorem RoundArith.round_ct (v : RoundArith) : ConstantTime isa roundPre roundPub (round v.mm) :=
  round_call_ct v.mont v.body_inlineOk v.body_inline

/-- Code that never loads MXCSR satisfies `ctlC`. -/
theorem ctlC_of_noLoad {c : Prog isa} (h : c.allInstrs (fun i => !loadsMxcsr i) = true) : ctlC c = true := by
  induction c with
  | block is =>
    rw [Code.allInstrs_eq] at h
    exact (KList.all_eq _ _).trans h
  | seq _ _ iha ihb =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h
    simp only [ctlC, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ iht ihe =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h
    simp only [ctlC, iht h.1, ihe h.2, Bool.and_self]
  | loop _ _ ih => exact ih h
  | call _ _ _ => exact ctlOk_of_noLoad h
  | frame _ _ _ ih =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h
    simp only [ctlC, h.1.1, h.2, ih h.1.2, Bool.and_self]
  | icall _ _ _ _ _ ihn =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h
    simp only [ctlC, h.1.1, ctlOk_of_noLoad h.1.2, ihn h.2, Bool.and_self]

/-- `ctlC` of a sequence. -/
theorem ctlC_seqs (l : List (Prog isa)) : ctlC (VG.Impl.Bignum.X86_64.seqs l) = l.all ctlC := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp only [VG.Impl.Bignum.X86_64.seqs, List.all_cons, List.all_nil, Bool.and_true]
    | cons b l => simp only [VG.Impl.Bignum.X86_64.seqs, ctlC, List.all_cons] at ih ⊢; rw [ih]

theorem ctlC_seq (a b : Prog isa) : ctlC (.seq a b) = (ctlC a && ctlC b) := rfl
theorem ctlC_ite (c : Cond) (a b : Prog isa) : ctlC (.ite c a b) = (ctlC a && ctlC b) := rfl
theorem ctlC_loop (a : Prog isa) (c : Cond) : ctlC (.loop a c) = ctlC a := rfl
theorem ctlC_call (n : String) (b : Prog isa) : ctlC (.call n b) = ctlOk b := rfl
theorem ctlC_empty : ctlC (.block ([] : List Instr) : Prog isa) = true := rfl

/-- A backend: its arithmetic, and the round as the emitter emits it
(`code`, `round mm` unless the backend runs a round of its own), which the
callers call (`RoundImpl.name`) under the round's contract. The round may
load MXCSR only where it restores it (`ctlOk`). -/
structure RoundImpl extends RoundArith where
  code : Prog isa
  spSafe : code.all (fun i => !isa.writesSp i) = true
  depth : code.x86_64Depth ≤ 128
  ctl : ctlOk code = true
  /-- It never touches MXCSR, so its callers' runs need not agree on it
  (`Contract.mxFree`). -/
  noMx : code.allInstrs (fun i => !touchesMxcsr i) = true
  correct : ∀ s, roundPre s → ∃ tr t, Exec isa code s tr t ∧ abiPreserved s t ∧ roundPost s t
  ct : ConstantTime isa roundPre roundPub code
  /-- The level of the vector instructions of its round and multiplication. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What the cleanup of a function that calls the round needs of its code
  (`X86_64.Scrub.calleeSide`), evaluated here, once. -/
  side : X86_64.Scrub.calleeSide code level.level 128 = true
  /-- What the cleanup of a function that runs its multiplication needs of
  it, wherever it runs it. -/
  mmSide : ∀ o a b, X86_64.Scrub.calleeSide (mm o a b) level.level 16 = true
  /-- The same of its arithmetic inline (`mont.mm`). -/
  montSide : ∀ o a b, X86_64.Scrub.calleeSide (mont.mm o a b) level.level 0 = true
  /-- The same of its arithmetic for callers that inline it (`inlineMont.mm`). -/
  inlineSide : ∀ o a b, X86_64.Scrub.calleeSide (inlineMont.mm o a b) level.level 0 = true
  suffix : String
  features : List String

/-- The backend whose round is `round mm`. -/
def RoundImpl.ofArith (a : RoundArith) (spSafe : (round a.mm).all (fun i => !isa.writesSp i) = true)
    (depth : (round a.mm).x86_64Depth ≤ 128) (level : Impl.Scrub.X86_64.VecLevel)
    (side : X86_64.Scrub.calleeSide (round a.mm) level.level 128 = true)
    (mmSide : ∀ o a' b, X86_64.Scrub.calleeSide (a.mm o a' b) level.level 16 = true)
    (montSide : ∀ o a' b, X86_64.Scrub.calleeSide (a.mont.mm o a' b) level.level 0 = true)
    (inlineSide : ∀ o a' b, X86_64.Scrub.calleeSide (a.inlineMont.mm o a' b) level.level 0 = true)
    (suffix : String) (features : List String) : RoundImpl :=
  { a with
    code := round a.mm
    spSafe := spSafe
    depth := depth
    ctl := ctlOk_of_noLoad (noLoad_of_noTouch a.mxSafe)
    noMx := a.mxSafe
    correct := a.round_correct
    ct := a.round_ct
    level := level
    side := side
    mmSide := mmSide
    montSide := montSide
    inlineSide := inlineSide
    suffix := suffix
    features := features }

def RoundImpl.name (v : RoundImpl) : String :=
  "vg_miller_rabin_round" ++ v.suffix

theorem RoundImpl.body_inlineOk (v : RoundImpl) : (body v.mm).InlineOkN 2 = true := v.toRoundArith.body_inlineOk

theorem RoundImpl.body_inline (v : RoundImpl) : (body v.mm).inlineAll = body v.mont.mm := v.toRoundArith.body_inline

end VG.Proof.MillerRabin.X86_64
