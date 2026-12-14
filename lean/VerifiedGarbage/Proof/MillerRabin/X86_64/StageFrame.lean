module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.MillerRabin.X86_64.Round
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.MillerRabin.Contract
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Contract
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Stack
public import VerifiedGarbage.Proof.RsaKeyGen.Slots
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.CTBase
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.CTMr
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.CTMrRound
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrExp
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrSq
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
import VerifiedGarbage.Proof.Ffdh.MillerRabin
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MillerRabin.Representation
import VerifiedGarbage.Proof.MillerRabin.X86_64.Context
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.RsaKeyGen.Table
meta import Aesop.BuiltinRules
meta import VerifiedGarbage.Impl.MillerRabin.X86_64.Round
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
meta import VerifiedGarbage.Proof.Bignum.X86_64.Mont
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.RsaKeyGen.X86_64.CTBase

/-! # Normalize only unused RSA bookkeeping for the shared round -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate VG.Impl.MillerRabin.X86_64
open VG.Proof.MlKem.X86_64

def normalizedMem (m : Mem) (B : Addr) (w : Nat) : Mem :=
  zeroWords.foldl (fun m j => m.writeW (off B (8 * j)) (0#64))
    ((m.writeW (off B (8 * kLen)) (BitVec.ofNat 64 (8 * w))).writeW
      (off B (8 * kUsed)) (BitVec.ofNat 64 (8 * w)))

private theorem zero_fold_outside (B : Addr) (js : List Nat)
    (hj : ∀ j ∈ js, 16 ≤ j ∧ j < 32) (m : Mem) :
    Outside B 128 128 m (js.foldl (fun m j => m.writeW (off B (8 * j)) (0#64)) m) := by
  induction js generalizing m with
  | nil => exact Outside.refl _ _ _ _
  | cons j js ih =>
    obtain ⟨hj16, hj32⟩ := hj j List.mem_cons_self
    exact ((writeW_outside m B (0#64) (d := 8 * j) (by omega_arith)).mono
      (by omega_arith) (by omega_arith)).trans
      (ih (fun k hk => hj k (List.mem_cons_of_mem _ hk)) _)

theorem normalized_outside (m : Mem) (B : Addr) (w : Nat) :
    Outside B 128 128 m (normalizedMem m B w) := by
  unfold normalizedMem
  have hL := (writeW_outside m B (BitVec.ofNat 64 (8 * w))
    (d := 8 * kLen) (by decide)).mono (o' := 128) (n' := 128) (by decide : 128 ≤ 8 * kLen) (by decide : 8 * kLen + 8 ≤ 256)
  have hU := (writeW_outside (m.writeW (off B (8 * kLen)) (BitVec.ofNat 64 (8 * w))) B (BitVec.ofNat 64 (8 * w))
    (d := 8 * kUsed) (by decide)).mono (o' := 128) (n' := 128) (by decide : 128 ≤ 8 * kUsed) (by decide : 8 * kUsed + 8 ≤ 256)
  exact (hL.trans hU).trans (zero_fold_outside B zeroWords (by
    simp only [zeroWords, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide) _)

theorem normalized_header (m : Mem) (B : Addr) (w : Nat) {j : Nat} (hj : j < 16) :
    word (normalizedMem m B w) B (8 * j) = word m B (8 * j) :=
  (normalized_outside m B w).word (Or.inl (by omega_arith)) (by omega_arith)

theorem normalize_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64}
    (h : Good s B Z w mi) (hZ : slot w 8 ≤ Z) :
    WP isa (.block normalize) s fun t =>
      t.mem = normalizedMem s.mem B w ∧ Keep [.rax] s t := by
  have hl : InRegions (s.rd ++ s.wr) (off B (8 * sW)) 8 :=
    h.scr.ld (by have := hdr_lt_slot w 8 (show sW < 32 by decide); omega_arith)
  have hs : ∀ i < 32, InRegions s.wr (off B (8 * i)) 8 := fun i hi =>
    h.scr.st (by have := hdr_lt_slot w 8 hi; omega_arith)
  have sh : BitVec.ofNat 64 w <<< (3 : Nat) = BitVec.ofNat 64 (8 * w) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 w * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * w)
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  refine WP.keep [.rax] ?_ rfl
  simp only [normalize, zeroWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  xrun [normalizedMem, zeroWords, List.foldl_cons, List.foldl_nil,
    kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kE, kI, kElen, kUsed, sFn,
    State.ea, hdr, hdrOff, h.rdi, hl, h.hdr.hw, sh,
    hs 17 (by decide), hs 25 (by decide), hs 16 (by decide), hs 18 (by decide),
    hs 23 (by decide), hs 24 (by decide), hs 19 (by decide), hs 20 (by decide)]
  rfl

end VG.Proof.MillerRabin.X86_64

end

/-!
# The return address of the round's Montgomery calls

Within the round's two frames, a call stores its return address in the 8
bytes below the frames' 112 (`hole`), 120 bytes below the caller's `rsp`:
apart from the frames' slots and from the workspace, which the round's
precondition keeps 120 bytes from `rsp`.
-/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64

theorem entered_hole (s : State) : hole ((entered s).gpr .rsp) = ⟨s.gpr .rsp - 120#64, 8⟩ := by
  rw [hole, entered_rsp]
  congr 1
  bv_omega

theorem entered_rd (s : State) : (entered s).rd = s.rd := rfl

theorem entered_holeN (s : State) : holeN ((entered s).gpr .rsp) 2 = ⟨s.gpr .rsp - 128#64, 16⟩ := by
  rw [holeN, entered_rsp]
  congr 1
  bv_omega

/-- No buffer of the framed body reaches the return addresses of the calls,
two deep. -/
theorem entered_clear {s : State} {B : Addr} {Z : Nat} (hrd : s.rd = []) (hwr : s.wr = [⟨B, Z⟩])
    (hd : Region.Disjoint ⟨s.gpr .rsp - 128#64, 128⟩ ⟨B, Z⟩) :
    Clear (holeN ((entered s).gpr .rsp) 2) (entered s) := by
  intro r hr
  rw [entered_holeN]
  rw [entered_rd, hrd, List.nil_append, entered_wr, hwr] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have h112 : s.gpr .rsp - 112#64 = s.gpr .rsp - 128#64 + BitVec.ofNat 64 16 :=
    Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 112 ≤ 128)
  have h104 : s.gpr .rsp - 104#64 = s.gpr .rsp - 128#64 + BitVec.ofNat 64 24 :=
    Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 104 ≤ 128)
  rcases hr with rfl | rfl | rfl
  · rw [h112]
    exact Offset.disjoint_base _ (by decide) (by decide)
  · rw [h104]
    exact Offset.disjoint_base _ (by decide) (by decide)
  · exact (hd.sub_left (Offset.sub_below _ (by decide : 128 ≤ 128) (by decide : 128 - 128 + 16 ≤ 128))).symm

end VG.Proof.MillerRabin.X86_64

end

/-! # Shared Miller–Rabin core: correctness on x86-64

The existing table and window proofs compose to a single round against
the merged shared specification. This does not assume primality or pick
the caller's witness policy. -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.MlKem.X86_64

/-- The table and exponentiation change only their combined ranges. -/
def coreRanges (w : Nat) : List (Nat × Nat) :=
  tabRanges w ++ VG.Proof.RsaKeyGen.X86_64.expRanges w

/-- One prepared round, including construction of all sixteen powers. -/
theorem core_ok (M : Mont) {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {c bm b : Nat}
    (hd : MrDims B Z w) (hc : MrCtx s B Z w mi c bm) (hE : ECtx s.mem B w c)
    (hodd : c % 2 = 1) (hc3 : 3 ≤ c) (hfit : mrE c < 16 ^ (16 * w))
    (hX : wv s.mem B (slot w VG.Impl.Bignum.Public.aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c) :
    WP isa (seqs (preparedRound M.mm)) s fun t =>
      MrCtx t B Z w mi c (Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c) ∧ ECtx t.mem B w c ∧
      word t.mem B (8 * kFlag) = mask (Proof.MillerRabin.Round.round c b) ∧
      Frm B (coreRanges w) s.mem t.mem ∧ Keep mmRegs s t := by
  have hc1 : 1 < c := by omega_arith
  have hEn : B.toNat + slot w aE + 8 * (w + 1) ≤ 2 ^ 64 := by
    have := hc.good.scr.nowrap
    have := aE_fits hd
    omega_arith
  unfold preparedRound
  refine wp_seqs_append (by simp [tabBuild]) (by simp [mrExpLoop])
    (WP.mono (tabBuild_ok M hd hc hodd hc1 hX) fun u ⟨hu, ht, hy, hf, hk⟩ => ?_)
  have hEu : ECtx u.mem B w c := hE.of_frm hf
    (fun r hr => Or.inr (tabRanges_lt w r hr)) hEn
  refine WP.mono (mrExpLoop_ok M hd hu ht hEu hodd hc1 hy) fun t ⟨hc', hE', hp, hf', hk'⟩ =>
    ⟨hc', hE', ?_, ?_, (hk.trans hk').mono (by decide)⟩
  · rw [hp, VG.Proof.Ffdh.window_round_eq b hc3 hodd hfit, ← VG.Proof.Ffdh.rsa_round_eq b hc3 hodd]
    rfl
  · exact (hf.mono (fun r hr => List.mem_append_left _ hr)).trans
      (hf'.mono (fun r hr => List.mem_append_right _ hr))

end VG.Proof.MillerRabin.X86_64

end

/-! # Normalizing unused bookkeeping preserves the prepared round -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.MlKem.X86_64

private theorem below_arrays (w j : Nat) :
    ∀ r ∈ [(128, 128)], slot w j + 8 * w ≤ r.1 ∨ r.1 + r.2 ≤ slot w j := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  right
  simp only [slot, hdrBytes]
  omega_arith

theorem normalized_ctx {s t : State} {B : Addr} {Z w c bm : Nat} {mi : BitVec 64}
    (hc : MrCtx s B Z w mi c bm) (h : MrDims B Z w) (he : ECtx s.mem B w c)
    (hm : t.mem = normalizedMem s.mem B w) (hk : Keep [.rax] s t) :
    MrCtx t B Z w mi c bm ∧ ECtx t.mem B w c := by
  have hf : Frm B [(128, 128)] s.mem t.mem := by
    rw [hm]
    exact Frm.of_outside (normalized_outside s.mem B w) (List.mem_singleton_self _)
  refine ⟨hc.of_frm h hf (hc.good.scr.congr hk.2.2) ((hk.gpr (by decide)).trans hc.good.rdi)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_refl 128)
    (below_arrays w aN) (below_arrays w aB) (below_arrays w aR1) (below_arrays w aRm1), ?_⟩
  have hn : B.toNat + slot w aE + 8 * (w + 1) ≤ 2 ^ 64 := by
    have := aE_fits h
    have := hc.good.scr.nowrap
    omega_arith
  exact he.of_frm hf (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    right
    simp only [slot, hdrBytes]
    omega_arith) hn

end VG.Proof.MillerRabin.X86_64

end

/-! # Save the unused RSA bookkeeping before the shared round -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate VG.Impl.MillerRabin.X86_64
open VG.Proof.MlKem.X86_64

def Staged (B : Addr) (s t : State) : Prop :=
  ∀ e ∈ bookkeeping, t.gpr e.2 = word s.mem B (8 * e.1)

theorem stage_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64}
    (h : Good s B Z w mi) (hZ : slot w 8 ≤ Z) :
    WP isa (.block stage) s fun t => t.mem = s.mem ∧ Staged B s t ∧
      Keep [.rsi, .rdx, .rcx, .r8, .r9, .rax, .r10, .r11] s t := by
  have hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    h.scr.ld (by have := hdr_lt_slot w 8 hi; omega_arith)
  refine WP.mono (WP.keep [.rsi, .rdx, .rcx, .r8, .r9, .rax, .r10, .r11]
    (Q := fun t => t.mem = s.mem ∧ Staged B s t) ?_ rfl)
    fun t ⟨⟨hm, hv⟩, hk⟩ => ⟨hm, hv, hk⟩
  simp only [stage, bookkeeping, List.map_cons, List.map_nil]
  xrun [bookkeeping, Staged, kOut, kLen, kUsedP, kRand, kRandLen,
    kChecks, kE, kI, kElen, kUsed, sFn, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, forall_eq, false_imp_iff, forall_const, State.ea, hdr, hdrOff, h.rdi,
    hl 16 (by decide), hl 17 (by decide), hl 18 (by decide), hl 23 (by decide),
    hl 24 (by decide), hl 19 (by decide), hl 20 (by decide), hl 25 (by decide)]

end VG.Proof.MillerRabin.X86_64

end

/-! # Normalization observes only the public workspace and limb count -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen.X86_64 VG.Impl.MillerRabin.X86_64 VG.Impl.Bignum

structure NormalizePub where
  B : Addr
  wr : List Region
  w : Nat

def NormalizePre (p : NormalizePub) (s : State) : Prop :=
  KW p.B p.wr ∧ HP p.B p.wr [(sW, BitVec.ofNat 64 p.w)] s

theorem normalize_ct : RelCT isa (Two NormalizePre) (.block normalize) fun _ _ => True := by
  apply kt_ct NormalizePub.B NormalizePub.wr [sW]
    (fun p => [(sW, BitVec.ofNat 64 p.w)]) []
  · simp only [List.mem_singleton]
    rintro j rfl
    decide
  · intro p
    rfl
  · intro p s h
    exact h
  · intro p s t hs ht r hr
    cases hr
  · taint_decide

end VG.Proof.MillerRabin.X86_64

end

/-! # Shared Miller–Rabin core: constant time on x86-64

The core reuses the RSA table and window proofs. The callable wrapper will
normalize and restore the unused RSA header fields, so only layout and limb
count need to be public at its boundary. -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Proof.RsaKeyGen.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.MlKem.X86_64

def CorePre (q : RPub) (s : State) : Prop :=
  KW q.p.B q.p.wr ∧ HP q.p.B q.p.wr (q.p.vs q.i (q.u + 8 * q.p.w)) s ∧
    MrDims q.p.B q.p.Z q.p.w ∧ ∃ (mi : BitVec 64) (c bm b : Nat),
      MrCtx s q.p.B q.p.Z q.p.w mi c bm ∧ ECtx s.mem q.p.B q.p.w c ∧
      wv s.mem q.p.B (slot q.p.w aXm) q.p.w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * q.p.w) % c ∧
      c % 2 = 1 ∧ 1 < c

private def AfterTable (q : RPub) (s : State) : Prop :=
  ExpPre ⟨q.p, q.i, q.u + 8 * q.p.w⟩ s

theorem core_ct (M : Mont) :
    RelCT isa (Two CorePre) (seqs (preparedRound M.mm)) fun _ _ => True := by
  unfold preparedRound
  refine RelCT.seqs_app (by simp [tabBuild]) (by simp [mrExpLoop]) (RelCT.seq (R := Two AfterTable) ?_ ?_)
  · refine two_post ((tabBuild_ct M).mono (fun _ _ h => two_mono (fun _ _ h => ?_) h) (fun _ _ _ => trivial)) ?_
    · obtain ⟨hk, hp, hd, mi, c, bm, b, hc, hE, hX, hodd, hc1⟩ := h
      exact ⟨⟨hk, hp⟩, hd, mi, c, bm, b, hc, hX, hodd, hc1⟩
    · rintro q s ⟨hk, hp, hd, mi, c, bm, b, hc, hE, hX, hodd, hc1⟩
      have hEn : q.p.B.toNat + slot q.p.w aE + 8 * (q.p.w + 1) ≤ 2 ^ 64 := by
        have := hc.good.scr.nowrap
        have := aE_fits hd
        omega_arith
      exact WP.mono (tabBuild_ok M hd hc hodd hc1 hX) fun t ⟨ht, htab, hy, hf, k⟩ =>
        ⟨hk, ⟨ht.good.rdi, k.2.2.trans hp.wr,
          fun e he => hdr_frm hf (vs_tab _ _ _) hp.hdr e he⟩, hd,
          mi, c, _, b, ht, htab,
          hE.of_frm hf (fun r hr => Or.inr (tabRanges_lt q.p.w r hr)) hEn, hodd, hc1, hy⟩
  · exact two_map (fun q : RPub => (⟨q.p, q.i, q.u + 8 * q.p.w⟩ : EPub))
      (fun _ _ h => h) (mrExpLoop_ct M)

end VG.Proof.MillerRabin.X86_64

end

/-! # Normalized bookkeeping depends only on the public limb count -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.Proof.Bignum VG.Impl.Bignum
open VG.Impl.MillerRabin.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate

theorem normalized_values (m : Mem) (B : Addr) (w : Nat) :
    ∀ j ∈ bookkeeping.map (·.1),
      word (normalizedMem m B w) B (8 * j) =
        if j = kLen ∨ j = kUsed then BitVec.ofNat 64 (8 * w) else 0#64 := by
  simp only [bookkeeping, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [normalizedMem, zeroWords, List.foldl_cons, List.foldl_nil]
    repeat first
      | rw [hdrStore_hdr _ _ _ (by decide) (by decide) (by decide)]
      | rw [word_writeW_self]
    simp [kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kE, kI, kElen, kUsed, sFn]

end VG.Proof.MillerRabin.X86_64

end

/-! # Public bookkeeping after normalization is fixed by the limb count -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Impl.Bignum

def normalizedPub (B : Addr) (Z w : Nat) (wr : List Region) : MrPub :=
  ⟨B, Z, w, wr, 0, 0, 0, 0, 0⟩

theorem normalized_mrh (m : Mem) (B : Addr) (Z w : Nat) (wr : List Region) :
    MrH (normalizedPub B Z w wr) 0 (8 * w) (normalizedMem m B w) := by
  have hv := normalized_values m B w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kOut (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kLen (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kUsedP (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kRand (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kRandLen (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kChecks (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kI (by simp [bookkeeping])
  · simpa [normalizedPub, kOut, kLen, kUsedP, kRand, kRandLen, kChecks, kI, kUsed, kE, kElen, sFn] using hv kUsed (by simp [bookkeeping])

theorem normalized_hp {s : State} {m : Mem} {B : Addr} {Z w : Nat} {wr : List Region}
    {mi : BitVec 64} (hg : Good s B Z w mi) (hw : s.wr = wr)
    (hm : s.mem = normalizedMem m B w) :
    HP B wr ((normalizedPub B Z w wr).vs 0 (8 * w)) s := by
  have hh : MrH (normalizedPub B Z w wr) 0 (8 * w) s.mem := by
    rw [hm]
    exact normalized_mrh m B Z w wr
  have hp := mr_hp (p := normalizedPub B Z w wr) (ex := []) hg hw hh (by simp)
  simpa only [List.append_nil, normalizedPub] using hp

end VG.Proof.MillerRabin.X86_64

end

/-! ### `MillerRabin.X86_64.BoundaryCT`, which this module and modules that import it used -/

section

/-! # Staging and returning observe only workspace and stack addresses -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Impl.MillerRabin.X86_64

theorem stage_ct : RelCT isa (Two fun B : Addr => fun s : State => s.gpr .rdi = B)
    (.block stage) fun _ _ => True := by
  exact two_taint [.rdi] (fun B s t hs ht r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact hs.trans ht.symm) (by taint_decide)

theorem finish_ct : RelCT isa (Two fun p : Addr × Addr => fun s : State =>
    s.gpr .rdi = p.1 ∧ s.gpr .rsp = p.2) (.block finish) fun _ _ => True := by
  exact two_taint [.rdi, .rsp] (fun p s t hs ht r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.1.trans ht.1.symm
    · exact hs.2.trans ht.2.symm) (by taint_decide)

end VG.Proof.MillerRabin.X86_64

end

end

/-! ### `MillerRabin.X86_64.BodyCT`, which this module and modules that import it used -/

section

/-! # Constant time of the saved prepared round body -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.Bignum.X86_64
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64

structure BodyPub where
  B : Addr
  Z : Nat
  w : Nat
  wr : List Region
  sp : Addr

def BodyPre (p : BodyPub) (s : State) : Prop :=
  s.gpr .rsp = p.sp ∧ KW p.B p.wr ∧ MrDims p.B p.Z p.w ∧
    ∃ (mi : BitVec 64) (c bm b : Nat), MrCtx s p.B p.Z p.w mi c bm ∧
      ECtx s.mem p.B p.w c ∧ c % 2 = 1 ∧ 3 ≤ c ∧
      wv s.mem p.B (slot p.w aXm) p.w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * p.w) % c

private def corePub (p : BodyPub) : RPub :=
  ⟨normalizedPub p.B p.Z p.w p.wr, 0, 0, false⟩

private def CoreStage (p : BodyPub) (s : State) : Prop :=
  s.gpr .rsp = p.sp ∧ CorePre (corePub p) s

private theorem normalize_core (p : BodyPub) (s : State) (h : BodyPre p s)
    (hw : s.wr = p.wr) : WP isa (.block normalize) s (CoreStage p) := by
  obtain ⟨hsp, hk, hd, mi, c, bm, b, hc, he, ho, h3, hx⟩ := h
  refine WP.mono (normalize_ok hc.good hd.z) ?_
  rintro t ⟨hm, ht⟩
  obtain ⟨hct, het⟩ := normalized_ctx hc hd he hm ht
  have hz0 : slot p.w 8 ≤ p.Z := hd.z
  have hn : p.B.toNat + p.Z ≤ 2 ^ 64 := hc.good.scr.nowrap
  have hxt : wv t.mem p.B (slot p.w aXm) p.w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * p.w) % c := by
    rw [hm, (normalized_outside s.mem p.B p.w).wv
      (Or.inr (by simp only [slot, hdrBytes]; omega_arith)) (by
        have := slot_le (w := p.w) (show aXm < 8 by decide)
        have := hd.z
        omega_arith)]
    exact hx
  refine ⟨(ht.gpr (by decide)).trans hsp, hk, ?_, hd, mi, c, bm, b, hct, het, hxt, ho, by omega_arith⟩
  have hp := normalized_hp hct.good (ht.2.2.trans hw) hm
  simpa only [corePub, normalizedPub, Nat.zero_add] using hp

private theorem core_pins (M : Mont) (p : BodyPub) (s : State) (h : CoreStage p s) :
    WP isa (seqs (preparedRound M.mm)) s fun t => t.gpr .rdi = p.B ∧ t.gpr .rsp = p.sp := by
  dsimp only [CoreStage, CorePre, corePub, normalizedPub] at h
  obtain ⟨hsp, hk, hp, hd, mi, c, bm, b, hc, he, hx, ho, h1⟩ := h
  have hfit : mrE c < 16 ^ (16 * p.w) := by
    change mrE c < (2 ^ 4) ^ (16 * p.w)
    rw [← Nat.pow_mul, show 4 * (16 * p.w) = 64 * p.w by omega_arith]
    have hn : c < 2 ^ (64 * p.w) := hc.n ▸ wv_lt s.mem p.B (slot p.w aN) p.w
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn)
  exact WP.mono (core_ok M hd hc he ho (by omega_arith) hfit hx)
    fun t ⟨ht, _, _, _, hkeep⟩ => ⟨ht.good.rdi, (hkeep.gpr (by decide)).trans hsp⟩

theorem body_ct (M : Mont) :
    RelCT isa (Two fun p s => BodyPre p s ∧ s.wr = p.wr)
      (VG.Impl.MillerRabin.X86_64.body M.mm) fun _ _ => True := by
  unfold VG.Impl.MillerRabin.X86_64.body
  refine RelCT.seq (two_post (Ψ := CoreStage) ?_ (fun p s h => normalize_core p s h.1 h.2)) ?_
  · refine normalize_ct.mono ?_ (fun _ _ h => h)
    rintro s t ⟨p, hs, ht⟩
    refine ⟨⟨p.B, p.wr, p.w⟩, ?_, ?_⟩
    · obtain ⟨_, hk, _, mi, c, bm, b, hc, _⟩ := hs.1
      refine ⟨hk, hc.good.rdi, hs.2, ?_⟩
      rintro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hc.good.hdr.hw
    · obtain ⟨_, hk, _, mi, c, bm, b, hc, _⟩ := ht.1
      refine ⟨hk, hc.good.rdi, ht.2, ?_⟩
      rintro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hc.good.hdr.hw
  · refine RelCT.seq (two_post (Ψ := fun p s => s.gpr .rdi = p.B ∧ s.gpr .rsp = p.sp)
      ((core_ct M).mono (fun _ _ h => by
          obtain ⟨p, hs, ht⟩ := h
          exact ⟨corePub p, hs.2, ht.2⟩)
        (fun _ _ _ => trivial)) (core_pins M)) ?_
    exact finish_ct.mono (fun _ _ h => by
      obtain ⟨p, hs, ht⟩ := h
      exact ⟨(p.B, p.sp), hs, ht⟩) (fun _ _ h => h)

end VG.Proof.MillerRabin.X86_64

end

end

/-! ### `MillerRabin.X86_64.FrameCT`, which only this module used -/

section

/-! # Constant time through both saved frames -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Impl.MillerRabin.X86_64 VG.Proof.Bignum.X86_64

def FramePre (p : BodyPub) (s : State) : Prop :=
  BodyPre p (entered s) ∧ (entered s).wr = p.wr

private theorem frame_sp {s t : State} (h : Two FramePre s t) : s.gpr .rsp = t.gpr .rsp := by
  obtain ⟨p, hs, ht⟩ := h
  have h1 := hs.1.1
  have h2 := ht.1.1
  rw [entered_rsp] at h1 h2
  bv_omega

theorem frames_ct (M : Mont) : RelCT isa (Two FramePre)
    (.frame (.push saved)
      (.frame (.push [.rbp]) (VG.Impl.MillerRabin.X86_64.body M.mm) (.pop .rbp 1))
      (.pop .r11 13)) fun _ _ => True := by
  apply RelCT.frame (fun _ _ h => frame_sp h)
  apply RelCT.frame (fun a b h => by
    obtain ⟨s, t, hp, rfl, rfl⟩ := h
    rw [pushed_rsp, pushed_rsp, frame_sp hp])
  refine (body_ct M).mono ?_ (fun _ _ h => h)
  rintro a b ⟨u, v, ⟨s, t, ⟨p, hs, ht⟩, rfl, rfl⟩, rfl, rfl⟩
  exact ⟨p, hs, ht⟩

end VG.Proof.MillerRabin.X86_64

end

end

/-! ### `MillerRabin.X86_64.StackRegions`, which only this module used -/

section

/-! # The saved frames provide three disjoint writable regions -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.RsaKeyGen.X86_64

theorem entered_kw {s : State} {B : Addr} {Z : Nat}
    (hw : s.wr = [⟨B, Z⟩]) (hz : 256 ≤ Z) (hn : B.toNat + Z ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨s.gpr .rsp - 120#64, 120⟩ ⟨B, Z⟩) :
    KW B (entered s).wr := by
  have h8 : Region.Disjoint ⟨s.gpr .rsp - 112#64, 8⟩ ⟨B, Z⟩ :=
    hd.sub_left (Offset.sub_below _ (a := 112) (n := 8) (b := 120) (m := 120) (by decide) (by decide))
  have h104 : Region.Disjoint ⟨s.gpr .rsp - 104#64, 104⟩ ⟨B, Z⟩ :=
    hd.sub_left (Offset.sub_below _ (a := 104) (n := 104) (b := 120) (m := 120) (by decide) (by decide))
  have hpair : Region.Disjoint ⟨s.gpr .rsp - 112#64, 8⟩ ⟨s.gpr .rsp - 104#64, 104⟩ := by
    rw [Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 104 ≤ 112)]
    exact Offset.base_disjoint _ (by decide) (by decide)
  refine ⟨⟨s.gpr .rsp - 112#64, 8⟩, ⟨s.gpr .rsp - 104#64, 104⟩, Z,
    ?_, by change 8 ≤ 104; decide, hz, ?_, ?_⟩
  · rw [entered_wr, hw]
    rfl
  · simp [entered_wr, hw, List.pairwise_cons, hpair, h8, h104]
  · simp only [entered_wr, hw, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> dsimp only <;> omega_arith

end VG.Proof.MillerRabin.X86_64

end

end

/-! # The callable's public inputs supply the framed body's context -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaKeyGen VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.MillerRabin.X86_64 VG.Proof.MlKem.X86_64

def inputPub (s : State) : BodyPub :=
  ⟨s.gpr .rdi, (s.gpr .rsi).toNat * 8, Proof.Rsa.Mont.wOf s.mem (s.gpr .rdi),
    [⟨s.gpr .rsp - 112#64, 8⟩, ⟨s.gpr .rsp - 104#64, 104⟩,
      ⟨s.gpr .rdi, (s.gpr .rsi).toNat * 8⟩], s.gpr .rsp - 112#64⟩

/-- `FramePre`, and what the framed body's Montgomery calls need: the
workspace apart from the frames, and every buffer apart from the calls'
return address. -/
def FramePreC (p : BodyPub) (s : State) : Prop :=
  FramePre p s ∧ Region.Disjoint ⟨p.B, p.Z⟩ ⟨p.sp, 112⟩ ∧ Clear (holeN p.sp 2) (entered s)

theorem stage_frame_call_ok {s : State} (h : roundPre s) :
    WP isa (.block stage) s (FramePreC (inputPub s)) := by
  obtain ⟨hdim, bm, hc, he, ho, h3, hx⟩ := initial_ctx h
  obtain ⟨hrd, hwr, hn, hs, hret, hstack, hL, hP⟩ := h
  let B := s.gpr .rdi
  let Z := (s.gpr .rsi).toNat * 8
  let w := Proof.Rsa.Mont.wOf s.mem B
  let c := Proof.Rsa.Mont.numAt s.mem B w 0
  obtain ⟨b, _, hb⟩ := witness_exists (coprime_pow2 ho (64 * w)) hx
  have hX : wv s.mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c := by
    simpa only [VG.Proof.Bignum.powMod_eq, Nat.pow_one] using hb
  have hz : 256 ≤ Z := by
    have := hdr_lt_slot w 8 (show 31 < 32 by decide)
    have hz0 : slot w 8 ≤ Z := hdim.z
    omega_arith
  refine WP.mono (stage_ok hc.good hdim.z) ?_
  rintro t ⟨hm, hv, hk⟩
  have hsp : t.gpr .rsp = s.gpr .rsp := hk.gpr (by decide)
  have hst : 120 ≤ (t.gpr .rsp).toNat := by rw [hsp]; omega_arith
  have hdt128 : Region.Disjoint ⟨t.gpr .rsp - 128#64, 128⟩ ⟨B, Z⟩ := by
    rw [hsp]
    exact hstack
  have hdt : Region.Disjoint ⟨t.gpr .rsp - 120#64, 120⟩ ⟨B, Z⟩ :=
    hdt128.sub_left (Offset.sub_below _ (a := 120) (n := 120) (b := 128) (m := 128) (by decide) (by decide))
  have hd : Region.Disjoint ⟨t.gpr .rsp - 112#64, 112⟩ ⟨B, Z⟩ :=
    hdt.sub_left (Offset.sub_below _ (a := 112) (n := 112) (b := 120) (m := 120) (by decide) (by decide))
  obtain ⟨hct, het⟩ := staged_context hc he hm hk
  have hce := entered_ctx hct hdim hst hd
  have hee := entered_exp het hdim hst hn hd
  have hxe : wv (entered t).mem B (slot w aXm) w = Spec.Rsa.powMod b 1 c * 2 ^ (64 * w) % c := by
    rw [entered_wv hst hn hd (by
      have := slot_le (w := w) (show aXm < 8 by decide)
      have hz0 : slot w 8 ≤ Z := hdim.z
      omega_arith), hm]
    exact hX
  have hw : (entered t).wr = (inputPub s).wr := by
    rw [entered_wr, hk.2.2, hwr, hsp]
    rfl
  have hkw := entered_kw (hk.2.2.trans hwr) hz hn hdt
  have hcl := entered_clear (hk.2.1.trans hrd) (hk.2.2.trans hwr) hdt128
  rw [entered_rsp, hsp] at hcl
  refine ⟨⟨⟨?_, ?_, hdim, _, c, bm, b, hce, hee, ho, h3, hxe⟩, hw⟩, ?_, hcl⟩
  · rw [entered_rsp, hsp]
    rfl
  · rw [hw] at hkw
    exact hkw
  · show Region.Disjoint ⟨B, Z⟩ ⟨s.gpr .rsp - 112#64, 112⟩
    rw [← hsp]
    exact hd.symm

theorem stage_frame_ok {s : State} (h : roundPre s) :
    WP isa (.block stage) s (FramePre (inputPub s)) :=
  WP.mono (stage_frame_call_ok h) fun _ h => h.1

end VG.Proof.MillerRabin.X86_64
