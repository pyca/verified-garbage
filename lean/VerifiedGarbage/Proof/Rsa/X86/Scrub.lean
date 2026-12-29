module

public import VerifiedGarbage.Proof.Rsa.Local
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
import VerifiedGarbage.Proof.Framework.X86.KeepFp
meta import VerifiedGarbage.Proof.Framework.X86.KeepFp

public import VerifiedGarbage.Impl.Rsa.X86.Fn
public import VerifiedGarbage.Impl.Rsa.X86.KeyCheck
public import VerifiedGarbage.Impl.Rsa.X86.KeyCheckRt
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeTop
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeVerified
public import VerifiedGarbage.Proof.Bignum.X86.PrivPre.Instance
public import VerifiedGarbage.Proof.Bignum.X86.PublicArgumentTiming
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeExp
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Slots
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.X86.Taint
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.X86.BatchLaw
public import VerifiedGarbage.Proof.Rsa.X86.CvVerified
public import VerifiedGarbage.Proof.Rsa.X86.KcBuffers
public import VerifiedGarbage.Proof.Rsa.X86.KcInputs
public import VerifiedGarbage.Proof.Rsa.X86.KcLoad
public import VerifiedGarbage.Proof.Rsa.X86.KcResult
public import VerifiedGarbage.Proof.Rsa.X86.KcStart
public import VerifiedGarbage.Proof.Rsa.X86.KcTimeCheck
public import VerifiedGarbage.Proof.Rsa.X86.KeyArrs
public import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Base
public import VerifiedGarbage.Proof.Rsa.X86.Rd.GcdW
public import VerifiedGarbage.Proof.Rsa.X86.Rd.TimingW
public import VerifiedGarbage.Proof.Rsa.X86.RtShape
public import VerifiedGarbage.Proof.Rsa.X86.ScrubOut
public import VerifiedGarbage.Proof.Rsa.X86.WordRt.Time
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
public import VerifiedGarbage.Spec.Rsa.RecoverDet
public import VerifiedGarbage.Spec.RsaKeyGen
public import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Bignum.X86.ArgumentFrame
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.Words
import VerifiedGarbage.Proof.Bignum.X86.ExponentCheckTiming
import VerifiedGarbage.Proof.Bignum.X86.ModulusCheck
import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
import VerifiedGarbage.Proof.Bignum.X86.PublicEntryTiming
import VerifiedGarbage.Proof.Bignum.X86.PublicReturn
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Top
import VerifiedGarbage.Proof.Bignum.X86.PublicSave
import VerifiedGarbage.Proof.Divstep.Alg32
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Rsa.Divstep.OddInput
import VerifiedGarbage.Proof.Rsa.KeyWorkspace
import VerifiedGarbage.Proof.Rsa.Octets
import VerifiedGarbage.Proof.Rsa.X86.GcdBatchRt.Body
import VerifiedGarbage.Proof.Rsa.X86.InvBatchRt.FBody
import VerifiedGarbage.Proof.Rsa.X86.InvParts
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Scalar
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Zero
import VerifiedGarbage.Proof.Rsa.X86.WordRt.Loop
import VerifiedGarbage.Proof.Rsa.X86.WordRt.Mul
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Spec.Rsa
import VerifiedGarbage.Spec.Weierstrass
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Proof.Framework.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Impl.Rsa.X86.Fn
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Rsa.X86.RtShape

/-! ### `Rsa.X86.KcLoads`, which only this module used -/

section

/-! # Initialized RSA key workspace from the caller's byte arrays -/

-- Formerly `VerifiedGarbage/Proof/Rsa/X86/KcLoadList.lean`, which only this module imported.
section

/-! # Importing all key components while preserving the input buffers -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa.X86.KeyRt (kw keep_outside)

def loadValues (g : CallGeometry) (m : Mem) (A : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => A
  | (i, j) :: rest => loadValues g m (upd A j (Spec.Rsa.os2ip (inputBytes g m i))) rest

theorem loadValues_frame {g : CallGeometry} {s : State} {m : Mem} (h : Inputs g s)
    (frame : Outside g.base 0 g.size s.mem m) (A : Nat → Nat) (ls : List (Nat × Nat))
    (hi : ∀ p ∈ ls, 2 * p.1 < scratchArg g.full) :
    loadValues g m A ls = loadValues g s.mem A ls := by
  induction ls generalizing A with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    simp only [loadValues]
    rw [h.inputFrame frame i (hi (i, j) (by simp))]
    exact ih _ (fun p hp => hi p (by simp [hp]))

theorem loadInputs_ok {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g) (A : Nat → Nat)
    (ha : Arrs s.mem g.base (kw (g.args 1).toNat) A (List.range nArr))
    (top : w32 s.mem g.base (arr (kw (g.args 1).toNat) aVD + 4 * kw (g.args 1).toNat) = 0)
    (ls : List (Nat × Nat))
    (hi : ∀ p ∈ ls, 2 * p.1 < scratchArg g.full ∧ p.2 < nArr ∧ p.2 ≠ aVD ∧ A p.2 = 0)
    (nd : (ls.map Prod.snd).Nodup) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.loadInputs g.full ls) s fun t => Inputs g t ∧
      Keep g.base (kw (g.args 1).toNat) (List.range nArr) [] s.mem t.mem ∧
      Arrs t.mem g.base (kw (g.args 1).toNat) (loadValues g s.mem A ls) (List.range nArr) ∧
      w32 t.mem g.base (arr (kw (g.args 1).toNat) aVD + 4 * kw (g.args 1).toNat) = 0 ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  induction ls generalizing s A with
  | nil => exact WP.block_nil ⟨h, Keep.refl _ _ _ _ _, ha, top, Keeps.refl _ _⟩
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    obtain ⟨hii, hj, hjd, hz⟩ := hi (i, j) (by simp)
    simp only [List.map_cons, List.nodup_cons] at nd
    have r := inputsRt h len
    rw [VG.Impl.Rsa.X86.KeyCheckRt.loadInputs, WP.seq_iff]
    refine WP.mono (load_ok h len i hii hj (by rw [ha.get (List.mem_range.mpr hj), hz]))
      fun u ⟨hu, ku, vu, ru⟩ => ?_
    have au : Arrs u.mem g.base (kw (g.args 1).toNat)
        (upd A j (Spec.Rsa.os2ip (inputBytes g s.mem i))) (List.range nArr) :=
      ha.write ku r.ws vu (fun k hk => by
        by_cases e : k = j
        · exact .inl e
        · exact .inr ⟨List.mem_range.mp hk, by simpa using e⟩) (by simp)
    have tu : w32 u.mem g.base (arr (kw (g.args 1).toNat) aVD + 4 * kw (g.args 1).toNat) = 0 := by
      rw [ku.word (by unfold S; omega_using []) (by simpa using hjd) (by simp) (r.ws.fit64 (by decide)), top]
    refine WP.mono (ih hu _ au tu (fun p hp => ?_) nd.2) fun t ⟨ht, kt, valuesT, tt, rt⟩ => ?_
    · obtain ⟨a, b, c, d⟩ := hi p (by simp [hp])
      have ne : p.2 ≠ j := fun e => nd.1 (by rw [← e]; exact List.mem_map_of_mem hp)
      exact ⟨a, b, c, by rw [upd_ne _ _ ne, d]⟩
    have frame := keep_outside r.ws ku (by simpa using hj) (by simp)
    rw [loadValues_frame h frame _ ps (fun p hp => (hi p (by simp [hp])).1)] at valuesT
    exact ⟨ht, (ku.mono (by simpa using hj) (by simp)).trans kt, valuesT, tt, ru.trans rt⟩
end VG.Proof.Rsa.X86.KeyCheck
end

end

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa.X86.KeyRt (kw zeroArrays_ok)

def geometry (g : CallGeometry) : Geo := ⟨g.base, g.size, (g.args 1).toNat, g.full, 0⟩

def numbers (g : CallGeometry) (m : Mem) : Vals :=
  let v := fun i => Spec.Rsa.os2ip (inputBytes g m i)
  ⟨v 0, v 1, v (if g.full then 3 else 2), v (if g.full then 4 else 3),
    v (if g.full then 5 else 4), v (if g.full then 6 else 5), v (if g.full then 7 else 6),
    if g.full then v 2 else 0⟩

theorem inputs_fit (full : Bool) : ∀ p ∈ inputs full,
    2 * p.1 < scratchArg full ∧ p.2 < nArr ∧ p.2 ≠ aVD ∧ (fun _ => 0 : Nat → Nat) p.2 = 0 := by
  cases full <;> decide

theorem inputs_nodup (full : Bool) : ((inputs full).map Prod.snd).Nodup := by cases full <;> decide

theorem loaded_values (g : CallGeometry) (m : Mem) :
    loadValues g m (fun _ => 0) (inputs g.full) = vals (numbers g m) := by
  funext j
  -- which array `j` is, once: `split` on both sides' nested `if`s visited every combination
  have hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      (j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 9) := by omega
  cases e : g.full <;>
    simp only [inputs, e, Bool.false_eq_true, ite_false, ite_true,
      List.cons_append, List.nil_append, loadValues, numbers, vals, upd,
      aN, aE, aD, aP, aQ, aDP, aDQ, aQI] <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ <;>
    first
      | (simp only [↓reduceIte, Nat.reduceEqDiff]; done)
      | simp only [h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]

/-- An input's length argument bounds it. -/
theorem argLen_ok {g : CallGeometry} {t : State} (h : Inputs g t) (m : Mem) {i a : Nat}
    (hi : 2 * i < scratchArg g.full) (ha : 2 * i + 1 = a) (ha' : a < scratchArg g.full + 2) :
    ∃ b, 1 ≤ b ∧ b ≤ 1024 ∧ Spec.Rsa.os2ip (inputBytes g m i) < 2 ^ (8 * b) ∧
      VG.Proof.Bignum.X86.CallArgument t g.base g.size a (BitVec.ofNat 32 b) := by
  have pos := h.inputPositive _ hi
  have bound := h.inputBound _ hi
  have up := h.upper
  simp only [CallGeometry.buffer, ha] at pos bound
  refine ⟨(g.args a).toNat, pos, by omega_using [up, bound], ?_, ?_⟩
  · have lt := VG.Proof.Bignum.os2ip_lt (inputBytes g m i)
    have ln : (inputBytes g m i).length = (g.args a).toNat := by
      rw [inputBytes, VG.Proof.Bignum.bytesAt_length]; simp only [CallGeometry.buffer, ha]
    rw [ln, VG.Proof.Bignum.pow256_eq] at lt
    exact lt
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h.arguments _ ha'

/-- `q`'s length argument bounds `q`. -/
theorem qLen_ok {g : CallGeometry} {t : State} (h : Inputs g t) (m : Mem) :
    ∃ a, 1 ≤ a ∧ a ≤ 1024 ∧ (numbers g m).q < 2 ^ (8 * a) ∧
      VG.Proof.Bignum.X86.CallArgument t g.base g.size (qLenArg g.full) (BitVec.ofNat 32 a) :=
  argLen_ok h m (i := if g.full then 4 else 3) (by cases g.full <;> decide) (by cases g.full <;> rfl)
    (by cases g.full <;> decide)

/-- `p`'s length argument bounds `p`. -/
theorem pLen_ok {g : CallGeometry} {t : State} (h : Inputs g t) (m : Mem) :
    ∃ a, 1 ≤ a ∧ a ≤ 1024 ∧ (numbers g m).p < 2 ^ (8 * a) ∧
      VG.Proof.Bignum.X86.CallArgument t g.base g.size (VG.Impl.Rsa.X86.KeyCheckRt.pLenArg g.full)
        (BitVec.ofNat 32 a) :=
  argLen_ok h m (i := if g.full then 3 else 2) (by cases g.full <;> decide) (by cases g.full <;> rfl)
    (by cases g.full <;> decide)

/-- The stack arguments the chain's call stays below, from those the function reads. -/
theorem rtTop_of_span {full : Bool} {s : State}
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan full ≤ 2 ^ 32) :
    VG.Proof.Rsa.X86.KeyRt.RtTop (VG.Impl.Rsa.X86.KeyCheckRt.lay full) s := by
  unfold VG.Proof.Rsa.X86.KeyRt.RtTop
  simp only [VG.Proof.Rsa.X86.KeyCheck.argSpan, VG.Impl.Rsa.X86.KeyCheckRt.lay] at fit ⊢
  constructor <;> omega_using [fit]

/-- `Inputs.after`, through a run that also stores the return addresses of a call and of the call it
makes below `esp`. -/
theorem Inputs.afterR {g : CallGeometry} {s t : State} {regs : List Reg} (h : Inputs g s)
    (rest : Keeps regs s t) (di : .edi ∉ regs) (sp : .esp ∉ regs)
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32)
    (frame : Frame (g.writes ++ [⟨(s.gpr .esp - 4).setWidth 64, 4⟩, ⟨(s.gpr .esp - 4 - 4).setWidth 64, 4⟩])
      s.mem t.mem) : Inputs g t := by
  have sp8 : 8 ≤ (s.gpr .esp).toNat := by have := h.ws.workspace.stk.1; omega_using [this]
  refine ⟨h.ws.rest rest di sp, h.lower, h.upper, ?_, ?_, h.inputPositive, h.inputBound,
    h.inputFit, ?_, h.inputApart, by rw [rest.1 _ sp]; exact h.room⟩
  · refine fun i hi => (h.arguments i hi).frame rest sp frame fun r hr => ?_
    simp only [VG.Proof.Rsa.X86.KeyCheck.argSpan] at fit
    rcases List.mem_append.mp hr with hr | hr
    · exact h.stackApart i hi r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact VG.Proof.Rsa.X86.KeyRt.stackArg_ret (by omega_using [sp8]) (by omega_using [fit, hi])
      · exact stackArg_ret4 sp8 (by omega_using [fit, hi])
  · intro i hi r hr
    rw [show VG.Proof.Dsa.X86.stackAddress t i = VG.Proof.Dsa.X86.stackAddress s i by
      simp only [VG.Proof.Dsa.X86.stackAddress, rest.1 _ sp]]
    exact h.stackApart i hi r hr
  · intro j hj; rw [rest.2.1, rest.2.2]; exact h.inputRead j hj

/-- A frame of the body's arrays and header words and return addresses, as one of the bytes from
16 on of the working space and the return addresses. -/
theorem keepS_body {B : Addr} {Z w k : Nat} {js ds : List Nat} {sp : BitVec 32} {m m' : Mem}
    (header : hdr ≤ Z) (h : KeepS B w js ds sp k m m') (hj : ∀ j ∈ js, arr w j + S w ≤ Z)
    (hd : ∀ d ∈ ds, 16 ≤ d ∧ d + 4 ≤ hdr) : VG.Proof.Mont.Outs B ((16, Z - 16) :: rets B sp k) m m' := by
  intro a ha
  apply h a
  intro r hr
  have h16 := ha _ (List.mem_cons_self ..)
  rcases List.mem_append.mp hr with hr | hr
  · simp only [ranges, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨j, jm, rfl⟩ | ⟨d, dm, rfl⟩
    · have bound := hj j jm
      have lower : hdr ≤ arr w j := Nat.le_add_right _ _
      dsimp only at h16 ⊢
      unfold hdr at header lower
      omega_using [h16, bound, lower, header]
    · have bound := hd d dm
      dsimp only at h16 ⊢
      unfold hdr at bound header
      omega_using [header, h16, bound]
  · exact ha _ (List.mem_cons_of_mem _ hr)

theorem loads_ok {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g)
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.loads g.full) s fun t => Inputs g t ∧
      BodyIn (geometry g) (numbers g s.mem) t ∧
      Outside g.base 16 (g.size - 16) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have r := inputsRt h len
  have header := r.ws.hdr_le
  have fits := r.ws.fits
  have nw := r.ws.workspace.nowrap
  have kwEq : kw (g.args 1).toNat = 2 * g.n := by rw [len.width]
  unfold VG.Impl.Rsa.X86.KeyCheckRt.loads
  rw [WP.seq_iff]
  refine WP.mono (zeroArrays_ok r (n := nArr) (by decide) (by decide)) fun z ⟨rz, oz, zeros, kz⟩ => ?_
  have a0 : arr (kw (g.args 1).toNat) 0 = hdr := by simp [arr]
  have fitsN : hdr + 4 * (nArr * (kw (g.args 1).toNat + 2)) ≤ g.size := by
    simp only [arr, S] at fits; rw [Nat.mul_left_comm] at fits; exact fits
  rw [a0] at oz
  have Oz : Outside g.base 0 g.size s.mem z.mem := oz.mono (Nat.zero_le _) (by omega_using [fitsN])
  have Bz : Outside g.base 16 (g.size - 16) s.mem z.mem := oz.mono (by unfold hdr; omega_using []) (by unfold hdr at *; omega_using [fitsN])
  have hz := h.after (kz.mono (rs' := [.eax, .ecx, .edx, .ebp]) (by decide)) (by decide) (by decide) (h.scratchFrame Oz)
  have az : Arrs z.mem g.base (kw (g.args 1).toNat) (fun _ => 0) (List.range nArr) := by
    intro j hj
    have part := VG.Proof.Rsa.KeyWorkspace.val32_zero_part (zeros j (List.mem_range.mp hj))
      (a := 0) (c := kw (g.args 1).toNat) (by omega_using [])
    simpa only [Nat.mul_zero, Nat.add_zero] using part
  have tz : w32 z.mem g.base (arr (kw (g.args 1).toNat) aVD + 4 * kw (g.args 1).toNat) = 0 := by
    have part := VG.Proof.Rsa.KeyWorkspace.val32_zero_part (zeros aVD (by decide))
      (a := kw (g.args 1).toNat) (c := 1) (by omega_using [])
    simpa only [val32, Nat.mul_zero, Nat.add_zero] using part
  refine WP.mono (loadInputs_ok hz len _ az tz (inputs g.full) (inputs_fit _) (inputs_nodup _))
    fun t ⟨ht, kt, vt, tt, rt⟩ => ?_
  rw [loadValues_frame h Oz _ _ (fun p hp => (inputs_fit _ p hp).1), loaded_values] at vt
  have kt' : Keep g.base (2 * g.n) (List.range nArr) [] z.mem t.mem := by rw [← kwEq]; exact kt
  have K : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := (kz.mono (by decide)).trans rt
  exact ⟨ht, ⟨inputsRt ht len, vt, tt, qLen_ok ht s.mem, pLen_ok ht s.mem,
      rtTop_of_span (by rw [K.1 .esp (by decide)]; exact fit), ht.room⟩,
    Bz.trans (hz.keepBody kt' (fun j hj => List.mem_range.mp hj) (by simp)), K⟩
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcInstalled`, which only this module used -/

section

/-! # Install key-check call resources after saving the caller's registers -/

-- Formerly `VerifiedGarbage/Proof/Rsa/X86/KcEntry.lean`, which only this module imported.
section

/-! # Establishing the arithmetic workspace while preserving the caller ABI -/

section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.X86.Spill VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Bignum.X86 VG.Proof.Bignum.X86

theorem entry_ok (full : Bool) {s : State} {base : Addr} {size : Nat} {ptr : BitVec 32}
    (read : readSrc s (.mem (PublicFn.argument (VG.Impl.Rsa.X86.KeyCheck.scratchArg full))) = some ptr)
    (hb : ptr.setWidth 64 = base) (hf : ptr.toNat + size ≤ 2 ^ 32) (hz : 16 ≤ size)
    (hw : (⟨base, size⟩ : Region) ∈ s.wr) (stk : StkOkD 24 (s.gpr .esp) base size) :
    WP isa (.block (VG.Impl.Rsa.X86.KeyCheck.entry full)) s fun t =>
      Scr t base size ∧ Saved t.mem (off base) s.gpr PublicFn.savedRegisters ∧
      Keeps [.eax, .edi] s t ∧ Outside base 0 size s.mem t.mem := by
  unfold VG.Impl.Rsa.X86.KeyCheck.entry
  simp only [List.singleton_append]
  refine wp_movS read fun u U _ => ?_
  refine WP.block_append (WP.mono (entrySave_ok (base := base) (size := size) (by rw [U.gpr]; exact hb)
    (by rw [U.gpr]; exact hf) hz (by rw [U.wr]; exact hw)) fun v ⟨G, Rd, Wr, S, F⟩ => ?_)
  refine wp_movS rfl fun t T _ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [T.gpr, G, U.gpr]; exact hb
    · rw [T.wr, Wr, U.wr]; exact hw
    · rw [← hb, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ptr.isLt (by decide))]
      exact hf
    · rw [T.other _ (by decide), G, U.other _ (by decide)]
      exact stk.mono (by decide)
  · intro p hp
    rw [T.mem, S p hp]
    have H : p.1 ≠ .eax := by
      simp only [PublicFn.savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    exact U.other _ H
  · refine ⟨?_, ?_, ?_⟩
    · intro reg hr
      rw [T.other reg (by intro H; subst reg; exact hr (by simp)), G]
      exact U.other reg (by intro H; subst reg; exact hr (by simp))
    · rw [T.rd, Rd, U.rd]
    · rw [T.wr, Wr, U.wr]
  · intro a ha
    rw [T.mem]
    have H : ¬ InRegions [⟨base, size⟩] a 1 := by
      simp only [InRegions, List.mem_singleton, exists_eq_left, Region.Contains]
      change ¬ (ofs base a + 1 ≤ size)
      omega
    exact (F a (by intro reg hreg hcontains; exact H ⟨reg, hreg, hcontains⟩)).trans (congrFun U.mem a)

end VG.Proof.Rsa.X86.KeyCheck
end

end

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum.X86 VG.Proof.Rsa.X86.Keys
open VG.Impl.Bignum.X86 VG.Impl.Rsa.X86.KeyCheck

theorem installed_ok {full : Bool} {s : State} (a : ABI full s) :
    WP isa (.block (entry full)) s fun t => Inputs (caller full s) t ∧
      Spill.Saved t.mem (off (caller full s).base) s.gpr PublicFn.savedRegisters ∧
      Keeps [.eax, .edi] s t ∧ Outside (caller full s).base 0 (caller full s).size s.mem t.mem := by
  refine WP.mono (entry_ok full (base := (caller full s).base) (ptr := arg s (scratchArg full))
    (a.stackArgument (by omega_using [] : scratchArg full < scratchArg full + 2)).readSrc
    rfl a.scratchBound (by have := a.used; omega_using [this]) (by rw [a.wr]; simp) a.stack)
    fun t ⟨sc, saved, k, o⟩ => ?_
  refine ⟨?_, saved, k, o⟩
  have w := a.width
  refine ⟨⟨sc, a.space, by omega_using [w], by omega_using [w]⟩, w.1, w.2.1, ?_, ?_,
    (fun i hi => (a.inputLength hi).1), (fun i hi => (a.inputLength hi).2),
    (fun i hi => a.inputFit hi), ?_, ?_, by rw [k.1 .esp (by decide)]; exact a.stack⟩
  · intro i hi
    exact (CallArgument.mk (a.stackArgument hi) rfl).keep k (by decide) o
  · intro i hi r hr
    rw [show stackAddress t i = stackAddress s i by simp only [stackAddress, k.1 .esp (by decide)]]
    exact a.stackApart hi hr
  · intro i hi
    rw [k.2.1, k.2.2]
    exact ⟨_, List.mem_append_left _ (a.inputMember hi), Region.contains_self _ _⟩
  · intro i hi r hr
    simp only [CallGeometry.writes, List.mem_singleton] at hr
    subst r
    exact a.inApart _ (a.inputMember hi)
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcBounds`, which only this module used -/

section

/-! # The signature's byte-length bounds imply the arithmetic factor bounds -/

-- Formerly `VerifiedGarbage/Proof/Rsa/KeyByteBounds.lean`, which only this module imported.
section

/-! # A factor shorter than the modulus leaves room for modular addition -/

section
namespace VG.Proof.Rsa
open VG

theorem short_factor_bounds {bs : List Byte} {k w : Nat} (short : bs.length < k) (fits : k ≤ 4 * w) :
    Spec.Rsa.os2ip bs < 256 ^ (k - 1) ∧
    2 * Spec.Rsa.os2ip bs ≤ 2 ^ (32 * w) ∧ Spec.Rsa.os2ip bs < 2 ^ (32 * w) := by
  have value := lt_of_os2ip bs
  have small : 256 ^ bs.length ≤ 256 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have room : 2 * 256 ^ bs.length ≤ 2 ^ (32 * w) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨Nat.lt_of_lt_of_le value small, by omega, by omega⟩
end VG.Proof.Rsa
end

end

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum.X86
open VG.Impl.Rsa.X86.KeyCheck

theorem ABI.numberBounds {full : Bool} {s : State} (a : ABI full s) (m : Mem) :
    Bounds (geometry (caller full s)) (arg s 1).toNat (numbers (caller full s) m) := by
  have width : (arg s 1).toNat ≤ 4 * (2 * (caller full s).n) := by have := a.width.2.2; omega_using [this]
  have pLen : (inputBytes (caller full s) m (if full then 3 else 2)).length < (arg s 1).toNat := by
    rw [inputBytes, VG.Proof.Bignum.bytesAt_length]
    cases full <;> exact a.pSmall
  have qLen : (inputBytes (caller full s) m (if full then 4 else 3)).length < (arg s 1).toNat := by
    rw [inputBytes, VG.Proof.Bignum.bytesAt_length]
    cases full <;> exact a.qSmall
  have p := VG.Proof.Rsa.short_factor_bounds pLen width
  have q := VG.Proof.Rsa.short_factor_bounds qLen width
  exact ⟨p.1, q.1, p.2.1, q.2.1⟩

theorem numbers_entry {full : Bool} {s : State} {m : Mem} (a : ABI full s)
    (o : Outside (caller full s).base 0 (caller full s).size s.mem m) :
    numbers (caller full s) m = numbers (caller full s) s.mem := by
  have same (i : Nat) (hi : 2 * i < scratchArg full) :
      inputBytes (caller full s) m i = inputBytes (caller full s) s.mem i :=
    VG.Proof.Bignum.scratch_bytes o
      (by have := (a.inputLength hi).2; have := a.width.2.1; omega_arith)
      (a.inApart _ (a.inputMember hi))
  cases full
  · simp only [numbers, show (caller false s).full = false from rfl, Bool.false_eq_true, ite_false]
    rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
      same 4 (by decide), same 5 (by decide), same 6 (by decide)]
  · simp only [numbers, show (caller true s).full = true from rfl, ite_true]
    rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
      same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcBodyPublic`, which only this module used -/

section

/-! ### `Rsa.X86.KcPublic`, which this module and modules that import it used -/

section

/-! # Public modulus and exponent validation for both key-check APIs -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum VG.Proof.Bignum.X86
open VG.Impl.Rsa.X86.KeyCheck

theorem modulus_ok {g : CallGeometry} {s : State} (h : Inputs g s)
    (lo : 64 ≤ (g.args 1).toNat) (hi : (g.args 1).toNat ≤ 1024) :
    WP isa (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 0))
      (.block VG.Impl.Bignum.X86.modulusCheck)) s fun t =>
      t.zf = some (Spec.Rsa.modulusValid (numbers g s.mem).n (g.args 1).toNat) ∧
      t.mem = s.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have zero : 2 * 0 < scratchArg g.full := by cases g.full <;> decide
  refine WP.seq (WP.mono (argumentPair_ok (d := .esi) (by decide) (by decide)
    (h.arguments 0 (by cases g.full <;> decide)).readSrc
    (h.arguments 1 (by cases g.full <;> decide)).readSrc) fun u ⟨p, c, m, r⟩ => ?_)
  refine WP.mono (modulusCheck_ok u lo hi (by rw [p]; exact h.inputFit 0 zero)
    (by rw [p, r.2.1, r.2.2]; exact h.inputRead 0 zero)
    (by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using c)) fun t ⟨z, mt, rt⟩ => ?_
  rw [p, m] at z
  exact ⟨z, mt.trans m, (r.mono (by decide)).trans (rt.mono (by decide))⟩

theorem exponent_ok {g : CallGeometry} {s : State} (h : Inputs g s) :
    WP isa (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 2)) VG.Impl.Bignum.X86.exponentCheck) s
      fun t => t.gpr .eax = BitVec.ofNat 32 (Spec.Rsa.exponentValid (numbers g s.mem).e).toNat ∧
        t.mem = s.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have one : 2 * 1 < scratchArg g.full := by cases g.full <;> decide
  refine WP.seq (WP.mono (argumentPair_ok (d := .esi) (by decide) (by decide)
    (h.arguments 2 (by cases g.full <;> decide)).readSrc
    (h.arguments 3 (by cases g.full <;> decide)).readSrc) fun u ⟨p, c, m, r⟩ => ?_)
  refine WP.mono (exponentCheck_ok u (eb := inputBytes g s.mem 1)
    (by rw [inputBytes, bytesAt_length]; exact h.inputPositive 1 one)
    (by rw [inputBytes, bytesAt_length]; exact (g.args 3).isLt)
    (by rw [inputBytes, bytesAt_length]; exact h.inputFit 1 one)
    (by rw [inputBytes, bytesAt_length, r.2.1, r.2.2]; exact h.inputRead 1 one)
    (by intro i hi; rw [m]; simp only [inputBytes, Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range]; rfl)
    p (by rw [inputBytes, bytesAt_length]; simpa only [CallGeometry.buffer, BitVec.ofNat_toNat, BitVec.setWidth_eq] using c)) fun t ⟨v, mt, rt⟩ => ?_
  exact ⟨v, mt.trans m, (r.mono (by decide)).trans (rt.mono (by decide))⟩

theorem failure_ok {g : CallGeometry} {s : State} (h : Inputs g s) :
    WP isa failure s fun t => Inputs g t ∧ t.gpr .eax = 0 ∧ t.mem = s.mem ∧ Keeps [.eax] s t := by
  refine wp_movS rfl fun t T _ => WP.block_nil ?_
  exact ⟨h.after T.keeps (by decide) (by decide) (by rw [T.mem]; exact Frame.refl _ _), T.gpr, T.mem, T.keeps⟩

theorem invalid_modulus (full : Bool) (k : Nat) (v : Vals) (h : Spec.Rsa.modulusValid v.n k = false) :
    validity full k v = false := by
  cases full <;> simp only [validity, Bool.false_eq_true, ite_false, ite_true,
    Spec.Rsa.keyValid, Spec.Rsa.crtKeyValid, h, Bool.false_and]

theorem invalid_exponent (full : Bool) (k : Nat) (v : Vals) (h : Spec.Rsa.exponentValid v.e = false) :
    validity full k v = false := by
  cases full <;> simp only [validity, Bool.false_eq_true, ite_false, ite_true,
    Spec.Rsa.keyValid, Spec.Rsa.crtKeyValid, h, Bool.and_false, Bool.false_and]
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcSized`, which this module and modules that import it used -/

section

/-! # Complete key validation at the selected public word width -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck
open VG.Proof.Rsa.X86.Keys

theorem sized_ok {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g)
    (b : Bounds (geometry g) (g.args 1).toNat (numbers g s.mem))
    (hm : Spec.Rsa.modulusValid (numbers g s.mem).n (g.args 1).toNat = true)
    (he : Spec.Rsa.exponentValid (numbers g s.mem).e = true)
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.sized g.full) s fun t => Inputs g t ∧
      t.gpr .eax = BitVec.ofNat 32 (validity g.full (g.args 1).toNat (numbers g s.mem)).toNat ∧
      VG.Proof.Mont.Outs g.base ((16, g.size - 16) :: rets g.base (t.gpr .esp) 0) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have kwEq : VG.Proof.Rsa.X86.KeyRt.kw (g.args 1).toNat = 2 * g.n := by rw [len.width]
  unfold VG.Impl.Rsa.X86.KeyCheckRt.sized
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (loads_ok h len fit) fun u ⟨hu, bu, fu, ru⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (checks_ok bu rfl b hm he) fun v ⟨A, live, hv⟩ => ?_
  have espU : u.gpr .esp = s.gpr .esp := ru.1 .esp (by decide)
  have espV : v.gpr .esp = u.gpr .esp := hv.rest.1 .esp (by decide)
  have hdZ := bu.ws.ws.hdr_le
  have F := hv.keep.frame bu.ws.retFar (Scr.ret_far4 bu.ws.ws.workspace)
    (fun j hj => bu.ws.ws.arr_fit (List.mem_range.mp hj)) (fun d hd => Nat.le_trans (bodySlots_hdr d hd) hdZ)
  have body := keepS_body hdZ hv.keep (fun j hj => bu.ws.ws.arr_fit (List.mem_range.mp hj)) (by decide)
  have iv := hu.afterR hv.rest (by decide) (by decide) (by rw [espU]; exact fit) F
  refine wp_movS (readSrc_sc iv.ws.workspace (by have := iv.ws.hdr_le; unfold sMask hdr at *; omega_using [this]))
    fun t T _ => WP.block_nil ?_
  refine ⟨iv.after T.keeps (by decide) (by decide) (by rw [T.mem]; exact Frame.refl _ _), ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [T.gpr]
    change slot v.mem (geometry g).B sMask = _
    rw [hv.mask, show (geometry g).full = g.full from rfl]; cases validity g.full (g.args 1).toNat (numbers g s.mem) <;> rfl
  · rw [T.mem, T.keeps.1 .esp (by decide), espV]
    intro x hx
    exact (body x hx).trans (fu x (hx _ (List.mem_cons_self ..)))
  · exact ru.trans ((hv.rest.mono (by decide)).trans (T.keeps.mono (by decide)))
/-- The checks run, whatever the numbers. -/
theorem bodies_ok {g : Geo} {v : Vals} {s : State} (h : BodyIn g v s) (hg : g.k = 0) :
    WP isa (if g.full then VG.Impl.Rsa.X86.KeyCheckRt.keyBody g.full else VG.Impl.Rsa.X86.KeyCheckRt.crtBody g.full) s
      fun t => ∃ A live c, Stg g s A live c t := by
  obtain ⟨B, Z, len, full, depth⟩ := g
  cases full
  · exact WP.mono (crtBody_ok h hg) fun _ ⟨_, _, _, _, A, live, ht⟩ => ⟨A, live, _, ht⟩
  · exact WP.mono (keyBody_ok h hg) fun _ ⟨_, _, _, _, _, _, _, A, live, ht⟩ => ⟨A, live, _, ht⟩

/-- `sized` runs from `Inputs`, whatever the numbers. -/
theorem sized_wp {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g)
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.sized g.full) s fun t => Inputs g t := by
  unfold VG.Impl.Rsa.X86.KeyCheckRt.sized
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (loads_ok h len fit) fun u ⟨hu, bu, _, ru⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (bodies_ok bu rfl) fun v ⟨A, live, c, hv⟩ => ?_
  have espU : u.gpr .esp = s.gpr .esp := ru.1 .esp (by decide)
  have F := hv.keep.frame bu.ws.retFar (Scr.ret_far4 bu.ws.ws.workspace)
    (fun j hj => bu.ws.ws.arr_fit (List.mem_range.mp hj)) (fun d hd => Nat.le_trans (bodySlots_hdr d hd) bu.ws.ws.hdr_le)
  have iv := hu.afterR hv.rest (by decide) (by decide) (by rw [espU]; exact fit) F
  refine wp_movS (readSrc_sc iv.ws.workspace (by have := iv.ws.hdr_le; unfold sMask hdr at *; omega_using [this]))
    fun t T _ => WP.block_nil ?_
  exact iv.after T.keeps (by decide) (by decide) (by rw [T.mem]; exact Frame.refl _ _)

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # Public rejection branches and full key validation have the same result contract -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum.X86
open VG.Impl.Rsa.X86.KeyCheck

def Post (g : CallGeometry) (m : Mem) (t : State) : Prop := Inputs g t ∧
  t.gpr .eax = BitVec.ofNat 32 (validity g.full (g.args 1).toNat (numbers g m)).toNat ∧
  VG.Proof.Mont.Outs g.base ((16, g.size - 16) :: rets g.base (t.gpr .esp) 0) m t.mem

theorem checkExponent_ok {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g)
    (b : Bounds (geometry g) (g.args 1).toNat (numbers g s.mem))
    (hm : Spec.Rsa.modulusValid (numbers g s.mem).n (g.args 1).toNat = true)
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.checkExponent g.full) s fun t => Post g s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  unfold VG.Impl.Rsa.X86.KeyCheckRt.checkExponent
  refine WP.seq (WP.mono (exponent_ok h) fun u ⟨value, memU, restU⟩ => ?_)
  refine WP.seq (WP.mono (exponentFlag_ok _ value) fun v ⟨flag, memV, restV⟩ => ?_)
  have mem : v.mem = s.mem := memV.trans memU
  have rest := restU.trans (restV.mono (by decide))
  have hv := h.after rest (by decide) (by decide) (by rw [mem]; exact Frame.refl _ _)
  refine WP.ite (!Spec.Rsa.exponentValid (numbers g s.mem).e) flag ?_ ?_
  · intro bad
    have invalid : Spec.Rsa.exponentValid (numbers g s.mem).e = false := by simpa using bad
    refine WP.mono (failure_ok hv) fun t ⟨ht, zero, mt, rt⟩ => ?_
    refine ⟨⟨ht, ?_, ?_⟩, rest.trans (rt.mono (by decide))⟩
    · rw [invalid_exponent _ _ _ invalid]; exact zero
    · rw [mt, mem]; exact VG.Proof.Mont.Outs.refl _ _ _
  · intro good
    have accepted : Spec.Rsa.exponentValid (numbers g s.mem).e = true := by simpa using good
    refine WP.mono (sized_ok hv len (mem ▸ b) (mem ▸ hm) (mem ▸ accepted)
      (by rw [rest.1 .esp (by decide)]; exact fit))
      fun t ⟨ht, value, frame, rt⟩ => ?_
    exact ⟨⟨ht, mem ▸ value, mem ▸ frame⟩, rest.trans rt⟩

theorem body_ok {g : CallGeometry} {s : State} (h : Inputs g s) (len : Lengths g)
    (b : Bounds (geometry g) (g.args 1).toNat (numbers g s.mem))
    (fit : (s.gpr .esp).toNat + VG.Proof.Rsa.X86.KeyCheck.argSpan g.full ≤ 2 ^ 32) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.body g.full) s fun t => Post g s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  unfold VG.Impl.Rsa.X86.KeyCheckRt.body
  refine WP.seq (WP.mono (modulus_ok h len.lower len.upper) fun u ⟨flag, mem, rest⟩ => ?_)
  have hu := h.after rest (by decide) (by decide) (by rw [mem]; exact Frame.refl _ _)
  refine WP.ite (Spec.Rsa.modulusValid (numbers g s.mem).n (g.args 1).toNat) flag ?_ ?_
  · intro accepted
    refine WP.mono (checkExponent_ok hu len (mem ▸ b) (mem ▸ accepted)
      (by rw [rest.1 .esp (by decide)]; exact fit)) fun t ⟨post, rt⟩ => ?_
    exact ⟨mem ▸ post, rest.trans rt⟩
  · intro rejected
    refine WP.mono (failure_ok hu) fun t ⟨ht, zero, mt, rt⟩ => ?_
    refine ⟨⟨ht, ?_, ?_⟩, rest.trans (rt.mono (by decide))⟩
    · rw [invalid_modulus _ _ _ rejected]; exact zero
    · rw [mt, mem]; exact VG.Proof.Mont.Outs.refl _ _ _
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcPair`, which only this module used -/

section

/-! # Relate CRT calls with equal public pointers, lengths, and stack position -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum.X86 VG.Proof.Dsa.X86

structure Pair (g : CallGeometry) (s t : State) : Prop where
  left : Inputs g s
  right : Inputs g t
  sp : s.gpr .esp = t.gpr .esp

theorem Pair.agree {g : CallGeometry} {s t : State} (h : Pair g s t) :
    VG.X86.Taint.Agree argumentTaint s t := by
  apply agree_regs (rs := [.edi, .esp])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact BitVec.eq_of_toNat_eq (h.left.ws.workspace.edi_toNat.trans h.right.ws.workspace.edi_toNat.symm)
  · exact h.sp

theorem Pair.workspace {g : CallGeometry} {s t : State} (h : Pair g s t) :
    VG.X86.Taint.Agree (VG.Proof.Mont.X86.Dynamic.workspaceTaint false) s t := by
  apply agree_regs
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact h.agree.rf.1 _ (by decide)

theorem Pair.after {g : CallGeometry} {s t u v : State} {regs : List Reg} (h : Pair g s t)
    (hu : Inputs g u) (hv : Inputs g v) (ku : Keeps regs s u) (kv : Keeps regs t v)
    (sp : .esp ∉ regs) : Pair g u v :=
  ⟨hu, hv, (ku.1 _ sp).trans (h.sp.trans (kv.1 _ sp).symm)⟩

theorem Pair.keepMem {g : CallGeometry} {s t u v : State} {regs : List Reg} (h : Pair g s t)
    (ks : Keeps regs s u) (kt : Keeps regs t v) (di : .edi ∉ regs) (sp : .esp ∉ regs)
    (ms : u.mem = s.mem) (mt : v.mem = t.mem) : Pair g u v :=
  h.after (h.left.after ks di sp (by rw [ms]; exact Frame.refl _ _))
    (h.right.after kt di sp (by rw [mt]; exact Frame.refl _ _)) ks kt sp

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcOperationTiming`, which only this module used -/

section

/-! ### `Rsa.X86.KcBodyTiming`, which only this module used -/

section

/-! ### `Rsa.X86.KcBranchTiming`, which only this module used -/

section

/-! ### `Rsa.X86.KcTime`, which only this module used -/

section

/-! # The traces of the checks of an RSA key on i686

The runs are related piece by piece: what the taint analysis checks with
the arguments, `edi` and `esp` public (`τV`), from states that keep them
(`Run`), and the loops counted in the header by `WordRt`'s relations. Up to
the guard, each run's values are known (`Stg`); the guard, of the arguments
and `n`'s top word, is the same in both runs when their `n` is; after it,
each piece keeps only the frame (`Fm`).
-/

/-! ## Once the modulus and exponent are accepted

The width is read from the arguments on the stack, so the taint analysis
takes them public with `edi` and `esp` (`τV`, `sizedCheck`), from states whose
permissions are narrowed to the working space, apart from the arguments
(`ArgsOk`); runs of `sized` from the states themselves leak the same traces
(`sizedNarrow_relCT`).
-/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck VG.Impl.Rsa.X86.KeyCheckRt
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa.X86.WordRt (MLen wq mw Bal Top top_iff val32_low sub0_beq exec_seqs_append RelCT.seqs_append RelCT.seqs_cons RelCT.seqs_all relLift)

/-! ## Runs -/

/-- The return address and the arguments, and the 8 bytes below them that two calls deep use, lie
apart from every writable region. -/
def ArgsOk (full : Bool) (s : State) : Prop :=
  ((s.gpr .esp).toNat + argSpan full ≤ 2 ^ 32 ∧
    ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64, argSpan full⟩ r) ∧
    8 ≤ (s.gpr .esp).toNat ∧ ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 8, 8⟩ r

theorem τV_wf {full : Bool} {s : State} (A : ArgsOk full s) : VG.X86.Taint.Wf (τV full) s :=
  VG.X86.Taint.Wf.entryRoom rfl ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => A.1, fun _ h => (List.not_mem_nil h).elim⟩ fun _ => A.2

theorem agreeV {g : CallGeometry} {s₁ s₂ : State} (h₁ : Inputs g s₁) (h₂ : Inputs g s₂)
    (A₁ : ArgsOk g.full s₁) (A₂ : ArgsOk g.full s₂) (sp : s₁.gpr .esp = s₂.gpr .esp) :
    VG.X86.Taint.Agree (τV g.full) s₁ s₂ := by
  have f₁ := A₁.1.1
  have f₂ := A₂.1.1
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h, τV_wf A₁, τV_wf A₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [τV, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact BitVec.eq_of_toNat_eq (h₁.ws.workspace.edi_toNat.trans h₂.ws.workspace.edi_toNat.symm)
    · exact sp
  · simp only [τV, argSpan] at hk
    rw [show VG.X86.Taint.depth (τV g.full).stk = 0 from rfl, Nat.zero_add,
      VG.X86.Taint.argByte_eq f₁ h4 hk, VG.X86.Taint.argByte_eq f₂ h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by decide)), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (show arg s₁ _ = arg s₂ _ from
      (h₁.arguments _ (by omega_using [hk])).value.trans (h₂.arguments _ (by omega_using [hk])).value.symm)

/-- What a narrowed run of `sized` keeps: the inputs, the arguments apart and `esp`. -/
def Run (g : CallGeometry) (sp : BitVec 32) (s : State) : Prop :=
  Inputs g s ∧ ArgsOk g.full s ∧ s.gpr .esp = sp

/-- A run through a frame of the working space. -/
theorem Run.frame {g : CallGeometry} {sp : BitVec 32} {u t : State} (h : Run g sp u) {rs : List Reg}
    (K : Keeps rs u t) (di : .edi ∉ rs) (spn : .esp ∉ rs) (O : Outside g.base 0 g.size u.mem t.mem) :
    Run g sp t :=
  ⟨h.1.after K di spn (h.1.scratchFrame O), ⟨⟨by rw [K.1 _ spn]; exact h.2.1.1.1, by rw [K.2.2, K.1 _ spn]; exact h.2.1.1.2⟩,
    by rw [K.1 _ spn]; exact h.2.1.2.1, by rw [K.2.2, K.1 _ spn]; exact h.2.1.2.2⟩, (K.1 _ spn).trans h.2.2⟩

/-- A run through a frame of the working space and the return addresses of a call and of the call it
makes. -/
theorem Run.frameR {g : CallGeometry} {sp : BitVec 32} {u t : State} (h : Run g sp u) {rs : List Reg}
    (K : Keeps rs u t) (di : .edi ∉ rs) (spn : .esp ∉ rs)
    (F : Frame (g.writes ++ [⟨(u.gpr .esp - 4).setWidth 64, 4⟩, ⟨(u.gpr .esp - 4 - 4).setWidth 64, 4⟩]) u.mem t.mem) :
    Run g sp t :=
  ⟨h.1.afterR K di spn h.2.1.1.1 F, ⟨⟨by rw [K.1 _ spn]; exact h.2.1.1.1, by rw [K.2.2, K.1 _ spn]; exact h.2.1.1.2⟩,
    by rw [K.1 _ spn]; exact h.2.1.2.1, by rw [K.2.2, K.1 _ spn]; exact h.2.1.2.2⟩, (K.1 _ spn).trans h.2.2⟩

theorem Run.agree {g : CallGeometry} {sp : BitVec 32} {t₁ t₂ : State} (h₁ : Run g sp t₁) (h₂ : Run g sp t₂) :
    VG.X86.Taint.Agree (τV g.full) t₁ t₂ :=
  agreeV h₁.1 h₂.1 h₁.2.1 h₂.2.1 (h₁.2.2.trans h₂.2.2.symm)

/-! ## The frame -/

/-- The frame of the checks, from the state `u` they start from: `Stg` without the values. -/
structure Fm (G : Geo) (u t : State) : Prop where
  ws : VG.Proof.Rsa.X86.KeyRt.RtWs G.L t G.B G.Z G.len nArr
  keep : KeepS G.B G.w (List.range nArr) bodySlots (u.gpr .esp) G.k u.mem t.mem
  rest : Keeps bodyRegs u t
  mask : slot t.mem G.B sMask ≤ 1
  tp : VG.Proof.Rsa.X86.KeyRt.RtTop G.L u
  room : StkOkD (24 - 4 * G.k) (u.gpr .esp) G.B G.Z

theorem Stg.fm {G : Geo} {u t : State} {A : Nat → Nat} {live : List Nat} {c : Bool} (h : Stg G u A live c t) :
    Fm G u t := ⟨h.ws, h.keep, h.rest, bit_le h.mask, h.tp, h.room⟩

theorem Fm.esp {G : Geo} {u t : State} (h : Fm G u t) : t.gpr .esp = u.gpr .esp := h.rest.1 .esp (by decide)

theorem Fm.next {G : Geo} {u s t : State} (h : Fm G u s) {js ds : List Nat} {rs : List Reg}
    (hw : VG.Proof.Rsa.X86.KeyRt.RtWs G.L t G.B G.Z G.len nArr)
    (k : Keep G.B G.w js ds s.mem t.mem) (hjs : ∀ j ∈ js, j < nArr) (hds : ∀ d ∈ ds, d ∈ bodySlots)
    (r : Keeps rs s t) (hrs : ∀ x ∈ rs, x ∈ bodyRegs) (mk : slot t.mem G.B sMask ≤ 1) : Fm G u t :=
  ⟨hw, h.keep.trans (k.keepR.keepS G.k (fun j hj => List.mem_range.2 (hjs j hj)) hds), h.rest.trans (r.mono hrs),
    mk, h.tp, h.room⟩

/-- `Fm.next` through a call's return address. -/
theorem Fm.nextR {G : Geo} {u s t : State} (h : Fm G u s) {js ds : List Nat} {rs : List Reg}
    (hw : VG.Proof.Rsa.X86.KeyRt.RtWs G.L t G.B G.Z G.len nArr)
    (k : KeepR G.B G.w js ds (s.gpr .esp) s.mem t.mem) (hjs : ∀ j ∈ js, j < nArr) (hds : ∀ d ∈ ds, d ∈ bodySlots)
    (r : Keeps rs s t) (hrs : ∀ x ∈ rs, x ∈ bodyRegs) (mk : slot t.mem G.B sMask ≤ 1) : Fm G u t :=
  ⟨hw, h.keep.trans ((k.sp h.esp).keepS G.k (fun j hj => List.mem_range.2 (hjs j hj)) hds),
    h.rest.trans (r.mono hrs), mk, h.tp, h.room⟩

theorem Fm.mask_keepR {G : Geo} {u s : State} (h : Fm G u s) {js ds : List Nat} {m' : Mem}
    (k : KeepR G.B G.w js ds (s.gpr .esp) s.mem m') (hd : ∀ d ∈ ds, sMask + 4 ≤ d ∨ d + 4 ≤ sMask) :
    slot m' G.B sMask ≤ 1 := by
  rw [k.slot h.ws.retFar (by decide) h.ws.ws.hdr_le hd]; exact h.mask

theorem Fm.mask_keep {G : Geo} {u s : State} (h : Fm G u s) {js ds : List Nat} {m' : Mem}
    (k : Keep G.B G.w js ds s.mem m') (hd : ∀ d ∈ ds, sMask + 4 ≤ d ∨ d + 4 ≤ sMask) :
    slot m' G.B sMask ≤ 1 := by
  rw [k.slot (by decide) hd]; exact h.mask

/-- The frame from the start, as regions: the working space and the 8 bytes below `esp`. -/
theorem Fm.frame {G : Geo} {u t : State} (h : Fm G u t) :
    Frame [⟨G.B, G.Z⟩, ⟨(u.gpr .esp - 4).setWidth 64, 4⟩, ⟨(u.gpr .esp - 4 - 4).setWidth 64, 4⟩] u.mem t.mem := by
  have far : RetFar G.B (u.gpr .esp) G.Z := by rw [← h.esp]; exact h.ws.retFar
  have far' : RetFar G.B (u.gpr .esp - 4) G.Z := by rw [← h.esp]; exact Scr.ret_far4 h.ws.ws.workspace
  exact h.keep.frame far far' (fun j hj => h.ws.ws.arr_fit (List.mem_range.mp hj))
    (fun d hd => Nat.le_trans (bodySlots_hdr d hd) h.ws.ws.hdr_le)

/-- An argument from where the checks started. -/
theorem Fm.arg {G : Geo} {u t : State} (h : Fm G u t) {i : Nat} {x : BitVec 32}
    (a : VG.Proof.Bignum.X86.CallArgument u G.B G.Z i x) (hi : i ≤ G.L.ws) :
    VG.Proof.Bignum.X86.CallArgument t G.B G.Z i x := by
  have sp8 : 8 ≤ (u.gpr .esp).toNat := by have := h.ws.ws.workspace.stk.1; rw [h.esp] at this; omega_using [this]
  refine a.frame h.rest (by decide) h.frame fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact a.stack.apart
  · exact VG.Proof.Rsa.X86.KeyRt.stackArg_ret (by omega_using [sp8]) (by have := h.tp.2; omega_using [this, hi])
  · exact stackArg_ret4 sp8 (by have := h.tp.2; omega_using [this, hi])

/-- A run's frame from its start. -/
theorem Fm.run {g : CallGeometry} {sp : BitVec 32} {u t : State} (h : Fm (geometry g) u t) (r : Run g sp u) :
    Run g sp t :=
  r.frameR h.rest (by decide) (by decide) h.frame

/-! ## The frame through the pieces of the word steps -/

theorem fm_ltA {G : Geo} {u t : State} (h : Fm G u t) {k : Nat} (hk : G.k = k) {a b : Nat} (ha : a < nArr)
    (hb : b < nArr) : WP isa (seqs (ltA G.full a b k)) t (Fm G u) := by
  subst hk
  rw [ltA, wp_seqs_cons (by simp)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.sub3_ok h.ws (o := aW) (a := a) (b := b) (by decide) ha hb
    (h.tp.of_esp h.esp)) fun t1 ⟨h1, k1, _, b1, r1⟩ => ?_
  have f1 := h.nextR h1 k1 (by decide) (by simp) r1 subRegs_body (h.mask_keepR k1 (by simp))
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.storeSlot_ok h1 (d := sF) (by decide) .ebx) fun t2 ⟨h2, k2, e2, r2⟩ => ?_
  have f2 := f1.next h2 k2 (by simp) (by decide) r2 (by simp) (f1.mask_keep k2 (by decide))
  show WP isa (.block acc) t2 _
  unfold acc
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.andS_ok h2 (d := sMask) (a := sMask) (b := sF) (by decide) (by decide)
    (by decide) f2.mask (by rw [e2]; exact b1)) fun t3 ⟨h3, k3, e3, r3⟩ =>
      f2.next h3 k3 (by simp) (by decide) r3 (by decide) (by rw [e3]; split <;> decide)

theorem fm_eqA {G : Geo} {u t : State} (h : Fm G u t) {k : Nat} (hk : G.k = k) {a b : Nat} (ha : a < nArr)
    (hb : b < nArr) (haW : aW ≠ a) (hbW : aW ≠ b) :
    WP isa (seqs (eqA G.full a b k)) t (Fm G u) := by
  subst hk
  rw [eqA, wp_seqs_cons (by simp)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.eqS_ok h.ws (d := sF) (a := a) (b := b) (t := aW) (by decide) ha hb haW hbW
    (by decide) (h.tp.of_esp h.esp)) fun t1 ⟨h1, k1, e1, r1⟩ => ?_
  have f1 := h.nextR h1 k1 (by decide) (by decide) r1 opRegs_body (h.mask_keepR k1 (by decide))
  show WP isa (.block acc) t1 _
  unfold acc
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.andS_ok h1 (d := sMask) (a := sMask) (b := sF) (by decide) (by decide)
    (by decide) f1.mask (by rw [e1]; split <;> decide)) fun t3 ⟨h3, k3, e3, r3⟩ =>
      f1.next h3 k3 (by simp) (by decide) r3 (by decide) (by rw [e3]; split <;> decide)

theorem fm_copy {G : Geo} {u t : State} (h : Fm G u t) {k : Nat} (hk : G.k = k) {o a : Nat} (ho : o < nArr)
    (ha : a < nArr) (hoa : o ≠ a) : WP isa (VG.Impl.Rsa.X86.KeyRt.copy (lay G.full k) o a) t (Fm G u) := by
  subst hk
  exact WP.mono (VG.Proof.Rsa.X86.KeyRt.copy_ok h.ws ho ha hoa) fun _ ⟨h1, k1, _, r1, _⟩ =>
    h.next h1 k1 (by simpa using ho) (by simp) r1 (by decide) (h.mask_keep k1 (by simp))

theorem fm_mulShort {G : Geo} {u t : State} (h : Fm G u t) {o a b : Nat} (hw2 : 2 ≤ G.w) (ho : o + 1 < nArr)
    (ha : a < nArr) (hb : b < nArr) (hao : a ≠ o) (hao1 : a ≠ o + 1) (hbo : b ≠ o) (hbo1 : b ≠ o + 1) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulShort G.L o a b) t (Fm G u) :=
  WP.mono (VG.Proof.Rsa.X86.WordRt.mulShort_ok h.ws hw2 ho ha hb hao hao1 hbo hbo1) fun _ ⟨h1, k1, _, r1⟩ =>
    h.next h1 k1 (by simp; omega_using [ho]) (by decide) r1 wordRegs_body (h.mask_keep k1 (by decide))

theorem fm_wordMod {G : Geo} {u t : State} (h : Fm G u t) {k : Nat} (hk : G.k = k) {x r m a : Nat}
    {top : Option Nat} (hm : MLen t G.B G.Z (pLenArg G.full k) a) (h4 : 4 ≤ wq a) (hw : wq a ≤ G.w)
    (htop : ∀ k, top = some k → wq a + k ≤ G.w)
    (hx : x < nArr) (hr : r < nArr) (hmN : m < nArr)
    (hrT : r ≠ aT) (hmT : m ≠ aT) (hrm : r ≠ m) (hxr : r ≠ x) (hxt : aT ≠ x) (hxm : m ≠ x) :
    WP isa (wordMod G.full x r m top k) t (Fm G u) := by
  subst hk
  exact WP.mono (VG.Proof.Rsa.X86.WordRt.wordMod_ok h.ws hm hx hr hmN (by decide) hrT hmT hrm hxr hxt hxm
    h4 hw htop) fun _ ⟨h1, k1, _, _, _, r1⟩ =>
    h.next h1 k1 (by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact hmN
      · exact hr
      · decide) (by decide) r1 wordRegs_body (h.mask_keep k1 (by decide))

theorem fm_mulHalf {G : Geo} {u t : State} (h : Fm G u t) {o a b : Nat} (ho : o + 1 < nArr)
    (ha : a < nArr) (hb : b < nArr) (hao : a ≠ o) (hao1 : a ≠ o + 1) (hbo : b ≠ o) (hbo1 : b ≠ o + 1) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulHalf G.L o a b) t (Fm G u) :=
  WP.mono (VG.Proof.Rsa.X86.WordRt.mulHalf_ok h.ws ho ha hb hao hao1 hbo hbo1) fun _ ⟨h1, k1, _, r1⟩ =>
    h.next h1 k1 (by simp; omega_using [ho]) (by decide) r1 wordRegs_body (h.mask_keep k1 (by decide))

/-- `eWord x m`'s frame, `p`'s length from the frame's start. -/
theorem fm_eWord {G : Geo} {u t : State} (h : Fm G u t) {k : Nat} (hk : G.k = k) {x m a : Nat}
    (hm : MLen u G.B G.Z (pLenArg G.full k) a) (h4 : 4 ≤ wq a) (hw : wq a + 2 ≤ G.w)
    (hx : x < nArr) (hmN : m < nArr) (hxY : x ≠ aY) (hxX : x ≠ aY + 1) (hmT : m ≠ aT) (hmA : m ≠ aA)
    (hmY : m ≠ aY) : WP isa (seqs (eWord G.full x m k)) t (Fm G u) := by
  subst hk
  unfold eWord
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [wp_seqs_append (by simp [ltA]) (by simp)]
  refine WP.mono (fm_ltA h rfl hx hmN) fun t1 h1 => ?_
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (fm_mulShort h1 (by omega_using [hw]) (by decide) hx (by decide) hxY hxX (by decide) (by decide))
    fun t2 h2 => ?_
  rw [wp_seqs_cons (by simp [eqA])]
  refine WP.mono (fm_wordMod h2 rfl ⟨h2.arg hm.arg (pLen_le_ws _ _), hm.le⟩ h4 (by omega_using [hw])
    (fun j e => by obtain rfl := Option.some.inj e; omega_using [hw]) (by decide) (by decide) hmN (by decide) hmT
    (fun e => hmA e.symm) (by decide) (by decide) hmY) fun t3 h3 => ?_
  exact fm_eqA h3 rfl (by decide) (by decide) (by decide) (by decide)

/-- `dWord`'s frame, `p`'s length from the frame's start. -/
theorem fm_dWord {G : Geo} {u t : State} (h : Fm G u t) {a : Nat}
    (hm : MLen u G.B G.Z (pLenArg G.full 1) a) (h4 : 4 ≤ wq a) (hw : wq a ≤ G.w) (hk : G.k = 1) :
    WP isa (dWord G.full) t (Fm G u) := by
  unfold dWord
  rw [List.singleton_append, wp_seqs_cons (by simp [eqA])]
  refine WP.mono (fm_wordMod h hk ⟨h.arg hm.arg (by rw [Geo.L, hk]; exact pLen_le_ws _ _), hm.le⟩ h4 hw
    (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) fun t1 h1 => ?_
  exact fm_eqA h1 hk (by decide) (by decide) (by decide) (by decide)

/-! ## Calls: the frame at a called piece's entry, and back -/

/-- The frame at the entry of a piece the checks call. -/
theorem Fm.enter {G : Geo} {u t : State} (h : Fm G u t) (hk : G.k = 0) : Fm G.inner t.callEntry t.callEntry := by
  have room : StkOkD 24 (t.gpr .esp) G.B G.Z := by have := h.room; rw [hk, ← h.esp] at this; exact this
  have sp4 : 4 ≤ (t.gpr .esp).toNat := by have := room.1; omega_using [this]
  have e4 : (t.callEntry.gpr .esp).toNat = (t.gpr .esp).toNat - 4 := by rw [State.callEntry_esp]; bv_omega
  obtain k : KeepR G.B G.w [] [] (t.gpr .esp) t.mem t.callEntry.mem := KeepR.ofRet h.ws.retFar (t.unknowns 0)
  have tp := h.tp.of_esp h.esp
  refine ⟨RtWs.callEntry h.ws room tp, KeepS.refl _ _ _ _ _ _ _, Keeps.refl _ _, ?_, ?_, ?_⟩
  · rw [k.slotW h.ws (by decide) (by simp)]; exact h.mask
  · unfold VG.Proof.Rsa.X86.KeyRt.RtTop at tp ⊢
    simp only [Geo.inner, lay] at tp ⊢
    rw [e4]; omega_using [tp, sp4]
  · obtain ⟨r1, r2⟩ := room
    show StkOkD (24 - 4 * (G.k + 1)) (t.callEntry.gpr .esp) G.B G.Z
    rw [hk]
    refine ⟨by rw [e4]; omega_using [r1], ?_⟩
    rw [e4]; omega_using [r1, r2]

/-- A piece the checks call, from their frame to their frame. -/
theorem Fm.call_ok {G : Geo} {u t : State} (h : Fm G u t) (hk : G.k = 0) {name : String} {body : Prog isa}
    (hb : WP isa body t.callEntry (Fm G.inner t.callEntry)) : WP isa (.call name body) t (Fm G u) := by
  refine VG.X86.WP.callBody (WP.mono hb fun v hv => ?_)
  have ve : v.gpr .esp = t.gpr .esp - 4 := by rw [hv.esp, State.callEntry_esp]
  have hkp : KeepS G.B G.w (List.range nArr) bodySlots (t.callEntry.gpr .esp) (G.k + 1) t.callEntry.mem v.mem :=
    hv.keep
  have ki := call_keep h.ws.retFar hkp
  rw [h.esp, ← hk] at ki
  refine ⟨ve, call_ret h.ws hkp, RtWs.ofCallEntry hv.ws ve h.ws.ws.workspace.stk, ?_,
    h.rest.trans (call_keeps hv.rest), ?_, h.tp, h.room⟩
  · rw [VG.X86.RegUpd.mem_setReg]; exact h.keep.trans ki
  · rw [VG.X86.RegUpd.mem_setReg]; exact hv.mask

/-! ## The word steps' relation -/

/-- What the word steps' relation needs of what the runs keep (`Fr`): it holds through the frame from
a run's start, two such states agree on the taint `τ`, and it holds through the steps' writes. -/
structure WEnv (Fr : State → Prop) (G : Geo) (τ : VG.X86.Taint.T) : Prop where
  run : ∀ {u t : State}, Fr u → Fm G u t → Fr t
  agree : ∀ t₁ t₂, Fr t₁ → Fr t₂ → VG.X86.Taint.Agree τ t₁ t₂
  frame : ∀ {u t : State} {rs : List Reg}, Fr u → Keeps rs u t → .edi ∉ rs → .esp ∉ rs →
    Outside G.B 0 G.Z u.mem t.mem → Fr t
  regs : ∀ r ∈ [Reg.edi, .esp], τ.regs.mem r = true

/-- A run in the word steps: from its start `u`, with `p`'s length `a` in argument `ml`. -/
def WInK (Fr : State → Prop) (G : Geo) (ml a : Nat) (u t : State) : Prop :=
  Fr u ∧ Fm G u t ∧ MLen u G.B G.Z ml a ∧ 4 ≤ wq a ∧ wq a + 2 ≤ G.w

/-- Both runs in the word steps. -/
def WRK (Fr : State → Prop) (G : Geo) (ml a : Nat) (t₁ t₂ : State) : Prop :=
  ∃ u₁ u₂, True ∧ WInK Fr G ml a u₁ t₁ ∧ WInK Fr G ml a u₂ t₂

/-- A run in the checks' word steps. -/
abbrev WIn (g : CallGeometry) (sp : BitVec 32) (a : Nat) : State → State → Prop :=
  WInK (Run g sp) (geometry g) (pLenArg g.full) a

/-- Both runs in the checks' word steps. -/
abbrev WR (g : CallGeometry) (sp : BitVec 32) (a : Nat) : State → State → Prop :=
  WRK (Run g sp) (geometry g) (pLenArg g.full) a

section
variable {Fr : State → Prop} {G : Geo} {τ : VG.X86.Taint.T} {ml a : Nat}

theorem WInK.run (E : WEnv Fr G τ) {u t : State} (h : WInK Fr G ml a u t) : Fr t := E.run h.1 h.2.1

theorem WInK.mlen {u t : State} (h : WInK Fr G ml a u t) (hml : ml ≤ G.L.ws) : MLen t G.B G.Z ml a :=
  ⟨h.2.1.arg h.2.2.1.1 hml, h.2.2.1.2⟩

/-- A piece the taint analysis checks. -/
theorem wTaintK (E : WEnv Fr G τ) {c : Prog isa}
    (hc : ∃ hint, (VG.Taint.check sseTaint τ c hint).isSome = true)
    (hf : ∀ u t, Fm G u t → WP isa c t (Fm G u)) :
    RelCT isa (WRK Fr G ml a) c (WRK Fr G ml a) := by
  obtain ⟨_, hc⟩ := hc
  exact relLift (Rel := fun _ _ => True) (P := WInK Fr G ml a)
    (VG.RelCT.taint (A := sseTaint) τ (fun t₁ t₂ ⟨_, _, _, h₁, h₂⟩ => E.agree _ _ (h₁.run E) (h₂.run E)) hc)
    fun u t h => WP.mono (hf u t h.2.1) fun t' f => ⟨h.1, f, h.2.2⟩

theorem wMulShortK (E : WEnv Fr G τ) {o x b : Nat} (ck : RowsCk τ G.L o x b (some 2))
    (ho : o + 1 < nArr) (hx : x < nArr) (hb : b < nArr) (hxo : x ≠ o) (hxo1 : x ≠ o + 1) (hbo : b ≠ o)
    (hbo1 : b ≠ o + 1) :
    RelCT isa (WRK Fr G ml a) (VG.Impl.Rsa.X86.WordModRt.mulShort G.L o x b) (WRK Fr G ml a) := by
  refine relLift (Rel := fun _ _ => True) (P := WInK Fr G ml a) ?_ fun u t h =>
    WP.mono (fm_mulShort h.2.1 (by have := h.2.2.2.2; omega_using [this]) ho hx hb hxo hxo1 hbo hbo1)
      fun t' f => ⟨h.1, f, h.2.2⟩
  have w2 : ∀ {u t : State}, WInK Fr G ml a u t → 2 ≤ VG.Proof.Rsa.X86.KeyRt.kw G.len := fun h => by
    have := h.2.2.2.2; have := h.2.2.2.1; simp only [Geo.w] at *; omega_arith
  refine fun t₁ t₂ t₁' t₂' s₁ s₂ hp e₁ e₂ => ?_
  obtain ⟨_, _, _, h₁, h₂⟩ := hp
  exact VG.Proof.Rsa.X86.WordRt.mulRows_relCT (τ := τ) (Fr := Fr) (B := G.B) (Z := G.Z)
    E.agree E.frame E.regs
    (rows := some 2) (by show 1 ≤ 2; decide) (by show 2 ≤ _; exact w2 h₁) (fun k hk => by cases hk; decide)
    ho hx hb hxo hxo1 hbo hbo1 ck.c₀ ck.c₁ ck.c₂
    _ _ _ _ _ _ ⟨⟨h₁.2.1.ws, h₁.run E⟩, ⟨h₂.2.1.ws, h₂.run E⟩⟩ e₁ e₂

theorem wWordModK (E : WEnv Fr G τ) {k : Nat} (hk : G.k = k) {x r m : Nat} {top : Option Nat}
    (ck : ModCk τ (lay G.full k) (pLenArg G.full k) x r m top) (htop : ∀ j ∈ top, j ≤ 2)
    (hx : x < nArr) (hr : r < nArr) (hmN : m < nArr)
    (hrT : r ≠ aT) (hmT : m ≠ aT) (hrm : r ≠ m) (hxr : r ≠ x) (hxt : aT ≠ x) (hxm : m ≠ x) :
    RelCT isa (WRK Fr G (pLenArg G.full k) a) (wordMod G.full x r m top k) (WRK Fr G (pLenArg G.full k) a) := by
  subst hk
  have hml : pLenArg G.full G.k ≤ G.L.ws := pLen_le_ws G.full G.k
  have ht : ∀ {u t : State}, WInK Fr G (pLenArg G.full G.k) a u t → ∀ j, top = some j → wq a + j ≤ G.w :=
    fun h j e => by have := htop j (by rw [e]; rfl); have := h.2.2.2.2; omega_arith
  refine relLift (Rel := fun _ _ => True) (P := WInK Fr G (pLenArg G.full G.k) a) ?_ fun u t h =>
    WP.mono (fm_wordMod h.2.1 rfl (h.mlen hml) h.2.2.2.1
      (by have := h.2.2.2.2; simp only [Geo.w] at this ⊢; omega_using [this]) (ht h)
      hx hr hmN hrT hmT hrm hxr hxt hxm) fun t' f => ⟨h.1, f, h.2.2⟩
  refine fun t₁ t₂ t₁' t₂' s₁ s₂ hp e₁ e₂ => ?_
  obtain ⟨_, _, _, h₁, h₂⟩ := hp
  exact VG.Proof.Rsa.X86.WordRt.wordMod_relCT (τ := τ) (Fr := Fr) (B := G.B) (Z := G.Z)
    E.agree E.frame E.regs
    hx hr hmN (by decide) hrT hmT hrm hxr hxt hxm h₁.2.2.2.1
    (by have := h₁.2.2.2.2; simp only [Geo.w] at this ⊢; omega_using [this]) (ht h₁)
    ck.c₀ ck.c₁ ck.c₂ _ _ _ _ _ _ ⟨⟨h₁.2.1.ws, h₁.run E, h₁.mlen hml⟩, ⟨h₂.2.1.ws, h₂.run E, h₂.mlen hml⟩⟩ e₁ e₂

theorem wEWordK (E : WEnv Fr G τ) {k : Nat} (hk : G.k = k) {x m : Nat}
    (hl : ∃ hint, (VG.Taint.check sseTaint τ (seqs (ltA G.full x m k)) hint).isSome = true)
    (he : ∃ hint, (VG.Taint.check sseTaint τ (seqs (eqA G.full aA aOne k)) hint).isSome = true)
    (rk : RowsCk τ (lay G.full k) aY x aE (some 2)) (mk : ModCk τ (lay G.full k) (pLenArg G.full k) aY aA m (some 2))
    (hx : x < nArr) (hm : m < nArr) (hxY : x ≠ aY) (hxX : x ≠ aY + 1) (hmT : m ≠ aT) (hmA : m ≠ aA)
    (hmY : m ≠ aY) :
    RelCT isa (WRK Fr G (pLenArg G.full k) a) (seqs (eWord G.full x m k)) (WRK Fr G (pLenArg G.full k) a) := by
  subst hk
  unfold eWord
  refine RelCT.seqs_append (by simp [ltA]) (by simp [eqA]) (VG.RelCT.seq
    (RelCT.seqs_append (by simp [ltA]) (by simp) (VG.RelCT.seq (wTaintK E hl fun _ _ h => fm_ltA h rfl hx hm)
      (RelCT.seqs_cons (by simp) (wMulShortK E rk (by decide) hx (by decide) hxY hxX (by decide) (by decide))
        (wWordModK E rfl mk (by simp) (by decide) (by decide) hm (by decide) hmT (fun e => hmA e.symm) (by decide)
          (by decide) hmY))))
    (wTaintK E he fun _ _ h => fm_eqA h rfl (by decide) (by decide) (by decide) (by decide)))

end

theorem τV_regs (full : Bool) : ∀ r ∈ [Reg.edi, .esp], (τV full).regs.mem r = true := by
  intro r hr
  change r ∈ RegSet.ofList [Reg.edi, .esp]
  simpa only [RegSet.mem_ofList] using hr

/-- What the checks' runs keep. -/
theorem wEnv (g : CallGeometry) (sp : BitVec 32) : WEnv (Run g sp) (geometry g) (τV g.full) :=
  ⟨fun r f => f.run r, fun _ _ a b => a.agree b, fun f K d e O => f.frame K d e O, τV_regs g.full⟩

theorem wMulHalf {g : CallGeometry} {sp : BitVec 32} {a : Nat} {o x b : Nat} (ck : HalfCk g.full o x b)
    (ho : o + 1 < nArr) (hx : x < nArr) (hb : b < nArr) (hxo : x ≠ o) (hxo1 : x ≠ o + 1) (hbo : b ≠ o)
    (hbo1 : b ≠ o + 1) :
    RelCT isa (WR g sp a) (VG.Impl.Rsa.X86.WordModRt.mulHalf (lay g.full) o x b) (WR g sp a) := by
  refine relLift (Rel := fun _ _ => True) (P := WIn g sp a) ?_ fun u t h =>
    WP.mono (fm_mulHalf h.2.1 ho hx hb hxo hxo1 hbo hbo1) fun t' f => ⟨h.1, f, h.2.2⟩
  refine fun t₁ t₂ t₁' t₂' s₁ s₂ hp e₁ e₂ => ?_
  obtain ⟨_, _, _, h₁, h₂⟩ := hp
  exact VG.Proof.Rsa.X86.WordRt.mulHalf_relCT (τ := τV g.full) (Fr := Run g sp) (B := g.base) (Z := g.size)
    (fun _ _ a b => a.agree b) (fun f K d e O => f.frame K d e O) (τV_regs g.full)
    (by show 1 ≤ VG.Proof.Rsa.X86.KeyRt.kw _; exact h₁.2.1.ws.kw_pos)
    ho hx hb hxo hxo1 hbo hbo1 ck.c₀ ck.c₁ ck.c₂
    _ _ _ _ _ _ ⟨⟨h₁.2.1.ws, h₁.run (wEnv g sp)⟩, ⟨h₂.2.1.ws, h₂.run (wEnv g sp)⟩⟩ e₁ e₂

/-! ## The runs inside a piece the checks call -/

/-- What a run inside a piece the checks call keeps: the checks' run, with `esp` at the call. -/
def RunC (g : CallGeometry) (sp : BitVec 32) (t : State) : Prop :=
  t.gpr .esp = sp - 4 ∧ Run g sp (t.setReg .esp sp)

theorem keeps_setEsp {rs : List Reg} {u t : State} (K : Keeps rs u t) (sp : BitVec 32) :
    Keeps rs (u.setReg .esp sp) (t.setReg .esp sp) := by
  refine ⟨fun r hr => ?_, by rw [VG.X86.RegUpd.rd_setReg, VG.X86.RegUpd.rd_setReg, K.2.1],
    by rw [VG.X86.RegUpd.wr_setReg, VG.X86.RegUpd.wr_setReg, K.2.2]⟩
  by_cases e : r = .esp
  · subst e; rw [VG.X86.RegUpd.gpr_setReg_self, VG.X86.RegUpd.gpr_setReg_self]
  · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ e, VG.X86.RegUpd.gpr_setReg_of_ne _ _ e, K.1 r hr]

theorem RunC.frame {g : CallGeometry} {sp : BitVec 32} {u t : State} (h : RunC g sp u) {rs : List Reg}
    (K : Keeps rs u t) (di : .edi ∉ rs) (spn : .esp ∉ rs) (O : Outside g.base 0 g.size u.mem t.mem) :
    RunC g sp t :=
  ⟨(K.1 _ spn).trans h.1, h.2.frame (keeps_setEsp K sp) di spn O⟩

theorem RunC.agree {g : CallGeometry} {sp : BitVec 32} {t₁ t₂ : State} (h₁ : RunC g sp t₁) (h₂ : RunC g sp t₂) :
    VG.X86.Taint.Agree (τC g.full) t₁ t₂ := by
  have A := h₁.2.agree h₂.2
  have sp8 : 8 ≤ sp.toNat := by have := h₁.2.2.1.2.1; rwa [h₁.2.2.2] at this
  have e₁ : (t₁.gpr .esp).toNat + 4 = ((t₁.setReg .esp sp).gpr .esp).toNat := by
    rw [VG.X86.RegUpd.gpr_setReg_self, h₁.1]; bv_omega
  have e₂ : (t₂.gpr .esp).toNat + 4 = ((t₂.setReg .esp sp).gpr .esp).toNat := by
    rw [VG.X86.RegUpd.gpr_setReg_self, h₂.1]; bv_omega
  refine A.moveSp (τ' := τC g.full) ⟨fun r hr => ?_, fun h => nomatch h⟩ rfl rfl rfl rfl rfl rfl rfl
    (by simpa [τC, τV, VG.X86.Taint.depth, VG.X86.Taint.itemSize] using e₁)
    (by simpa [τC, τV, VG.X86.Taint.depth, VG.X86.Taint.itemSize] using e₂)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun p hp => by simp [τC, VG.X86.Taint.frameList] at hp)
    (fun p hp => by simp [τC, VG.X86.Taint.frameList] at hp) (fun p hp => by simp [τC, τV] at hp)
    (fun p hp => by simp [τC, τV] at hp) (fun _ => h₁.1.trans h₂.1.symm)
  change r ∈ RegSet.ofList [Reg.edi, .esp] at hr
  simp only [RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have := A.rf.1 .edi (τV_regs g.full .edi (by simp))
    rwa [VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide), VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)] at this
  · exact h₁.1.trans h₂.1.symm

theorem τC_regs (full : Bool) : ∀ r ∈ [Reg.edi, .esp], (τC full).regs.mem r = true := τV_regs full

/-- A run's frame inside a piece the checks call. -/
theorem Fm.runC {g : CallGeometry} {sp : BitVec 32} {u t : State} (h : Fm (geometry g).inner u t)
    (r : RunC g sp u) : RunC g sp t := by
  have F := h.keep.frame1 (by rw [← h.esp]; exact h.ws.retFar) (fun j hj => h.ws.ws.arr_fit (List.mem_range.mp hj))
    (fun d hd => Nat.le_trans (bodySlots_hdr d hd) h.ws.ws.hdr_le)
  refine ⟨h.esp.trans r.1, r.2.frameR (keeps_setEsp h.rest sp) (by decide) (by decide) ?_⟩
  rw [VG.X86.RegUpd.mem_setReg, VG.X86.RegUpd.mem_setReg, VG.X86.RegUpd.gpr_setReg_self]
  rw [r.1] at F
  exact F.mono fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- What the runs inside a piece the checks call keep. -/
theorem wEnvC (g : CallGeometry) (sp : BitVec 32) : WEnv (RunC g sp) (geometry g).inner (τC g.full) :=
  ⟨fun r f => f.runC r, fun _ _ a b => a.agree b, fun f K d e O => f.frame K d e O, τC_regs g.full⟩

/-- Both runs inside a piece the checks call. -/
abbrev WRC (g : CallGeometry) (sp : BitVec 32) (a : Nat) : State → State → Prop :=
  WRK (RunC g sp) (geometry g).inner (pLenArg g.full 1) a

/-- A run in the word steps, at the entry of a piece it calls. -/
theorem WInK.enter {g : CallGeometry} {sp : BitVec 32} {a : Nat} {u t : State} (h : WIn g sp a u t) :
    WInK (RunC g sp) (geometry g).inner (pLenArg g.full 1) a t.callEntry t.callEntry := by
  have r := h.run (wEnv g sp)
  have f := h.2.1
  have sp4 : 4 ≤ (t.gpr .esp).toNat := by have := f.ws.ws.workspace.stk.1; omega_using [this]
  have hle : pLenArg g.full ≤ (geometry g).L.ws := pLen_le_ws g.full 0
  have top := (f.tp.of_esp f.esp).2
  have K : Keeps [] t (t.callEntry.setReg .esp sp) := by
    refine ⟨fun x _ => ?_, by rw [VG.X86.RegUpd.rd_setReg, State.callEntry_rd],
      by rw [VG.X86.RegUpd.wr_setReg, State.callEntry_wr]⟩
    by_cases e : x = .esp
    · subst e; rw [VG.X86.RegUpd.gpr_setReg_self, r.2.2]
    · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ e, State.callEntry_gpr _ e]
  have F : Frame (g.writes ++ [⟨(t.gpr .esp - 4).setWidth 64, 4⟩,
      ⟨(t.gpr .esp - 4 - 4).setWidth 64, 4⟩]) t.mem (t.callEntry.setReg .esp sp).mem := by
    rw [VG.X86.RegUpd.mem_setReg, State.callEntry_mem]
    exact (Frame.refl _ _).writeW (List.mem_append_right _ List.mem_cons_self) _ (by simp [Region.Contains])
  have e : pLenArg g.full + 1 = pLenArg g.full 1 := by simp only [pLenArg]
  refine ⟨⟨by rw [State.callEntry_esp, r.2.2], r.frameR K (by simp) (by simp) F⟩, f.enter rfl,
    ⟨e ▸ callArg_callEntry (h.mlen hle).arg sp4 (by omega_using [top, hle]), h.2.2.1.2⟩, h.2.2.2.1, h.2.2.2.2⟩

/-- A piece the checks call, from their runs' relation to their runs' relation. -/
theorem wCallK {g : CallGeometry} {sp : BitVec 32} {a : Nat} {name : String} {body : Prog isa}
    (hb : RelCT isa (WRC g sp a) body fun _ _ => True)
    (hf : ∀ v, WInK (RunC g sp) (geometry g).inner (pLenArg g.full 1) a v v →
      WP isa body v (Fm (geometry g).inner v)) :
    RelCT isa (WR g sp a) (.call name body) (WR g sp a) := by
  refine relLift (Rel := fun _ _ => True) (P := WIn g sp a)
    (VG.X86.RelCT.callBody hb (fun s t ⟨_, _, _, h₁, h₂⟩ => ⟨_, _, trivial, h₁.enter, h₂.enter⟩)
      fun s t ⟨_, _, _, h₁, h₂⟩ => (h₁.run (wEnv g sp)).2.2.trans (h₂.run (wEnv g sp)).2.2.symm) fun u t h => ?_
  exact WP.mono (h.2.1.call_ok rfl (hf _ h.enter)) fun t' f => ⟨h.1, f, h.2.2⟩

/-! ## The word branch -/

theorem wQInv {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : WCk g.full) :
    RelCT isa (WR g sp a) (seqs (qInvWord g.full)) (WR g sp a) := by
  unfold qInvWord
  refine RelCT.seqs_append (by simp [ltA]) (by simp [eqA]) (VG.RelCT.seq
    (RelCT.seqs_append (by simp [ltA]) (by simp) (VG.RelCT.seq
      (wTaintK (wEnv g sp) ck.ltQI fun _ _ h => fm_ltA h rfl (by decide) (by decide))
      (RelCT.seqs_cons (by simp) (wMulHalf ck.rQI (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
        (wWordModK (wEnv g sp) rfl ck.mP (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)))))
    (wTaintK (wEnv g sp) ck.eqOne fun _ _ h => fm_eqA h rfl (by decide) (by decide) (by decide) (by decide)))

theorem wProducts {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : WCk g.full) :
    RelCT isa (WR g sp a) (wordProducts g.full) (WR g sp a) := by
  unfold wordProducts
  refine RelCT.seqs_append (by simp [eWord, ltA]) (by simp [qInvWord, ltA]) (VG.RelCT.seq
    (RelCT.seqs_append (by simp [eWord, ltA]) (by simp [eWord, ltA]) (VG.RelCT.seq
      (wEWordK (wEnv g sp) rfl ck.ltDP ck.eqOne ck.rDP ck.mM1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (wEWordK (wEnv g sp) rfl ck.ltDQ ck.eqOne ck.rDQ ck.mM2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))))
    (wQInv ck))

/-- `eCall x m`: the copies, then the call. -/
theorem wECall {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : CallCk g.full) {x m : Nat}
    (cx : ∃ hint, (VG.Taint.check sseTaint (τV g.full) (VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aVQ x) hint).isSome = true)
    (cm : ∃ hint, (VG.Taint.check sseTaint (τV g.full) (VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aVT m) hint).isSome = true)
    (hx : x < nArr) (hm : m < nArr) (hxQ : aVQ ≠ x) (hmT : aVT ≠ m) :
    RelCT isa (WR g sp a) (seqs (eCall g.full x m)) (WR g sp a) := by
  unfold eCall
  refine RelCT.seqs_cons (by simp) (wTaintK (wEnv g sp) cx fun _ _ h => fm_copy h rfl (by decide) hx hxQ)
    (RelCT.seqs_cons (by simp) (wTaintK (wEnv g sp) cm fun _ _ h => fm_copy h rfl (by decide) hm hmT) ?_)
  exact wCallK ((wEWordK (wEnvC g sp) rfl ck.lt ck.eqOne ck.rE ck.mE (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).mono (fun _ _ h => h) fun _ _ _ => trivial)
    fun v w => fm_eWord w.2.1 rfl w.2.2.1 w.2.2.2.1 w.2.2.2.2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- `dWord`, inside the call. -/
theorem wDWordC {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : CallCk g.full) :
    RelCT isa (WRC g sp a) (dWord g.full) fun _ _ => True := by
  unfold dWord
  rw [List.singleton_append]
  exact (RelCT.seqs_cons (by simp [eqA])
    (wWordModK (wEnvC g sp) rfl ck.mD (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (wTaintK (wEnvC g sp) ck.eqQ fun _ _ h => fm_eqA h rfl (by decide) (by decide) (by decide) (by decide))).mono
    (fun _ _ h => h) fun _ _ _ => trivial

/-- `dWord`'s frame, inside the call. -/
theorem fmDWordC {g : CallGeometry} {sp : BitVec 32} {a : Nat} (v : State)
    (w : WInK (RunC g sp) (geometry g).inner (pLenArg g.full 1) a v v) :
    WP isa (dWord g.full) v (Fm (geometry g).inner v) := by
  obtain ⟨-, f, hm, h4, hw⟩ := w
  obtain hw' : wq a ≤ (geometry g).inner.w := Nat.le_trans (Nat.le_add_right _ _) hw
  exact fm_dWord (G := (geometry g).inner) f hm h4 hw' rfl

/-- `dCall x m`: the copies, then the call. -/
theorem wDCall {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : CallCk g.full) {x m : Nat}
    (cm : ∃ hint, (VG.Taint.check sseTaint (τV g.full) (VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aVT m) hint).isSome = true)
    (cx : ∃ hint, (VG.Taint.check sseTaint (τV g.full) (VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aVQ x) hint).isSome = true)
    (hx : x < nArr) (hm : m < nArr) (hxQ : aVQ ≠ x) (hmT : aVT ≠ m) :
    RelCT isa (WR g sp a) (seqs (dCall g.full x m)) (WR g sp a) := by
  unfold dCall
  exact RelCT.seqs_cons (by simp) (wTaintK (wEnv g sp) cm fun _ _ h => fm_copy h rfl (by decide) hm hmT)
    (RelCT.seqs_cons (by simp) (wTaintK (wEnv g sp) cx fun _ _ h => fm_copy h rfl (by decide) hx hxQ)
      (wCallK (wDWordC ck) fmDWordC))

theorem wCalls {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : KcCk g.full) :
    RelCT isa (WR g sp a) (wordCalls g.full) (WR g sp a) := by
  unfold wordCalls
  refine RelCT.seqs_append (by simp [eCall]) (by simp [qInvWord, ltA]) (VG.RelCT.seq
    (RelCT.seqs_append (by simp [eCall]) (by simp [eCall]) (VG.RelCT.seq
      (wECall ck.calls ck.calls.cDP ck.calls.cM1 (by decide) (by decide) (by decide) (by decide))
      (wECall ck.calls ck.calls.cDQ ck.calls.cM2 (by decide) (by decide) (by decide) (by decide))))
    (wQInv ck.word))

theorem wDWords {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : KcCk g.full) :
    RelCT isa (WR g sp a) (dWords g.full) (WR g sp a) := by
  unfold dWords
  refine RelCT.seqs_append (by simp [ltA, dCall]) (by simp [dCall]) (VG.RelCT.seq ?_
    (wDCall ck.calls ck.calls.cM2 ck.calls.cDQ (by decide) (by decide) (by decide) (by decide)))
  exact RelCT.seqs_append (by simp [ltA]) (by simp [dCall]) (VG.RelCT.seq
    (wTaintK (wEnv g sp) ck.word.ltD fun _ _ h => fm_ltA h rfl (by decide) (by decide))
    (wDCall ck.calls ck.calls.cM1 ck.calls.cDP (by decide) (by decide) (by decide) (by decide)))

theorem wBranch {g : CallGeometry} {sp : BitVec 32} {a : Nat} (ck : KcCk g.full) :
    RelCT isa (WR g sp a) (wordBranch g.full) (WR g sp a) := by
  unfold wordBranch
  split
  · exact VG.RelCT.seq (wCalls ck) (wDWords ck)
  · exact wProducts ck.word

/-! ## The checks -/

/-- The guard, of the arguments and `n`. -/
def BalN (g : CallGeometry) (n : Nat) : Prop :=
  (g.args 1).toNat % 8 = 0 ∧ 2 * (g.args (pLenArg g.full)).toNat = (g.args 1).toNat ∧
    2 * (g.args (qLenArg g.full)).toNat = (g.args 1).toNat ∧ 128 ≤ (g.args 1).toNat ∧
    2 ^ (32 * (geometry g).w - 1) ≤ n

theorem pLen_lt (full : Bool) : pLenArg full < scratchArg full + 2 := by cases full <;> decide
theorem qLen_lt (full : Bool) : qLenArg full < scratchArg full + 2 := by cases full <;> decide
theorem nLen_lt (full : Bool) : 1 < scratchArg full + 2 := by cases full <;> decide

theorem arg_val {s : State} {B : Addr} {Z i a : Nat} {v : BitVec 32}
    (h : VG.Proof.Bignum.X86.CallArgument s B Z i (BitVec.ofNat 32 a)) (h' : VG.Proof.Bignum.X86.CallArgument s B Z i v)
    (ha : a ≤ 1024) : a = v.toNat := by
  have e := h.value.symm.trans h'.value
  rw [← e, BitVec.toNat_ofNat]; omega_using [ha]

theorem Inputs.arg {g : CallGeometry} {s : State} (h : Inputs g s) {i a : Nat}
    (c : VG.Proof.Bignum.X86.CallArgument s g.base g.size i (BitVec.ofNat 32 a)) (ha : a ≤ 1024)
    (hi : i < scratchArg g.full + 2) : a = (g.args i).toNat :=
  arg_val c (h.arguments i hi) ha

/-- Each run's start: what the checks start from, and its numbers. -/
abbrev RunBase (g : CallGeometry) (sp : BitVec 32) (x : Vals × State) : Prop :=
  Run g sp x.2 ∧ BodyIn (geometry g) x.1 x.2

/-- Both runs, each from its own start, with the same `n`. -/
def Both₂ (P : Vals × State → State → Prop) (t₁ t₂ : State) : Prop :=
  ∃ x₁ x₂, (fun x₁ x₂ : Vals × State => x₁.1.n = x₂.1.n) x₁ x₂ ∧ P x₁ t₁ ∧ P x₂ t₂

theorem taintLift {g : CallGeometry} {sp : BitVec 32} {c : Prog isa} {P Q : Vals × State → State → Prop}
    (hc : ∃ hint, (VG.Taint.check sseTaint (τV g.full) c hint).isSome = true)
    (hr : ∀ x t, P x t → Run g sp t) (hw : ∀ x t, P x t → WP isa c t (Q x)) :
    RelCT isa (Both₂ P) c (Both₂ Q) := by
  obtain ⟨_, hc⟩ := hc
  exact relLift (Rel := fun x₁ x₂ : Vals × State => x₁.1.n = x₂.1.n)
    (VG.RelCT.taint (A := sseTaint) (τV g.full) (fun t₁ t₂ ⟨x₁, x₂, _, h₁, h₂⟩ => (hr x₁ t₁ h₁).agree (hr x₂ t₂ h₂)) hc) hw

theorem stg_run {g : CallGeometry} {sp : BitVec 32} {u t : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (r : Run g sp u) (h : Stg (geometry g) u A live c t) : Run g sp t := h.fm.run r

/-- What `start` leaves. -/
def AtStart (g : CallGeometry) (sp : BitVec 32) (x : Vals × State) (t : State) : Prop :=
  RunBase g sp x ∧ Stg (geometry g) x.2 (aStart x.1) live0
    (decide (x.1.p % 2 = 1) && decide (x.1.p * x.1.q = x.1.n)) t

/-- Before the product: the guard in `sG`. -/
def AtBal (g : CallGeometry) (sp : BitVec 32) (x : Vals × State) (t : State) : Prop :=
  RunBase g sp x ∧ Stg (geometry g) x.2 (aStart x.1) live0 (decide (x.1.p % 2 = 1)) t ∧
    (slot t.mem g.base sG = 0 ↔ BalN g x.1.n)

/-- After the product. -/
def AtProd (g : CallGeometry) (sp : BitVec 32) (x : Vals × State) (t : State) : Prop :=
  RunBase g sp x ∧ Stg (geometry g) x.2 (aStart x.1) live0 (decide (x.1.p % 2 = 1)) t ∧
    val32 t.mem (geometry g).B (arr (geometry g).w aVQ) (2 * (geometry g).w) = x.1.p * x.1.q

theorem startBal_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State}
    (h : RunBase g sp x ∧ Stg (geometry g) x.2 (aStart x.1) live0 (decide (x.1.p % 2 = 1)) t) :
    WP isa (.block (VG.Impl.Rsa.X86.WordModRt.balanced (lay g.full) 1 (pLenArg g.full) (qLenArg g.full) aN sG)) t
      (AtBal g sp x) := by
  obtain ⟨⟨r, b⟩, h6⟩ := h
  obtain ⟨ap, -, hap, -, parg⟩ := b.pLen
  obtain ⟨aq, -, haq, -, qarg⟩ := b.qLen
  have ep := r.1.arg parg hap (pLen_lt g.full)
  have eq := r.1.arg qarg haq (qLen_lt g.full)
  refine WP.mono (h6.balanced_ok rfl (h6.arg parg (Geo.pLen_le rfl)) (h6.arg qarg (qLen_le_ws _ _)) hap haq (by decide))
    fun t7 ⟨h7, an, han, cn, _, hg⟩ => ⟨⟨r, b⟩, h7, ?_⟩
  have ea := (stg_run r h6).1.arg cn han (nLen_lt g.full)
  have nv : num t.mem g.base (geometry g).w aN = x.1.n := h6.arrs.get (by decide)
  have tp : 2 ^ 31 ≤ mw t.mem g.base (geometry g).w aN ((geometry g).w - 1) ↔
      2 ^ (32 * (geometry g).w - 1) ≤ x.1.n := by
    rw [← nv]; exact top_iff h6.ws.ws.wpos
  refine hg.trans ?_
  subst ea ep eq
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, tp.mp e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, tp.mpr e⟩⟩

theorem startGuard_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State} (h : AtBal g sp x t) :
    WP isa (.block [.mov .eax (.mem (VG.Impl.Mont.X86.sc sG)), .alu .cmp .eax (.imm 0)]) t fun t' =>
      AtBal g sp x t' ∧ t'.zf = some (decide (slot t'.mem g.base sG = 0)) := by
  obtain ⟨rb, hs, hg⟩ := h
  refine wp_movS (readSrc_sc hs.ws.ws.workspace (by have := hs.ws.ws.hdr_le; unfold sG hdr at *; omega_using [this]))
    fun u U _ => wp_cmpi fun t' T _ z => WP.block_nil ?_
  have hs' := (hs.regs U.keeps U.mem (by decide)).regs (T.keeps []) T.mem (by decide)
  have mm : t'.mem = t.mem := T.mem.trans U.mem
  have sl : slot t'.mem g.base sG = slot t.mem g.base sG := by rw [mm]
  refine ⟨⟨rb, hs', by rw [sl]; exact hg⟩, ?_⟩
  rw [z, U.gpr, sub0_beq, sl]; rfl

/-- Under the guard, the product over the primes' `w / 2` words. -/
theorem halfProd_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State}
    (h : AtBal g sp x t ∧ BalN g x.1.n) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulHalf (lay g.full) aVQ aP aQ) t (AtProd g sp x) := by
  obtain ⟨⟨⟨r, b⟩, hs, _⟩, bal⟩ := h
  obtain ⟨a, -, ha, plt, parg⟩ := b.pLen
  obtain ⟨a', -, ha', qlt, qarg⟩ := b.qLen
  have ea := r.1.arg parg ha (pLen_lt g.full)
  have ea' := r.1.arg qarg ha' (qLen_lt g.full)
  subst ea ea'
  obtain ⟨h8, hp, hq, -, -⟩ := bal
  have e8 : 32 * ((geometry g).w / 2) = 8 * (g.args (pLenArg g.full)).toNat := by
    simp only [geometry, Geo.w, VG.Proof.Rsa.X86.KeyRt.kw, Spec.Rsa.modulusWords]; omega_using [h8, hp]
  exact WP.mono (hs.mulHalf_ok rfl (o := aVQ) (a := aP) (b := aQ) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by show x.1.p < _; rw [e8]; exact plt)
    (by show x.1.q < _; rw [e8, show 8 * (g.args (pLenArg g.full)).toNat = 8 * (g.args (qLenArg g.full)).toNat by
      omega_using [hp, hq]]; exact qlt)) fun _ ⟨ht, e⟩ => ⟨⟨r, b⟩, ht, e⟩

theorem start_relCT {g : CallGeometry} {sp : BitVec 32} (ck : KcCk g.full) :
    RelCT isa (Both₂ fun x t => RunBase g sp x ∧ t = x.2) (start g.full) (Both₂ (AtStart g sp)) := by
  unfold start
  simp only [seqs]
  -- `setOne` and `bitOf`.
  refine VG.RelCT.assoc (VG.RelCT.seq (R := Both₂ fun x t => RunBase g sp x ∧
    Stg (geometry g) x.2 (aStart x.1) live0 (decide (x.1.p % 2 = 1)) t)
    (taintLift ck.first (fun x t h => h.2 ▸ h.1.1) fun x t h => by
      obtain ⟨hb, rfl⟩ := h; exact WP.mono (first_ok hb.2 rfl) fun _ ht => ⟨hb, ht⟩) ?_)
  -- The guard.
  refine VG.RelCT.seq (R := Both₂ (AtBal g sp))
    (taintLift ck.bal (fun x t h => stg_run h.1.1 h.2) fun x t h => startBal_ok h) ?_
  -- The product `p q`: over the primes' `w / 2` words where the guard holds.
  refine VG.RelCT.seq (R := Both₂ (AtProd g sp)) ?_ ?_
  · unfold VG.Impl.Rsa.X86.WordModRt.ifBalanced
    have zEq : ∀ {t₁ t₂ : State}, Both₂ (fun x t => AtBal g sp x t ∧ t.zf = some (decide (slot t.mem g.base sG = 0)))
        t₁ t₂ → t₁.zf = t₂.zf := fun {t₁ t₂} ⟨x₁, x₂, hn, ⟨g₁, z₁⟩, ⟨g₂, z₂⟩⟩ => by
      rw [z₁, z₂]
      have : (slot t₁.mem g.base sG = 0) ↔ (slot t₂.mem g.base sG = 0) := by
        rw [g₁.2.2, g₂.2.2]; change BalN g x₁.1.n ↔ BalN g x₂.1.n; rw [hn]
      simp only [this]
    refine VG.RelCT.seq (R := Both₂ fun x t => AtBal g sp x t ∧ t.zf = some (decide (slot t.mem g.base sG = 0)))
      (taintLift ck.guard (fun x t h => stg_run h.1.1 h.2.1) fun x t h => startGuard_ok h)
      (VG.RelCT.ite (M := isa) (c := .e) (fun t₁ t₂ h => zEq h) ?_ ?_)
    · refine (relLift (Rel := fun x₁ x₂ : Vals × State => x₁.1.n = x₂.1.n)
        (P := fun x t => AtBal g sp x t ∧ BalN g x.1.n) ?_ fun x t h => halfProd_ok h).mono ?_ fun _ _ h => h
      · refine fun t₁ t₂ t₁' t₂' s₁ s₂ hp e₁ e₂ => ?_
        obtain ⟨x₁, x₂, _, h₁, h₂⟩ := hp
        exact VG.Proof.Rsa.X86.WordRt.mulHalf_relCT (τ := τV g.full) (Fr := Run g sp) (B := g.base) (Z := g.size)
          (fun _ _ a b => a.agree b) (fun f K d e O => f.frame K d e O) (τV_regs g.full)
          (by show 1 ≤ VG.Proof.Rsa.X86.KeyRt.kw _; exact h₁.1.2.1.ws.kw_pos)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ck.half.c₀ ck.half.c₁ ck.half.c₂ _ _ _ _ _ _
          ⟨⟨h₁.1.2.1.ws, stg_run h₁.1.1.1 h₁.1.2.1⟩, ⟨h₂.1.2.1.ws, stg_run h₂.1.1.1 h₂.1.2.1⟩⟩ e₁ e₂
      · rintro t₁ t₂ ⟨hb, et⟩
        have et₂ : isa.eval .e t₂ = some true := (zEq hb).symm.trans et
        obtain ⟨x₁, x₂, hn, ⟨g₁, z₁⟩, ⟨g₂, z₂⟩⟩ := hb
        have b₁ : BalN g x₁.1.n := g₁.2.2.mp (by
          change t₁.zf = _ at et; rw [z₁] at et; simpa using et)
        have b₂ : BalN g x₂.1.n := g₂.2.2.mp (by
          change t₂.zf = _ at et₂; rw [z₂] at et₂; simpa using et₂)
        exact ⟨x₁, x₂, hn, ⟨g₁, b₁⟩, ⟨g₂, b₂⟩⟩
    · refine (relLift (Rel := fun x₁ x₂ : Vals × State => x₁.1.n = x₂.1.n) (P := AtBal g sp) ?_ fun x t h =>
        WP.mono (h.2.1.mulWide_ok rfl (o := aVQ) (a := aP) (b := aQ) (by decide) (by decide) (by decide) (by decide)
          (by decide)) fun _ ⟨ht, e⟩ => ⟨h.1, ht, e⟩).mono ?_ fun _ _ h => h
      · refine fun t₁ t₂ t₁' t₂' s₁ s₂ hp e₁ e₂ => ?_
        obtain ⟨x₁, x₂, _, h₁, h₂⟩ := hp
        exact VG.Proof.Rsa.X86.WordRt.mulRows_relCT (τ := τV g.full) (Fr := Run g sp) (B := g.base) (Z := g.size)
          (fun _ _ a b => a.agree b) (fun f K d e O => f.frame K d e O) (τV_regs g.full)
          (rows := none) (by show 1 ≤ VG.Proof.Rsa.X86.KeyRt.kw _; exact h₁.2.1.ws.kw_pos) (Nat.le_refl _)
          (fun k hk => by cases hk) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ck.rows.c₀ ck.rows.c₁ ck.rows.c₂ _ _ _ _ _ _
          ⟨⟨h₁.2.1.ws, stg_run h₁.1.1 h₁.2.1⟩, ⟨h₂.2.1.ws, stg_run h₂.1.1 h₂.2.1⟩⟩ e₁ e₂
      · rintro t₁ t₂ ⟨⟨x₁, x₂, hn, ⟨g₁, _⟩, ⟨g₂, _⟩⟩, _⟩
        exact ⟨x₁, x₂, hn, g₁, g₂⟩
  · -- `p q = n`, and'ed into the mask.
    refine taintLift ck.eqAcc (fun x t h => stg_run h.1.1 h.2.1) fun x t h => ?_
    refine WP.seq (WP.mono (h.2.1.eqWide_ok rfl (o := aVQ) (n := aN) (by decide) (by decide)) fun t1 ⟨h1, e1⟩ => ?_)
    refine WP.mono (h1.acc_ok (d := decide (x.1.p * x.1.q = x.1.n)) ?_) fun _ ht => ⟨h.1, ht⟩
    rw [e1, h.2.2]
    change (if x.1.p * x.1.q = x.1.n then 1 else 0) = _
    by_cases hh : x.1.p * x.1.q = x.1.n <;> simp [hh]

/-- Before the guard's branch: `p - 1`, `q - 1`, and the guard in `sG`. -/
def AtGuard (g : CallGeometry) (sp : BitVec 32) (x : Vals × State) (t : State) : Prop :=
  RunBase g sp x ∧ (∃ c, Stg (geometry g) x.2 (aFin x.1) liveFin c t) ∧
    (slot t.mem g.base sG = 0 ↔ BalN g x.1.n)

/-- After either branch: the frame. -/
def Done (g : CallGeometry) (sp : BitVec 32) (t₁ t₂ : State) : Prop :=
  ∃ u₁ u₂, (Run g sp u₁ ∧ Fm (geometry g) u₁ t₁) ∧ (Run g sp u₂ ∧ Fm (geometry g) u₂ t₂)

theorem guardPre_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State} (h : AtStart g sp x t) :
    WP isa (seqs [VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aM1 aP, .block (VG.Impl.Rsa.X86.KeyRt.clrLow (lay g.full) aM1),
      VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aM2 aQ, .block (VG.Impl.Rsa.X86.KeyRt.clrLow (lay g.full) aM2),
      .block (VG.Impl.Rsa.X86.WordModRt.balanced (lay g.full) 1 (pLenArg g.full) (qLenArg g.full) aN sG)]) t
      (AtGuard g sp x) := by
  obtain ⟨⟨r, b⟩, h⟩ := h
  obtain ⟨ap, -, hap, -, parg⟩ := b.pLen
  obtain ⟨aq, -, haq, -, qarg⟩ := b.qLen
  have ep := r.1.arg parg hap (pLen_lt g.full)
  have eq := r.1.arg qarg haq (qLen_lt g.full)
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (h.copy_ok rfl (o := aM1) (a := aP) (by decide) (by decide) (by decide)) fun t3 h3 => ?_
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (h3.clrLow_ok rfl (j := aM1) (by decide)) fun t4 h4 => ?_
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (h4.copy_ok rfl (o := aM2) (a := aQ) (by decide) (by decide) (by decide)) fun t5 h5 => ?_
  rw [wp_seqs_cons (by simp)]
  refine WP.mono (h5.clrLow_ok rfl (j := aM2) (by decide)) fun t6 h6 => ?_
  have h6' : Stg (geometry g) x.2 (aFin x.1) liveFin _ t6 := h6.congr rfl
  refine WP.mono (h6'.balanced_ok rfl (h6'.arg parg (Geo.pLen_le rfl)) (h6'.arg qarg (qLen_le_ws _ _)) hap haq
    (by decide))
    fun t7 ⟨h7, an, han, cn, _, hg⟩ => ⟨⟨r, b⟩, ⟨_, h7⟩, ?_⟩
  have ea := (stg_run r h6').1.arg cn han (nLen_lt g.full)
  have nv : num t6.mem g.base (geometry g).w aN = x.1.n := h6'.arrs.get (by decide)
  have tp : 2 ^ 31 ≤ mw t6.mem g.base (geometry g).w aN ((geometry g).w - 1) ↔
      2 ^ (32 * (geometry g).w - 1) ≤ x.1.n := by
    rw [← nv]; exact top_iff h6'.ws.ws.wpos
  refine hg.trans ?_
  subst ea ep eq
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, tp.mp e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, tp.mpr e⟩⟩

theorem guard_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State} (h : AtGuard g sp x t) :
    WP isa (.block [.mov .eax (.mem (VG.Impl.Mont.X86.sc sG)), .alu .cmp .eax (.imm 0)]) t fun t' =>
      AtGuard g sp x t' ∧ t'.zf = some (decide (slot t'.mem g.base sG = 0)) := by
  obtain ⟨rb, ⟨c, hs⟩, hg⟩ := h
  refine wp_movS (readSrc_sc hs.ws.ws.workspace (by have := hs.ws.ws.hdr_le; unfold sG hdr at *; omega_using [this]))
    fun u U _ => wp_cmpi fun t' T _ z => WP.block_nil ?_
  have hs' := (hs.regs U.keeps U.mem (by decide)).regs (T.keeps []) T.mem (by decide)
  have mm : t'.mem = t.mem := T.mem.trans U.mem
  have sl : slot t'.mem g.base sG = slot t.mem g.base sG := by rw [mm]
  refine ⟨⟨rb, ⟨c, hs'⟩, by rw [sl]; exact hg⟩, ?_⟩
  rw [z, U.gpr, sub0_beq, sl]; rfl

theorem bits_ok {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State} (h : AtGuard g sp x t) :
    WP isa (bitsBranch g.full) t fun t' => Run g sp x.2 ∧ Fm (geometry g) x.2 t' := by
  obtain ⟨⟨r, b⟩, ⟨c, hs⟩, _⟩ := h
  unfold bitsBranch
  split
  · refine WP.seq (WP.mono (hs.productsP_ok rfl b.qLen) fun t1 ⟨_, _, _, _, h1⟩ => ?_)
    exact WP.mono (dBits_ok (g := geometry g) h1 rfl) fun _ ⟨_, _, _, _, _, _, h2⟩ => ⟨r, h2.fm⟩
  · exact WP.mono (hs.productsP_ok rfl b.qLen) fun _ ⟨_, _, _, _, h1⟩ => ⟨r, h1.fm⟩

/-- Under the guard, a run is in the word steps. -/
theorem AtGuard.win {g : CallGeometry} {sp : BitVec 32} {x : Vals × State} {t : State} (h : AtGuard g sp x t)
    (bal : BalN g x.1.n) : WIn g sp (g.args (pLenArg g.full)).toNat x.2 t := by
  obtain ⟨⟨r, b⟩, ⟨c, hs⟩, _⟩ := h
  obtain ⟨a, -, ha, -, parg⟩ := b.pLen
  have ea := r.1.arg parg ha (pLen_lt g.full)
  subst ea
  obtain ⟨h8, hp, -, h128, -⟩ := bal
  refine ⟨r, hs.fm, ⟨parg, ha⟩, ?_, ?_⟩
  · simp only [wq]; omega_using [hp, h128]
  · simp only [wq, geometry, Geo.w, VG.Proof.Rsa.X86.KeyRt.kw, Spec.Rsa.modulusWords]; omega_using [hp, h128]

theorem crtChecks_relCT {g : CallGeometry} {sp : BitVec 32} (ck : KcCk g.full) :
    RelCT isa (Both₂ (AtStart g sp)) (crtChecks g.full (wordBranch g.full) (bitsBranch g.full)) (Done g sp) := by
  unfold crtChecks
  refine RelCT.seqs_append (l₁ := [VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aM1 aP,
      .block (VG.Impl.Rsa.X86.KeyRt.clrLow (lay g.full) aM1), VG.Impl.Rsa.X86.KeyRt.copy (lay g.full) aM2 aQ,
      .block (VG.Impl.Rsa.X86.KeyRt.clrLow (lay g.full) aM2),
      .block (VG.Impl.Rsa.X86.WordModRt.balanced (lay g.full) 1 (pLenArg g.full) (qLenArg g.full) aN sG)])
    (l₂ := [VG.Impl.Rsa.X86.WordModRt.ifBalanced sG (wordBranch g.full) (bitsBranch g.full)]) (by simp) (by simp)
    (VG.RelCT.seq (taintLift ck.pre (fun x t h => stg_run h.1.1 h.2) fun x t h => guardPre_ok h) ?_)
  show RelCT isa _ (VG.Impl.Rsa.X86.WordModRt.ifBalanced sG _ _) _
  unfold VG.Impl.Rsa.X86.WordModRt.ifBalanced
  have zEq : ∀ {t₁ t₂ : State}, Both₂ (fun x t => AtGuard g sp x t ∧ t.zf = some (decide (slot t.mem g.base sG = 0)))
      t₁ t₂ → t₁.zf = t₂.zf := fun {t₁ t₂} ⟨x₁, x₂, hn, ⟨g₁, z₁⟩, ⟨g₂, z₂⟩⟩ => by
    rw [z₁, z₂]
    have : (slot t₁.mem g.base sG = 0) ↔ (slot t₂.mem g.base sG = 0) := by
      rw [g₁.2.2, g₂.2.2]; change BalN g x₁.1.n ↔ BalN g x₂.1.n; rw [hn]
    simp only [this]
  refine VG.RelCT.seq (R := Both₂ fun x t => AtGuard g sp x t ∧ t.zf = some (decide (slot t.mem g.base sG = 0)))
    (taintLift ck.guard (fun x t h => stg_run h.1.1 h.2.1.choose_spec) fun x t h => guard_ok h)
    (VG.RelCT.ite (M := isa) (c := .e) (fun t₁ t₂ h => zEq h) ?_ ?_)
  · -- Under the guard: the word steps.
    refine (wBranch (sp := sp) (a := (g.args (pLenArg g.full)).toNat) ck).mono ?_
      fun _ _ ⟨u₁, u₂, _, w₁, w₂⟩ => ⟨u₁, u₂, ⟨w₁.1, w₁.2.1⟩, ⟨w₂.1, w₂.2.1⟩⟩
    rintro t₁ t₂ ⟨hb, et⟩
    have et₂ : isa.eval .e t₂ = some true := (zEq hb).symm.trans et
    obtain ⟨x₁, x₂, _, ⟨g₁, z₁⟩, ⟨g₂, z₂⟩⟩ := hb
    have b₁ : BalN g x₁.1.n := g₁.2.2.mp (by
      change t₁.zf = _ at et; rw [z₁] at et; simpa using et)
    have b₂ : BalN g x₂.1.n := g₂.2.2.mp (by
      change t₂.zf = _ at et₂; rw [z₂] at et₂; simpa using et₂)
    exact ⟨x₁.2, x₂.2, trivial, g₁.win b₁, g₂.win b₂⟩
  · -- Else bit by bit.
    refine ((taintLift (P := AtGuard g sp) ck.bits (fun x t h => stg_run h.1.1 h.2.1.choose_spec)
      fun x t h => bits_ok h).mono (fun t₁ t₂ ⟨⟨x₁, x₂, hn, ⟨g₁, _⟩, ⟨g₂, _⟩⟩, _⟩ => ⟨x₁, x₂, hn, g₁, g₂⟩)
      fun _ _ ⟨x₁, x₂, _, h₁, h₂⟩ => ⟨x₁.2, x₂.2, h₁, h₂⟩)

/-! ## `sized` -/

theorem body_eq (full : Bool) : (if full then keyBody full else crtBody full) =
    seqs [start full, crtChecks full (wordBranch full) (bitsBranch full)] := by
  cases full <;> rfl

theorem loads_run {g : CallGeometry} {sp : BitVec 32} {s t : State} (h : Run g sp s) (it : Inputs g t)
    (K : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t) : Run g sp t :=
  ⟨it, ⟨⟨by rw [K.1 _ (by decide)]; exact h.2.1.1.1, by rw [K.2.2, K.1 _ (by decide)]; exact h.2.1.1.2⟩,
    by rw [K.1 _ (by decide)]; exact h.2.1.2.1, by rw [K.2.2, K.1 _ (by decide)]; exact h.2.1.2.2⟩,
    (K.1 _ (by decide)).trans h.2.2⟩

/-- Two runs of `sized` with the same `n` leak the same trace. -/
theorem sized_relCT (g : CallGeometry) (len : Lengths g) (sp : BitVec 32) :
    RelCT isa (fun s₁ s₂ => (Run g sp s₁ ∧ Run g sp s₂) ∧ inputBytes g s₁.mem 0 = inputBytes g s₂.mem 0)
      (sized g.full) fun _ _ => True := by
  have ck := kcCk g.full
  unfold sized
  simp only [seqs]
  refine VG.RelCT.seq (R := Both₂ fun x t => RunBase g sp x ∧ t = x.2) ?_ (VG.RelCT.seq (R := Done g sp) ?_ ?_)
  · obtain ⟨_, hc⟩ := ck.loads
    have T := VG.RelCT.wpDep (VG.RelCT.taint (A := sseTaint) (τV g.full)
      (P := fun s₁ s₂ => (Run g sp s₁ ∧ Run g sp s₂) ∧ inputBytes g s₁.mem 0 = inputBytes g s₂.mem 0)
      (fun t₁ t₂ h => h.1.1.agree h.1.2) hc)
      (F := fun (σ t : State) => Run g sp t ∧ BodyIn (geometry g) (numbers g σ.mem) t) fun s₁ s₂ h =>
        ⟨WP.mono (loads_ok h.1.1.1 len h.1.1.2.1.1.1) fun t ⟨it, b, _, K⟩ => ⟨loads_run h.1.1 it K, b⟩,
          WP.mono (loads_ok h.1.2.1 len h.1.2.2.1.1.1) fun t ⟨it, b, _, K⟩ => ⟨loads_run h.1.2 it K, b⟩⟩
    refine T.mono (fun _ _ h => h) ?_
    rintro t₁ t₂ ⟨_, σ₁, σ₂, hp, ⟨r₁, b₁⟩, ⟨r₂, b₂⟩⟩
    refine ⟨(numbers g σ₁.mem, t₁), (numbers g σ₂.mem, t₂), ?_, ⟨⟨r₁, b₁⟩, rfl⟩, ⟨⟨r₂, b₂⟩, rfl⟩⟩
    show Spec.Rsa.os2ip (inputBytes g σ₁.mem 0) = Spec.Rsa.os2ip (inputBytes g σ₂.mem 0)
    rw [hp.2]
  · rw [body_eq]
    exact RelCT.seqs_cons (by simp) (start_relCT ck) (crtChecks_relCT ck)
  · obtain ⟨_, hc⟩ := ck.last
    exact VG.RelCT.taint (A := sseTaint) (τV g.full)
      (fun t₁ t₂ ⟨_, _, ⟨r₁, f₁⟩, ⟨r₂, f₂⟩⟩ => (f₁.run r₁).agree (f₂.run r₂)) hc

open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum.X86 VG.Proof.Dsa.X86
open VG.Impl.Rsa.X86.KeyCheckRt (sized)
open VG.Proof.Bignum.X86.PublicRt (Both relCT_narrow)

/-- What the runs of `sized` from the states themselves need: the inputs, `esp`, and the arguments apart
from what the body writes. -/
def SizedAt (g : CallGeometry) (sp : BitVec 32) (s : State) : Prop :=
  Inputs g s ∧ s.gpr .esp = sp ∧ sp.toNat + argSpan g.full ≤ 2 ^ 32 ∧
    ∀ r ∈ g.writes, Region.Disjoint ⟨sp.setWidth 64, argSpan g.full⟩ r

theorem narrow_inputs {g : CallGeometry} {s : State} (h : Inputs g s) :
    Inputs g (s.withRegions (s.rd ++ s.wr) g.writes) := by
  refine ⟨⟨⟨h.ws.workspace.edi, by simp [State.withRegions, CallGeometry.writes], h.ws.workspace.nowrap,
      h.ws.workspace.stk⟩, h.ws.fits, h.ws.wpos, h.ws.wle⟩, h.lower, h.upper,
    fun i hi => ⟨⟨?_, (h.arguments i hi).stack.apart⟩, (h.arguments i hi).value⟩, h.stackApart, h.inputPositive,
    h.inputBound, h.inputFit, fun j hj => ?_, h.inputApart, h.room⟩
  · obtain ⟨r, hr, hc⟩ := (h.arguments i hi).stack.read
    exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r, hr, hc⟩ := h.inputRead j hj
    exact ⟨r, List.mem_append_left _ hr, hc⟩

theorem narrow_run {g : CallGeometry} {sp : BitVec 32} {s : State} (S : SizedAt g sp s) :
    Run g sp (s.withRegions (s.rd ++ s.wr) g.writes) := by
  obtain ⟨h, esp, fit, apart⟩ := S
  obtain ⟨low8, room8⟩ := Scr.room8 h.ws.workspace
  refine ⟨narrow_inputs h, ⟨⟨?_, fun r hr => ?_⟩, low8, fun r hr => ?_⟩, esp⟩
  · show (s.gpr .esp).toNat + argSpan g.full ≤ _; rw [esp]; exact fit
  · show Region.Disjoint ⟨(s.gpr .esp).setWidth 64, argSpan g.full⟩ r; rw [esp]; exact apart r hr
  · change r ∈ [(⟨g.base, g.size⟩ : Region)] at hr
    rw [List.mem_singleton.mp hr]; exact room8

theorem sizedNarrow_relCT (g : CallGeometry) (len : Lengths g) (sp : BitVec 32) :
    RelCT isa (fun s₁ s₂ => Both (SizedAt g sp) s₁ s₂ ∧ inputBytes g s₁.mem 0 = inputBytes g s₂.mem 0)
      (sized g.full) fun _ _ => True := by
  refine relCT_narrow (Pn := fun s₁ s₂ => (Run g sp s₁ ∧ Run g sp s₂) ∧ inputBytes g s₁.mem 0 = inputBytes g s₂.mem 0)
    (fun s => s.rd ++ s.wr) (fun _ => g.writes) (fun s₁ s₂ ⟨⟨S₁, S₂⟩, hn⟩ => ?_) (sized_relCT g len sp)
  have cov : ∀ {s : State}, SizedAt g sp s → Covers g.writes s.wr := by
    intro s S
    apply Covers.of_forall
    intro r hr
    simp only [CallGeometry.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact Covers.of_mem (by simpa using S.1.ws.workspace.wr)
  have wp : ∀ {s : State}, SizedAt g sp s →
      ∃ F, WP isa (sized g.full) (s.withRegions (s.rd ++ s.wr) g.writes) F :=
    fun S => ⟨_, sized_wp (narrow_inputs S.1) len (by rw [State.withRegions_gpr, S.2.1]; exact S.2.2.1)⟩
  exact ⟨Covers.append_left (Covers.refl _) (Covers.right (cov S₁)), cov S₁,
    Covers.append_left (Covers.refl _) (Covers.right (cov S₂)), cov S₂, wp S₁, wp S₂,
    ⟨narrow_run S₁, narrow_run S₂⟩, hn⟩

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcExponentTiming`, which only this module used -/

section

/-! # Exponent-validation traces depend only on the declared public exponent bytes -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum VG.Proof.Bignum.X86

theorem exponent_trace {g : CallGeometry} {s t : State}
    (H : Pair g s t)
    (same : Spec.Rsa.bytesAt s.mem (byteAddr (g.args 2)) (g.args 3).toNat =
      Spec.Rsa.bytesAt t.mem (byteAddr (g.args 2)) (g.args 3).toNat)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 2)) exponentCheck) s tr sf) (F : Exec isa (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 2)) exponentCheck) t ur tf) : tr = ur := by
  cases E with
  | seq E1 E2 =>
    cases F with
    | seq F1 F2 =>
      have T1 := (loadArguments_relCT 2 3 (g.args 2) (g.args 3) _ _ _ _ _ _
        ⟨H.agree, (H.left.arguments 2 (by cases g.full <;> decide)).readSrc, (H.right.arguments 2 (by cases g.full <;> decide)).readSrc,
          (H.left.arguments 3 (by cases g.full <;> decide)).readSrc, (H.right.arguments 3 (by cases g.full <;> decide)).readSrc⟩ E1 F1).1
      obtain ⟨Ps, Cs, Ms, Ks⟩ := wp_result (argumentPair_ok (by decide) (by decide)
        (H.left.arguments 2 (by cases g.full <;> decide)).readSrc (H.left.arguments 3 (by cases g.full <;> decide)).readSrc) E1
      obtain ⟨Pt, Ct, Mt, Kt⟩ := wp_result (argumentPair_ok (by decide) (by decide)
        (H.right.arguments 2 (by cases g.full <;> decide)).readSrc (H.right.arguments 3 (by cases g.full <;> decide)).readSrc) F1
      have T2 := exponentCheck_trace (ep := g.args 2)
        (eb := Spec.Rsa.bytesAt s.mem (byteAddr (g.args 2)) (g.args 3).toNat)
        (by rw [bytesAt_length]; exact H.left.inputPositive 1 (by cases g.full <;> decide))
        (by rw [bytesAt_length]; exact (g.args 3).isLt)
        (by rw [bytesAt_length]; exact H.left.inputFit 1 (by cases g.full <;> decide))
        (by rw [bytesAt_length, Ks.2.1, Ks.2.2]; exact H.left.inputRead 1 (by cases g.full <;> decide))
        (by rw [bytesAt_length, Kt.2.1, Kt.2.2]; exact H.right.inputRead 1 (by cases g.full <;> decide))
        (by intro i hi; rw [Ms]; simp only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range])
        (by
          intro i hi
          rw [Mt]
          have Eq := List.getElem_of_eq same hi
          simpa only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range] using Eq.symm)
        Ps Pt (by rw [bytesAt_length, BitVec.ofNat_toNat]; exact Cs)
        (by rw [bytesAt_length, BitVec.ofNat_toNat]; exact Ct) E2 F2
      rw [T1, T2]

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # Public exponent rejection and width dispatch have matching traces -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum.X86 VG.Impl.Rsa.X86.KeyCheck
open VG.Impl.Rsa.X86.KeyCheckRt (checkExponent)

def ExponentPair (g : CallGeometry) (sp : BitVec 32) (s t : State) : Prop :=
  ((Pair g s t ∧ s.gpr .esp = sp) ∧
    ∃ b : Bool, s.gpr .eax = BitVec.ofNat 32 b.toNat ∧ t.gpr .eax = BitVec.ofNat 32 b.toNat) ∧
  inputBytes g s.mem 0 = inputBytes g t.mem 0

theorem scan_relCT (g : CallGeometry) (sp : BitVec 32) :
    RelCT isa (fun s t => ((Pair g s t ∧ s.gpr .esp = sp) ∧ inputBytes g s.mem 1 = inputBytes g t.mem 1) ∧
      inputBytes g s.mem 0 = inputBytes g t.mem 0)
      (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 2)) VG.Impl.Bignum.X86.exponentCheck)
      (ExponentPair g sp) := by
  intro s t tr ur sf tf ⟨⟨⟨h, esp⟩, same⟩, same0⟩ es et
  have trace := exponent_trace h same es et
  obtain ⟨vs, ms, ks⟩ := wp_result (exponent_ok h.left) es
  obtain ⟨vt, mt, kt⟩ := wp_result (exponent_ok h.right) et
  refine ⟨trace, ⟨⟨h.keepMem ks kt (by decide) (by decide) ms mt, (ks.1 _ (by decide)).trans esp⟩, _, vs, ?_⟩,
    by rw [ms, mt]; exact same0⟩
  change tf.gpr .eax = BitVec.ofNat 32 (Spec.Rsa.exponentValid (Spec.Rsa.os2ip (inputBytes g s.mem 1))).toNat
  rw [same]; exact vt

theorem flag_relCT (g : CallGeometry) (sp : BitVec 32) :
    RelCT isa (ExponentPair g sp) (.block [.alu .cmp .eax (.imm 0)])
      (fun s t => ((Pair g s t ∧ s.gpr .esp = sp) ∧ s.zf = t.zf) ∧ inputBytes g s.mem 0 = inputBytes g t.mem 0) := by
  have trace : RelCT isa (fun _ _ => True) (.block [.alu .cmp .eax (.imm 0)]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (hc := .block [])
    rfl
  intro s t tr ur sf tf ⟨⟨⟨h, esp⟩, b, vs, vt⟩, same0⟩ es et
  obtain ⟨zs, ms, ks⟩ := wp_result (exponentFlag_ok b vs) es
  obtain ⟨zt, mt, kt⟩ := wp_result (exponentFlag_ok b vt) et
  exact ⟨(trace _ _ _ _ _ _ trivial es et).1,
    ⟨⟨h.keepMem ks kt (by simp) (by simp) ms mt, (ks.1 _ (by simp)).trans esp⟩, zs.trans zt.symm⟩,
    by rw [ms, mt]; exact same0⟩

theorem failure_relCT : RelCT isa (fun _ _ => True) failure (fun _ _ => True) := by
  apply RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (hc := .block [])
  rfl

theorem checkExponent_relCT (g : CallGeometry) (len : Lengths g) (sp : BitVec 32)
    (fit : sp.toNat + argSpan g.full ≤ 2 ^ 32)
    (apart : ∀ r ∈ g.writes, Region.Disjoint ⟨sp.setWidth 64, argSpan g.full⟩ r) :
    RelCT isa (fun s t => ((Pair g s t ∧ s.gpr .esp = sp) ∧ inputBytes g s.mem 1 = inputBytes g t.mem 1) ∧
      inputBytes g s.mem 0 = inputBytes g t.mem 0)
      (checkExponent g.full) (fun _ _ => True) := by
  apply VG.RelCT.seq (scan_relCT g sp)
  apply VG.RelCT.seq (flag_relCT g sp)
  apply VG.RelCT.ite (M := isa) (c := .e)
  · exact fun _ _ h => h.1.2
  · exact failure_relCT.mono (fun _ _ _ => trivial) (fun _ _ h => h)
  · exact (sizedNarrow_relCT g len sp).mono
      (fun _ _ h => ⟨⟨⟨h.1.1.1.1.left, h.1.1.1.2, fit, apart⟩,
        ⟨h.1.1.1.1.right, h.1.1.1.1.sp.symm.trans h.1.1.1.2, fit, apart⟩⟩, h.1.2⟩)
      (fun _ _ h => h)
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # Key-validation timing reveals only the public modulus and exponent -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum.X86 VG.Impl.Rsa.X86.KeyCheck
open VG.Impl.Rsa.X86.KeyCheckRt (body checkExponent)

theorem modulus_relCT (g : CallGeometry) :
    RelCT isa (Pair g) (.seq (.block (VG.Impl.Rsa.X86.CrtValues.inputArgs 0))
      (.block VG.Impl.Bignum.X86.modulusCheck)) (fun _ _ => True) := by
  have check : RelCT isa (VG.X86.Taint.Agree loadTaint) (.block VG.Impl.Bignum.X86.modulusCheck)
      (fun _ _ => True) := by
    apply RelCT.taint (A := taint) loadTaint (fun _ _ h => h) (hc := .block [])
    rfl
  apply (VG.RelCT.seq (loadArguments_relCT 0 1 (g.args 0) (g.args 1)) check).mono
  · intro s t h
    exact ⟨h.agree,
      (h.left.arguments 0 (by cases g.full <;> decide)).readSrc,
      (h.right.arguments 0 (by cases g.full <;> decide)).readSrc,
      (h.left.arguments 1 (by cases g.full <;> decide)).readSrc,
      (h.right.arguments 1 (by cases g.full <;> decide)).readSrc⟩
  · exact fun _ _ h => h

theorem body_relCT (g : CallGeometry) (len : Lengths g) (sp : BitVec 32)
    (fit : sp.toNat + argSpan g.full ≤ 2 ^ 32)
    (apart : ∀ r ∈ g.writes, Region.Disjoint ⟨sp.setWidth 64, argSpan g.full⟩ r) :
    RelCT isa (fun s t => (Pair g s t ∧ s.gpr .esp = sp) ∧ inputBytes g s.mem 0 = inputBytes g t.mem 0 ∧
      inputBytes g s.mem 1 = inputBytes g t.mem 1) (body g.full) (fun _ _ => True) := by
  let r := fun s t => (Pair g s t ∧ s.gpr .esp = sp) ∧ inputBytes g s.mem 1 = inputBytes g t.mem 1 ∧ s.zf = t.zf ∧
    inputBytes g s.mem 0 = inputBytes g t.mem 0
  have branch : RelCT isa r (.ite .e (checkExponent g.full) failure) (fun _ _ => True) := by
    apply VG.RelCT.ite (M := isa) (c := .e) (P := r)
    · exact fun _ _ h => h.2.2.1
    · exact (checkExponent_relCT g len sp fit apart).mono (fun _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.2⟩)
        (fun _ _ h => h)
    · exact failure_relCT.mono (fun _ _ _ => trivial) (fun _ _ h => h)
  intro s t tr ur sf tf ⟨⟨h, esp⟩, modulus, exponent⟩ es et
  cases es with
  | @seq _ _ _ u _ _ _ e1 e2 =>
    cases et with
    | @seq _ _ _ v _ _ _ f1 f2 =>
      have eq1 := (modulus_relCT g _ _ _ _ _ _ h e1 f1).1
      obtain ⟨zs, ms, ks⟩ := wp_result (modulus_ok h.left len.lower len.upper) e1
      obtain ⟨zt, mt, kt⟩ := wp_result (modulus_ok h.right len.lower len.upper) f1
      have next := h.keepMem ks kt (by decide) (by decide) ms mt
      have flags : u.zf = v.zf := by
        rw [zs, zt]
        change some (Spec.Rsa.modulusValid (Spec.Rsa.os2ip (inputBytes g s.mem 0)) _) = _
        rw [modulus]; rfl
      have eq2 := (branch _ _ _ _ _ _ ⟨⟨next, (ks.1 _ (by decide)).trans esp⟩, by rw [ms, mt]; exact exponent, flags,
        by rw [ms, mt]; exact modulus⟩ e2 f2).1
      exact ⟨by rw [eq1, eq2], trivial⟩
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcEntryTiming`, which only this module used -/

section

/-! # Saving and restoring registers has a trace fixed by public addresses -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Dsa.X86 VG.Proof.Mont.X86.Dynamic

theorem entry_relCT (full : Bool) :
    RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ stackValue s (VG.Impl.Rsa.X86.KeyCheck.scratchArg full) = stackValue t (VG.Impl.Rsa.X86.KeyCheck.scratchArg full) ∧
      readSrc s (.mem (PublicFn.argument (VG.Impl.Rsa.X86.KeyCheck.scratchArg full))) = some (stackValue s (VG.Impl.Rsa.X86.KeyCheck.scratchArg full)) ∧
      readSrc t (.mem (PublicFn.argument (VG.Impl.Rsa.X86.KeyCheck.scratchArg full))) = some (stackValue t (VG.Impl.Rsa.X86.KeyCheck.scratchArg full)))
      (.block (VG.Impl.Rsa.X86.KeyCheck.entry full)) (VG.X86.Taint.Agree argumentTaint) := by
  unfold VG.Impl.Rsa.X86.KeyCheck.entry
  rw [List.append_assoc]
  apply VG.RelCT.block_append
  exact VG.RelCT.seq (scratchArgument_relCT (VG.Impl.Rsa.X86.KeyCheck.scratchArg full))
    (checkedProgramChange (τ' := { argumentTaint with regs := .ofList [.esp, .edi, .eax] })
      (hint := .block []) rfl rfl)

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcArgumentsEq`, which only this module used -/

section

/-! # Only the declared cdecl arguments matter to key-check caller geometry -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Bignum.X86

theorem Inputs.argsEq {g : CallGeometry} {s : State} {args : Nat → BitVec 32} (h : Inputs g s)
    (eq : ∀ i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full + 2, args i = g.args i) : Inputs {g with args := args} s := by
  have buffers (i : Nat) (hi : i + 1 < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full + 2) :
      ({g with args := args} : CallGeometry).buffer i = g.buffer i := by
    simp only [CallGeometry.buffer, eq i (by omega_using [hi]), eq (i + 1) hi]
  have writes : ({g with args := args} : CallGeometry).writes = g.writes := rfl
  refine ⟨h.ws, h.lower, h.upper, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.room⟩
  · intro i hi
    change CallArgument s g.base g.size i (args i)
    rw [eq i hi]
    exact h.arguments i hi
  · intro i hi r hr
    rw [writes] at hr
    exact h.stackApart i hi r hr
  · intro i hi; change 2 * i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full at hi; rw [buffers _ (by omega_using [hi])]; exact h.inputPositive i hi
  · intro i hi; change 2 * i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full at hi; rw [buffers _ (by omega_using [hi])]; exact h.inputBound i hi
  · intro i hi
    change 2 * i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full at hi
    rw [buffers _ (by omega_using [hi])]
    change (args (2 * i)).toNat + _ ≤ _
    rw [eq (2 * i) (by omega_using [hi])]
    exact h.inputFit i hi
  · intro i hi; change 2 * i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full at hi; rw [buffers _ (by omega_using [hi])]; exact h.inputRead i hi
  · intro i hi r hr; change 2 * i < VG.Impl.Rsa.X86.KeyCheck.scratchArg g.full at hi; rw [writes] at hr; rw [buffers _ (by omega_using [hi])]; exact h.inputApart i hi r hr

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! ### `Rsa.X86.KcObservations`, which only this module used -/

section

/-! # Public observations of both RSA key-validation contracts -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Impl.Rsa.X86.KeyCheck

theorem arguments_eq {full : Bool} {s t : State} (h : (contract full).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ ∀ i < scratchArg full + 2, arg s i = arg t i := by
  cases full
  · change (Proof.Rsa.checkCrtKeyContract abi 24).pub s t at h
    sig_pub [Proof.Rsa.checkCrtKeyContract, Proof.Rsa.checkCrtKeySig, abi, argSlots, argVal, argBytes] at h
    sig_split h
    constructor
    · assumption
    · intro i hi
      change i < 16 at hi
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega_using [hi]
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · change (Spec.Rsa.checkKeyContract abi 24).pub s t at h
    sig_pub [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argSlots, argVal, argBytes] at h
    sig_split h
    constructor
    · assumption
    · intro i hi
      change i < 18 at hi
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega_using [hi]
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem publicBytes_eq {full : Bool} {s t : State} (h : (contract full).pub s t) :
    inputBytes (caller full s) s.mem 0 = inputBytes (caller full t) t.mem 0 ∧
    inputBytes (caller full s) s.mem 1 = inputBytes (caller full t) t.mem 1 := by
  have args := arguments_eq h
  have leak : ((inputBytes (caller full s) s.mem 0) ++ (inputBytes (caller full s) s.mem 1)).map (·.toNat) =
      ((inputBytes (caller full t) t.mem 0) ++ (inputBytes (caller full t) t.mem 1)).map (·.toNat) := by
    cases full
    · change (Proof.Rsa.checkCrtKeyContract abi 24).pub s t at h
      sig_pub [Proof.Rsa.checkCrtKeyContract, Proof.Rsa.checkCrtKeySig, abi, argSlots, argVal, argBytes] at h
      exact h.2.1
    · change (Spec.Rsa.checkKeyContract abi 24).pub s t at h
      sig_pub [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argSlots, argVal, argBytes] at h
      exact h.2.1
  have both := (List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h)).mp leak
  have sameLength : (inputBytes (caller full s) s.mem 0).length = (inputBytes (caller full t) t.mem 0).length := by
    simp only [inputBytes, Spec.Rsa.bytesAt, List.length_map, List.length_range]
    change (arg s 1).toNat = (arg t 1).toNat
    rw [args.2 1 (by cases full <;> decide)]
  exact ⟨List.append_inj_left both sameLength, List.append_inj_right both sameLength⟩
end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # The complete key-validation operation leaks only the contract's declared public inputs -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum.X86 VG.Proof.Dsa.X86
open VG.Impl.Rsa.X86.KeyCheck
open VG.Impl.Rsa.X86.KeyCheckRt (code)

theorem operation_trace {full : Bool} {s t : State} (a : ABI full s) (b : ABI full t)
    (args : ∀ i < scratchArg full + 2, arg s i = arg t i) (sp : s.gpr .esp = t.gpr .esp)
    (modulus : inputBytes (caller full s) s.mem 0 = inputBytes (caller full t) t.mem 0)
    (exponent : inputBytes (caller full s) s.mem 1 = inputBytes (caller full t) t.mem 1)
    {tr ur : List Leak} {sf tf : State} (es : Exec isa (code full) s tr sf) (et : Exec isa (code full) t ur tf) : tr = ur := by
  have a1 := args 1 (by cases full <;> decide)
  have ac := args (scratchArg full) (by omega_using [])
  have al := args (scratchArg full + 1) (by omega_using [])
  cases es with
  | @seq _ _ _ u _ _ _ e1 er =>
    cases et with
    | @seq _ _ _ v _ _ _ f1 fr =>
      have eq1 := (entry_relCT full _ _ _ _ _ _
        ⟨sp, ac, (a.stackArgument (by omega_using [] : scratchArg full < scratchArg full + 2)).readSrc,
          (b.stackArgument (by omega_using [] : scratchArg full < scratchArg full + 2)).readSrc⟩ e1 f1).1
      obtain ⟨hs, _, ks, os⟩ := wp_result (installed_ok a) e1
      obtain ⟨ht, _, kt, ot⟩ := wp_result (installed_ok b) f1
      have hv : Inputs (caller full s) v := by
        have j := ht.argsEq args
        simpa only [caller, argumentPointer, ← a1, ← ac, ← al] using j
      have pair : Pair (caller full s) u v :=
        ⟨hs, hv, (ks.1 _ (by decide)).trans (sp.trans (kt.1 _ (by decide)).symm)⟩
      have same (i : Nat) (hi : 2 * i < scratchArg full)
          (initial : inputBytes (caller full s) s.mem i = inputBytes (caller full t) t.mem i) :
          inputBytes (caller full s) u.mem i = inputBytes (caller full s) v.mem i := by
        have ns := VG.Proof.Bignum.scratch_bytes os
          (by have := (a.inputLength hi).2; have := a.width.2.1; omega_using [])
          (a.inApart _ (a.inputMember hi))
        have nt := VG.Proof.Bignum.scratch_bytes ot
          (by have := (b.inputLength hi).2; have := b.width.2.1; omega_using [])
          (b.inApart _ (b.inputMember hi))
        change inputBytes (caller full s) u.mem i = inputBytes (caller full s) s.mem i at ns
        change inputBytes (caller full t) v.mem i = inputBytes (caller full t) t.mem i at nt
        have align : inputBytes (caller full s) v.mem i = inputBytes (caller full t) v.mem i := by
          simp only [inputBytes, caller, CallGeometry.buffer]
          rw [args (2 * i) (by omega_using [hi]), args (2 * i + 1) (by omega_using [hi])]
        exact ns.trans (initial.trans (align.trans nt).symm)
      have len : Lengths (caller full s) := a.lengths_ok
      cases er with
      | @seq _ _ _ x _ _ _ e2 e3 =>
        cases fr with
        | @seq _ _ _ y _ _ _ f2 f3 =>
          have espu : u.gpr .esp = s.gpr .esp := ks.1 _ (by decide)
          have span : argSpan full = 4 + 4 * (scratchArg full + 2) := by unfold argSpan; omega_using []
          have fit : (u.gpr .esp).toNat + argSpan (caller full s).full ≤ 2 ^ 32 := by
            rw [espu]; change _ + argSpan full ≤ _; have := a.stackBound; omega_using [span, this]
          have apart : ∀ r ∈ (caller full s).writes,
              Region.Disjoint ⟨(u.gpr .esp).setWidth 64, argSpan (caller full s).full⟩ r := by
            intro r hr
            simp only [CallGeometry.writes, List.mem_singleton] at hr
            subst r
            rw [espu]
            change Region.Disjoint ⟨_, argSpan full⟩ _
            rw [span]
            exact VG.X86.Taint.frame_disjoint (by have := a.stackBound; omega_using [this]) a.retApart a.argsApart
          have eq2 := (body_relCT (caller full s) len _ fit apart _ _ _ _ _ _
            ⟨⟨pair, rfl⟩, same 0 (by cases full <;> decide) modulus, same 1 (by cases full <;> decide) exponent⟩ e2 f2).1
          obtain ⟨hx, kx⟩ := wp_result (body_ok hs len (a.numberBounds u.mem) fit) e2
          obtain ⟨hy, ky⟩ := wp_result (body_ok hv len (a.numberBounds v.mem)
            (by rw [← ((ks.1 _ (by decide)).trans (sp.trans (kt.1 _ (by decide)).symm))]; exact fit)) f2
          have next := pair.after hx.1 hy.1 kx ky (by decide)
          have eq3 := (publicRestore_relCT _ _ _ _ _ _ next.workspace e3 f3).1
          rw [eq1, eq2, eq3]

theorem constantTime (full : Bool) : ConstantTime isa (contract full).pre
    (contract full).pub (code full) := by
  intro s t tr ur sf tf hs ht h es et
  have args := arguments_eq h
  have bytes := publicBytes_eq h
  exact operation_trace (abi_of hs) (abi_of ht) args.2 args.1 bytes.1 bytes.2 es et

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # Complete i686 certificates for RSA key validation -/

-- Formerly `VerifiedGarbage/Proof/Rsa/X86/KcReturn.lean`, which only this module imported.
section

/-! # Key validation preserves saved registers and the return address -/

section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Spill VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum hiding off Outside
open VG.Proof.Bignum.X86 VG.Impl.Bignum.X86
open VG.Impl.Rsa.X86.KeyCheck

theorem body_saved {g : CallGeometry} {s : State} {m m' : Mem} {regs : Reg → BitVec 32} {sp : BitVec 32}
    (h : Inputs g s)
    (f : VG.Proof.Mont.Outs g.base ((16, g.size - 16) :: rets g.base sp 0) m m')
    (far : VG.Proof.Rsa.X86.Keys.RetFar g.base sp g.size) (far' : VG.Proof.Rsa.X86.Keys.RetFar g.base (sp - 4) g.size)
    (saved : Saved m (off g.base) regs PublicFn.savedRegisters) :
    Saved m' (off g.base) regs PublicFn.savedRegisters := by
  have low : 16 ≤ g.size := by have := h.ws.hdr_le; unfold VG.Impl.Rsa.X86.Keys.hdr at this; omega
  intro p hp
  have bound : p.2 + 4 ≤ 16 := by
    simp only [PublicFn.savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  refine Eq.trans (Mem.readW_congr fun i hi => ?_) (saved p hp)
  have hi4 : i < 4 := by omega
  apply f
  rw [VG.Proof.Mont.ofs_off g.base (by omega)]
  intro r hr
  simp only [rets, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
  have := far.1
  have := far'.1
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem operation_ok {full : Bool} {s : State} (a : ABI full s) :
    WP isa (VG.Impl.Rsa.X86.KeyCheckRt.code full) s fun t =>
      t.gpr .eax = BitVec.ofNat 32 (validity full (arg s 1).toNat (numbers (caller full s) s.mem)).toNat ∧
      abiPreserved s t := by
  refine WP.of_fp (show noFp (VG.Impl.Rsa.X86.KeyCheckRt.code full) = true by family_decide (cases full) => lit_decide) ?_
  have low : 16 ≤ (caller full s).size := by have := a.used; omega
  have high : (caller full s).size ≤ 2 ^ 64 := by have := a.scratchBound; omega
  unfold VG.Impl.Rsa.X86.KeyCheckRt.code
  refine WP.seq (WP.mono (installed_ok a) fun u ⟨inputs, saved, ku, ou⟩ => ?_)
  have espU : u.gpr .esp = s.gpr .esp := ku.1 _ (by decide)
  have span : argSpan full = 4 + 4 * (scratchArg full + 2) := by unfold argSpan; omega_using []
  have fitU : (u.gpr .esp).toNat + argSpan (caller full s).full ≤ 2 ^ 32 := by
    rw [espU]; change _ + argSpan full ≤ _; have := a.stackBound; omega_using [span, this]
  refine WP.seq (WP.mono (body_ok inputs a.lengths_ok (a.numberBounds u.mem) fitU)
    fun v ⟨⟨iv, value, frame⟩, kv⟩ => ?_)
  have espV : v.gpr .esp = s.gpr .esp := (kv.1 _ (by decide)).trans espU
  have far : VG.Proof.Rsa.X86.Keys.RetFar (caller full s).base (v.gpr .esp) (caller full s).size := by
    rw [espV, ← espU]; exact VG.Proof.Rsa.X86.KeyRt.Scr.retFar inputs.ws.workspace
  have far' : VG.Proof.Rsa.X86.Keys.RetFar (caller full s).base (v.gpr .esp - 4) (caller full s).size := by
    rw [espV, ← espU]; exact Scr.ret_far4 inputs.ws.workspace
  have saveV := body_saved inputs frame far far' saved
  have sp4 : 4 ≤ (s.gpr .esp).toNat := by
    have := (VG.Proof.Rsa.X86.KeyRt.Scr.room4 inputs.ws.workspace).1; rw [espU] at this; exact this
  have ret : v.mem.readW ((s.gpr .esp).setWidth 64) 32 = s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
    refine Mem.readW_congr fun i hi => ?_
    have hi4 : i < 4 := by omega
    have outW : ¬ (⟨(caller full s).base, (caller full s).size⟩ : Region).Contains
        ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) 1 :=
      fun c => a.retApart _ (by simp only [Region.Contains] at c ⊢; bv_omega) c
    have o1 : (caller full s).size ≤ VG.Proof.Mont.ofs (caller full s).base ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) := by
      simp only [Region.Contains] at outW; unfold VG.Proof.Mont.ofs; omega
    rw [frame _ ?_, ou _ (.inr (by omega))]
    intro r hr
    simp only [rets, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    have f2 := far.2
    have f2' := far'.2
    rw [espV] at f2 f2'
    simp only [VG.Proof.Mont.ofs] at f2 f2'
    rcases hr with rfl | rfl | rfl
    · dsimp only; omega
    · rw [espV]
      simp only [VG.Proof.Mont.ofs]
      bv_omega
    · rw [espV]
      simp only [VG.Proof.Mont.ofs]
      bv_omega
  refine WP.mono (entryRestore_ok iv.ws.workspace low saveV) fun t restored hbp => ?_
  refine ⟨?_, publicRestored_abi restored ((kv.1 _ (by decide)).trans (ku.1 _ (by decide))) hbp ret⟩
  rw [numbers_entry a ou] at value
  rw [restored.other .eax (by decide)]
  exact value
end VG.Proof.Rsa.X86.KeyCheck
end

end

-- Formerly `VerifiedGarbage/Proof/Rsa/X86/KcCorrect.lean`, which only this module imported.
section

/-! # Both i686 key-check operations satisfy their existing shared contracts -/

section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.Proof.Dsa.X86

private theorem bool_result (b : Bool) : BitVec.ofNat 32 b.toNat = (if b then 1 else 0) := by
  cases b <;> rfl

theorem correct (full : Bool) (s : State) (h : (contract full).pre s) :
    ∃ trace t, Exec isa (VG.Impl.Rsa.X86.KeyCheckRt.code full) s trace t ∧ abiPreserved s t ∧
      (contract full).post s t := by
  have a := abi_of h
  obtain ⟨trace, t, run, value, preserved⟩ := operation_ok a
  refine ⟨trace, t, run, preserved, ?_⟩
  cases full
  · change (Proof.Rsa.checkCrtKeyContract abi 24).post s t
    sig_post [Proof.Rsa.checkCrtKeyContract, Proof.Rsa.checkCrtKeySig, abi, argSlots, argVal, argBytes]
    rw [BitVec.setWidth_append_eq_right]
    simp only [validity, numbers, caller, inputBytes, CallGeometry.buffer, Bool.false_eq_true, ite_false] at value
    have dp : (arg s 9).toNat = (arg s 5).toNat := a.dpLen
    have dq : (arg s 11).toNat = (arg s 7).toNat := a.dqLen
    have qi : (arg s 13).toNat = (arg s 5).toNat := a.qiLen
    simp only [Nat.reduceAdd, Nat.reduceMul] at value
    rw [dp, dq, qi] at value
    unfold Spec.Rsa.checkCrtKey
    rw [value]
    rw [VG.Proof.Bignum.bytesAt_length]
    exact bool_result _
  · change (Spec.Rsa.checkKeyContract abi 24).post s t
    sig_post [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argSlots, argVal, argBytes]
    rw [BitVec.setWidth_append_eq_right]
    simp only [validity, numbers, caller, inputBytes, CallGeometry.buffer, ite_true] at value
    have dp : (arg s 11).toNat = (arg s 7).toNat := a.dpLen
    have dq : (arg s 13).toNat = (arg s 9).toNat := a.dqLen
    have qi : (arg s 15).toNat = (arg s 7).toNat := a.qiLen
    simp only [Nat.reduceAdd, Nat.reduceMul] at value
    rw [dp, dq, qi] at value
    unfold Spec.Rsa.checkKey
    rw [value]
    rw [VG.Proof.Bignum.bytesAt_length]
    exact bool_result _
end VG.Proof.Rsa.X86.KeyCheck
end

end

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86
open VG.Impl.Rsa.X86.KeyCheck
open VG.Impl.Rsa.X86.KeyCheckRt (code)

def crtState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 16
    else if a = 0x20008 then 64
    else if a = 0x2000d then 32
    else if a = 0x20010 then 3
    else if a = 0x20015 then 48
    else if a = 0x20018 then 32
    else if a = 0x2001d then 64
    else if a = 0x20020 then 32
    else if a = 0x20025 then 80
    else if a = 0x20028 then 32
    else if a = 0x2002d then 96
    else if a = 0x20030 then 32
    else if a = 0x20035 then 112
    else if a = 0x20038 then 32
    else if a = 0x2003e then 1
    else if a = 0x20040 then 32
    else if a = 0x20041 then 4 else 0
  rd := [⟨4096, 64⟩, ⟨8192, 3⟩, ⟨12288, 32⟩, ⟨16384, 32⟩, ⟨20480, 32⟩, ⟨24576, 32⟩, ⟨28672, 32⟩]
  wr := [⟨0x10000, 8448⟩, ⟨0x20004, 64⟩]

theorem crt_satisfiable : ∃ s, (Proof.Rsa.checkCrtKeyContract abi 24).pre s := by
  have a0 : arg crtState 0 = 4096 := by decide
  have a1 : arg crtState 1 = 64 := by decide
  have a2 : arg crtState 2 = 8192 := by decide
  have a3 : arg crtState 3 = 3 := by decide
  have a4 : arg crtState 4 = 12288 := by decide
  have a5 : arg crtState 5 = 32 := by decide
  have a6 : arg crtState 6 = 16384 := by decide
  have a7 : arg crtState 7 = 32 := by decide
  have a8 : arg crtState 8 = 20480 := by decide
  have a9 : arg crtState 9 = 32 := by decide
  have a10 : arg crtState 10 = 24576 := by decide
  have a11 : arg crtState 11 = 32 := by decide
  have a12 : arg crtState 12 = 28672 := by decide
  have a13 : arg crtState 13 = 32 := by decide
  have a14 : arg crtState 14 = 65536 := by decide
  have a15 : arg crtState 15 = 1056 := by decide
  have e : argAddr crtState 0 = 0x20004 := by decide
  have esp : crtState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Proof.Rsa.checkCrtKeyContract, Proof.Rsa.checkCrtKeySig, abi, argSlots, argVal, argBytes, stackBelow]
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, e, esp, crtState, Spec.Rsa.lenValid, Spec.Rsa.scratchWords] using crtState

def keyState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 16
    else if a = 0x20008 then 64
    else if a = 0x2000d then 32
    else if a = 0x20010 then 3
    else if a = 0x20015 then 48
    else if a = 0x20018 then 64
    else if a = 0x2001d then 64
    else if a = 0x20020 then 32
    else if a = 0x20025 then 80
    else if a = 0x20028 then 32
    else if a = 0x2002d then 96
    else if a = 0x20030 then 32
    else if a = 0x20035 then 112
    else if a = 0x20038 then 32
    else if a = 0x2003d then 128
    else if a = 0x20040 then 32
    else if a = 0x20046 then 1
    else if a = 0x20048 then 32
    else if a = 0x20049 then 4 else 0
  rd := [⟨4096, 64⟩, ⟨8192, 3⟩, ⟨12288, 64⟩, ⟨16384, 32⟩, ⟨20480, 32⟩, ⟨24576, 32⟩, ⟨28672, 32⟩, ⟨32768, 32⟩]
  wr := [⟨0x10000, 8448⟩, ⟨0x20004, 72⟩]

theorem key_satisfiable : ∃ s, (Spec.Rsa.checkKeyContract abi 24).pre s := by
  have a0 : arg keyState 0 = 4096 := by decide
  have a1 : arg keyState 1 = 64 := by decide
  have a2 : arg keyState 2 = 8192 := by decide
  have a3 : arg keyState 3 = 3 := by decide
  have a4 : arg keyState 4 = 12288 := by decide
  have a5 : arg keyState 5 = 64 := by decide
  have a6 : arg keyState 6 = 16384 := by decide
  have a7 : arg keyState 7 = 32 := by decide
  have a8 : arg keyState 8 = 20480 := by decide
  have a9 : arg keyState 9 = 32 := by decide
  have a10 : arg keyState 10 = 24576 := by decide
  have a11 : arg keyState 11 = 32 := by decide
  have a12 : arg keyState 12 = 28672 := by decide
  have a13 : arg keyState 13 = 32 := by decide
  have a14 : arg keyState 14 = 32768 := by decide
  have a15 : arg keyState 15 = 32 := by decide
  have a16 : arg keyState 16 = 65536 := by decide
  have a17 : arg keyState 17 = 1056 := by decide
  have e : argAddr keyState 0 = 0x20004 := by decide
  have esp : keyState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argSlots, argVal, argBytes, stackBelow]
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, e, esp, keyState, Spec.Rsa.lenValid, Spec.Rsa.scratchWords] using keyState

theorem satisfiable (full : Bool) : ∃ s, (contract full).pre s := by
  cases full
  · exact crt_satisfiable
  · exact key_satisfiable

theorem verified (full : Bool) : Verified target (code full) (contract full) :=
  ⟨correct full, constantTime full, satisfiable full⟩

end VG.Proof.Rsa.X86.KeyCheck

end

/-! # Closed arithmetic proofs supplied at RSA registration -/

@[expose] public section
namespace VG.Proof.Rsa.X86
instance batchLaw : BatchLaw where
  gcd_ok := GcdBatchRt.body_ok
  inv_ok := InvBatchRt.F.body_ok
end VG.Proof.Rsa.X86

end

/-! # The fused GCD's convergence on i686 (`GcdDone`)

After any `steps ≥ 80 (n + 1) + 1` divsteps the run from `(1, p, oddInput p x)` has `g = 0` and
`|f| = gcd(p, x)` (`done_words`), so after `3 (n + 1)` batches of thirty. A separate module, imported by the
registration alone, so that the bound's algebra stays out of the proofs that use it.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.Recover.G

open VG.Proof.Rsa.Divstep (oddInput)
open VG.Proof.Rsa.X86.InvBatchRt.F (rs)

/-- The run has converged after any `steps ≥ 80 (n + 1) + 1` divsteps, for `p, x < 2^(32 n)`. -/
theorem oddInput_done_ge {m x n steps : Nat} (hm : m % 2 = 1)
    (hmR : m < 2 ^ (32 * n)) (hxR : x < 2 ^ (32 * n)) (hs : 80 * (n + 1) + 1 ≤ steps) :
    (Divstep.divsteps steps (1, m, oddInput m x)).2.2 = 0 ∧
      (Divstep.divsteps steps (1, m, oddInput m x)).2.1.natAbs = Nat.gcd m x := by
  have grow : 2 * 2 ^ (32 * n) ≤ 2 ^ (32 * (n + 1)) := by
    rw [show 32 * (n + 1) = 32 * n + 32 by omega_using [], pow_add]; omega_using []
  have h := VG.Proof.Rsa.Divstep.done_words (w := n + 1) (steps := steps) (by omega_using [])
    (by exact_mod_cast hm) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Or.inr (by exact_mod_cast VG.Proof.Rsa.Divstep.oddInput_odd (x := x) hm))
    (by exact_mod_cast (hmR.le.trans (by omega_using [grow] : 2 ^ (32 * n) ≤ 2 ^ (32 * (n + 1)))))
    (by exact_mod_cast ((VG.Proof.Rsa.Divstep.oddInput_lt hmR hxR).le.trans grow)) hs
  rw [Int.gcd_natCast_natCast, VG.Proof.Rsa.Divstep.oddInput_gcd] at h
  exact h

/-- After `j ≥ 3 (n + 1)` batches, `g = 0` and `|f| = gcd(p, x)`. -/
theorem rs_done' {p iv x n j : Nat} (odd : p % 2 = 1) (pc : p < 2 ^ (32 * n)) (xc : x < 2 ^ (32 * n))
    (hj : 3 * (n + 1) ≤ j) : (rs p iv x j).g = 0 ∧ (rs p iv x j).f.natAbs = Nat.gcd p x := by
  have oddI : (p : Int) % 2 = 1 := by exact_mod_cast odd
  have e := (Divstep.W32.invRun_dfg (N := 30) (m := (iv : Int)) (x := (oddInput p x : Int)) oddI j).1
  have d := oddInput_done_ge (steps := 30 * j) odd pc xc (by omega_using [hj])
  rw [← e] at d
  exact d

instance gcdDone : GcdDone := ⟨fun odd pc xc hj => rs_done' odd pc xc hj⟩

end VG.Proof.Rsa.X86.Recover.G

end

/-!
# RSA's key functions on x86 (32-bit), without secret residue

Each is emitted with its cleanup (`Impl.Rsa.X86.Fn`), and returns without
secret residue (`…_scrubbed`): `vg_rsa_recover_primes_det` and
`vg_rsa_check_key`, which call nothing and have no frame, followed by the
tail that clears the registers (`X86.Scrub.verifiedScrubbed`);
`vg_rsa_crt_values`, `vg_rsa_public_precompute` and
`vg_rsa_private_precompute` also by the zeroing of the stack their contracts
reserve (`X86.Scrub.verifiedScrubbedAll`). Their
postconditions read the memory on return only within their outputs
(`X86.Scrub.PostOut`): the words at `pre`, or the octets at `dp`, `dq` and
`qinv` (`bytesAt_of`, `wordsAt_of`). `vg_rsa_private_precompute` calls the
code of `vg_rsa_public_precompute` as the internal
`vg_rsa_public_precompute_core`, which is not scrubbed.

The lemmas they are built from are RSA's other functions' on x86 too
(`Proof/Rsa/X86/ScrubOut.lean`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.Scrub

open VG.X86 VG.X86.Scrub

/-! ## Postconditions -/

theorem publicPrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.publicPrecomputeContract abi stack) (Spec.Rsa.publicPrecomputeSig.retBits 32) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.publicPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have := toNat_sw_le abi ScrubAbi.plain preLen
      rw [wordsAt_of hb.1 (by omega_using [this])]
      exact h

theorem privatePrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.privatePrecomputeContract abi stack) (Spec.Rsa.privatePrecomputeSig.retBits 32) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have := toNat_sw_le abi ScrubAbi.plain preLen
      have e := wordsAt_of (n := (preLen.setWidth abi.ptrBits).toNat) hb.1 (by omega_using [this])
      revert h
      split
      · exact fun h => ⟨h.1, e.trans h.2⟩
      · exact fun h => ⟨h.1, e.trans h.2⟩

theorem crtValuesOut (stack : Nat) :
    PostOut (Spec.Rsa.crtValuesContract abi stack) (Spec.Rsa.crtValuesSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 16) ?_
      intro dp dpLen dq dqLen qinv qinvLen _ _ _ pLen _ qLen _ _ _ _ hp hb h
      simp only [Spec.Rsa.crtValuesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
      have ep := bytesAt_of hb.1 (hdp ▸ toNat_sw_le abi ScrubAbi.plain dpLen)
      have eq := bytesAt_of hb.2.1 (hdq ▸ toNat_sw_le abi ScrubAbi.plain dqLen)
      have ei := bytesAt_of hb.2.2.1 (hqi ▸ toNat_sw_le abi ScrubAbi.plain qinvLen)
      revert h
      generalize Option.map _ _ = v
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq, ei] <;> exact id

theorem recoverPrimesDetOut (stack : Nat) :
    PostOut (Spec.Rsa.recoverPrimesDetContract abi stack) (Spec.Rsa.recoverPrimesDetSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 12) ?_
      intro p pLen q qLen _ nLen _ _ _ _ _ _ hp hb h
      simp only [Spec.Rsa.recoverPrimesDetSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, hpn, hqn, -⟩ := hp
      have ep := bytesAt_of hb.1 (hpn ▸ toNat_sw_le abi ScrubAbi.plain pLen)
      have eq := bytesAt_of hb.2.1 (hqn ▸ toNat_sw_le abi ScrubAbi.plain qLen)
      revert h
      generalize Option.map _ _ = v
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq] <;> exact id

/-! ## The functions, with their cleanup -/

/-- `vg_rsa_recover_primes_det`, with its cleanup, returns without secret residue. -/
theorem recoverPrimesDet_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.recoverPrimesDet (Spec.Rsa.recoverPrimesDetContract abi (96 + 64)) 32 :=
  framedWipedOf (Proof.Rsa.recoverPrimesDet_local _) (by x86_frame_sat [0, 64, 0, 64, 0, 64, 0, 1, 0, 1, 0, 1056] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩) <|
    verifiedScrubbedAll (api := Spec.Rsa.recoverPrimesDetApi) {
      code := Impl.Rsa.X86.RecoverDetRt.code
      verified := Proof.Rsa.X86.Recover.verifiedD
      spSafe := Proof.Rsa.X86.RtShape.recoverDet_spSafe }
      (recoverPrimesDetOut _)

/-- `vg_rsa_check_key`'s postcondition reads only its result. -/
theorem checkKeyOut (stack : Nat) :
    PostOut (Spec.Rsa.checkKeyContract abi stack) (Spec.Rsa.checkKeySig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply] at h ⊢
      exact h

/-- `vg_rsa_check_key`, with its cleanup, returns without secret residue. -/
theorem checkKey_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.checkKey (Spec.Rsa.checkKeyContract abi (24 + 80)) 32 :=
  framedWipedOf (Proof.Rsa.checkKey_local _) (by x86_frame_sat [0, 64, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1056] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Rsa.checkKeyApi) {
      code := Impl.Rsa.X86.KeyCheckRt.code true
      verified := Proof.Rsa.X86.KeyCheck.verified true
      spSafe := Proof.Rsa.X86.RtShape.check_spSafe true }
      (checkKeyOut 24)

/-- `vg_rsa_crt_values`, with its cleanup, returns without secret residue. -/
theorem crtValues_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.crtValues (Spec.Rsa.crtValuesContract abi (52 + 80)) 32 :=
  framedWipedOf (Proof.Rsa.crtValues_local _) (by x86_frame_sat [0, 1, 0, 1, 0, 1, 0, 64, 0, 1, 0, 1, 0, 1, 0, 1056] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩) <|
    verifiedScrubbedAll (api := Spec.Rsa.crtValuesApi)
      { code := Impl.Rsa.X86.CrtValuesRt.code
        verified := Proof.Rsa.X86.CrtValues.verified
        spSafe := Proof.Rsa.X86.RtShape.crtValues_spSafe }
      (crtValuesOut _)

/-- `vg_rsa_public_precompute`, with its cleanup, returns without secret residue. -/
theorem publicPrecompute_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.publicPrecompute (Spec.Rsa.publicPrecomputeContract abi (96 + 32)) 32 :=
  framedWipedOf (Proof.Rsa.publicPrecompute_local _) (by x86_frame_sat [0, 16, 0, 64, 0, 112] using
      ⟨⟨by decide, by decide⟩, by decide, by decide⟩) <|
    verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
      { code := Impl.Bignum.X86.PrecomputeFn.code
        verified := Proof.Bignum.X86.precompute_verified }
      (publicPrecomputeOut _)

/-- `vg_rsa_private_precompute`, with its cleanup, returns without secret residue. -/
theorem privatePrecompute_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeContract abi (Proof.Bignum.X86.PrivPre.stackBytes + 48)) 32 :=
  framedWipedOf (Proof.Rsa.privatePrecompute_local _) (by x86_frame_sat [0, 20, 0, 64, 0, 1, 0, 1, 0, 1056] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Rsa.privatePrecomputeApi)
      { code := Proof.Bignum.X86.PrivPre.ppCode
        verified := Proof.Bignum.X86.PrivPre.pp_verified
        spSafe := Proof.Bignum.X86.PrivPre.pp_spSafe }
      (privatePrecomputeOut _)

end VG.Proof.Rsa.X86.Scrub
