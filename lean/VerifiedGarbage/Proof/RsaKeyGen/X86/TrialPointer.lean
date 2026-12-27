module

import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
public import VerifiedGarbage.Proof.Bignum.X86.ReverseBytes
public import VerifiedGarbage.Proof.Framework.X86.Exec
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Impl.RsaKeyGen.X86.Trial
public import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.RsaKeyGen.Trial32
public import VerifiedGarbage.Proof.RsaKeyGen.X86.TrialWord
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.X86.Isa

/-! ### `RsaKeyGen.X86.TrialLoad`, which this module and modules that import it used -/

section

/-! ### `RsaKeyGen.X86.TrialStep`, which this module and modules that import it used -/

section

/-! # Execute the carried 32-bit trial-division reduction -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Trial
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86
open VG.Impl.RsaKeyGen.X86.Trial

theorem redc32_code (s : State) :
    WP isa (.block redc32) s fun t => t.mem = s.mem ∧ Keeps [.eax, .edx, .ecx] s t ∧
      t.gpr .ecx = quotientZ (s.gpr .eax) (s.gpr .ecx) (s.gpr .ebx) (s.gpr .esi) := by
  unfold redc32
  refine wp_addS rfl fun a A cfA => ?_
  refine wp_movS rfl fun b B cfB => ?_
  refine wp_adcS rfl (cfB.trans cfA) fun c C _ => ?_
  refine wp_cmpi fun d D cfD _ => ?_
  refine wp_sbbS rfl cfD fun e E _ => ?_
  refine wp_mul fun f F => ?_
  refine wp_mul fun g G => ?_
  refine wp_addS rfl fun u U _ => ?_
  refine wp_movS rfl fun t T _ => WP.block_nil ?_
  have loE : e.gpr .eax = s.gpr .eax + s.gpr .ecx := by
    rw [E.other .eax (by decide), D.gpr, C.other .eax (by decide), B.other .eax (by decide), A.gpr]
  have esiE : e.gpr .esi = s.gpr .esi := by
    rw [E.other .esi (by decide), D.gpr, C.other .esi (by decide), B.other .esi (by decide),
      A.other .esi (by decide)]
  have primeF : f.gpr .ebx = s.gpr .ebx := by
    rw [F.other .ebx (by decide) (by decide), E.other .ebx (by decide), D.gpr, C.other .ebx (by decide),
      B.other .ebx (by decide), A.other .ebx (by decide)]
  have lowC : c.gpr .eax = s.gpr .eax + s.gpr .ecx := by
    rw [C.other .eax (by decide), B.other .eax (by decide), A.gpr]
  have countE : e.gpr .ecx = 0 + 1 + carryWord (carry (s.gpr .eax) (s.gpr .ecx)) - 0 -
      carryWord (decide ((s.gpr .eax + s.gpr .ecx).toNat < (1 : BitVec 32).toNat)) := by
    rw [E.gpr, D.gpr, C.gpr, B.gpr, lowC]
    rfl
  have K : Keeps [.eax, .edx, .ecx] s t := (A.keeps.mono (by decide)).trans
    ((B.keeps.mono (by decide)).trans ((C.keeps.mono (by decide)).trans
      ((D.keeps _).trans ((E.keeps.mono (by decide)).trans
        ((F.keeps.mono (by decide)).trans ((G.keeps.mono (by decide)).trans
          ((U.keeps.mono (by decide)).trans (T.keeps.mono (by decide)))))))))
  have M : t.mem = s.mem := T.mem.trans (U.mem.trans (G.mem.trans (F.mem.trans (E.mem.trans (D.mem.trans (C.mem.trans (B.mem.trans (A.mem))))))))
  refine ⟨M, K, ?_⟩
  rw [T.gpr, U.gpr, G.edx, F.eax, loE, esiE, primeF, U.other .ecx (by decide) |>.symm.trans (U.other .ecx (by decide)),
    G.other .ecx (by decide) (by decide), F.other .ecx (by decide) (by decide), countE]
  rfl

/-- The machine remainder stays below twice the trial prime and carries the
same modular invariant as the x86-64 sieve. -/
theorem redc32_ok (s : State)
    (primeLow : 3 ≤ (s.gpr .ebx).toNat) (primeHigh : (s.gpr .ebx).toNat ≤ 65537)
    (accBound : (s.gpr .ecx).toNat < 2 * (s.gpr .ebx).toNat)
    (inverse : ((s.gpr .ebx).toNat * (s.gpr .esi).toNat + 1) % 2 ^ 32 = 0) :
    WP isa (.block redc32) s fun t => t.mem = s.mem ∧ Keeps [.eax, .edx, .ecx] s t ∧
      (t.gpr .ecx).toNat < 2 * (s.gpr .ebx).toNat ∧
      (t.gpr .ecx).toNat * 2 ^ 32 % (s.gpr .ebx).toNat =
        ((s.gpr .eax).toNat + (s.gpr .ecx).toNat) % (s.gpr .ebx).toNat := by
  refine WP.mono (redc32_code s) ?_
  rintro t ⟨M, K, value⟩
  have result := quotient_correct (s.gpr .eax) (s.gpr .ecx) (s.gpr .ebx) (s.gpr .esi)
    primeLow primeHigh accBound inverse
  have bound : (s.gpr .eax).toNat + (s.gpr .ecx).toNat < (s.gpr .ebx).toNat * 2 ^ 32 := by
    have := (s.gpr .eax).isLt
    omega_using [primeLow]
  have math := VG.Proof.RsaKeyGen.redc32_math inverse bound
  rw [value, quotientZ_eq _ _ _ _ (by omega_using [primeLow]) inverse, result]
  exact ⟨M, K, math.2⟩

end VG.Proof.RsaKeyGen.X86.Trial

end

end

/-! # A whole-word sieve step preserves the candidate and its public bounds -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Trial
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86
open VG.Impl.RsaKeyGen.X86.Trial

theorem wordStep_ok (s : State) (endOffset : Nat) (endPtr : BitVec 32)
    (candidateRead : InRegions (s.rd ++ s.wr) (addr (s.gpr .edi) 0) 4)
    (endRead : InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) endOffset) 4)
    (endValue : s.mem.readW (addr (s.gpr .esp) endOffset) 32 = endPtr)
    (primeLow : 3 ≤ (s.gpr .ebx).toNat) (primeHigh : (s.gpr .ebx).toNat ≤ 65537)
    (accBound : (s.gpr .ecx).toNat < 2 * (s.gpr .ebx).toNat)
    (inverse : ((s.gpr .ebx).toNat * (s.gpr .esi).toNat + 1) % 2 ^ 32 = 0) :
    WP isa (.block (wordStep endOffset)) s fun t => t.mem = s.mem ∧
      Keeps [.eax, .edx, .ecx, .edi] s t ∧ t.gpr .edi = s.gpr .edi + 4 ∧
      (t.gpr .ecx).toNat < 2 * (s.gpr .ebx).toNat ∧
      (t.gpr .ecx).toNat * 2 ^ 32 % (s.gpr .ebx).toNat =
        ((s.mem.readW (addr (s.gpr .edi) 0) 32).toNat + (s.gpr .ecx).toNat) % (s.gpr .ebx).toNat ∧
      t.zf = some (s.gpr .edi + 4 - endPtr == 0) := by
  unfold wordStep
  rw [WP.block_append_iff, WP.block_append_iff]
  refine wp_movS (readSrc_mem rfl candidateRead) fun a A _ => WP.block_nil ?_
  refine WP.mono (redc32_ok a
    (by rw [A.other .ebx (by decide)]; exact primeLow)
    (by rw [A.other .ebx (by decide)]; exact primeHigh)
    (by rw [A.other .ecx (by decide), A.other .ebx (by decide)]; exact accBound)
    (by rw [A.other .ebx (by decide), A.other .esi (by decide)]; exact inverse)) ?_
  rintro b ⟨M, K, bound, remainder⟩
  have Kb : Keeps [.eax, .edx, .ecx] s b := (A.keeps.mono (by decide)).trans K
  have Mb : b.mem = s.mem := M.trans A.mem
  refine wp_addS rfl fun c C _ => ?_
  have Kc : Keeps [.eax, .edx, .ecx, .edi] s c := (Kb.mono (by decide)).trans (C.keeps.mono (by decide))
  have Mc : c.mem = s.mem := C.mem.trans Mb
  have read : readSrc c (.mem ⟨.esp, endOffset⟩) = some endPtr := by
    have ptr := Kc.1 .esp (by decide)
    have readable : InRegions (c.rd ++ c.wr) (addr (c.gpr .esp) endOffset) 4 := by
      rw [Kc.2.1, Kc.2.2, ptr]
      exact endRead
    have raw := readSrc_mem rfl readable
    rw [Mc, ptr, endValue] at raw
    exact raw
  refine wp_cmpS read fun t T Z => WP.block_nil ?_
  have Kt : Keeps [.eax, .edx, .ecx, .edi] s t := Kc.trans (T.keeps _)
  have ptr : c.gpr .edi = s.gpr .edi + 4 := by rw [C.gpr, Kb.1 .edi (by decide)]
  refine ⟨T.mem.trans Mc, Kt, (congrFun T.gpr .edi).trans ptr, ?_, ?_, ?_⟩
  · rw [congrFun T.gpr .ecx, C.other .ecx (by decide)]
    rw [A.other .ebx (by decide)] at bound
    exact bound
  · rw [congrFun T.gpr .ecx, C.other .ecx (by decide)]
    rw [A.other .ebx (by decide), A.other .ecx (by decide), A.gpr] at remainder
    exact remainder
  · rw [ptr] at Z
    exact Z

end VG.Proof.RsaKeyGen.X86.Trial

end

end

/-! # The sieve's word loop branches only at the public end pointer -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Trial
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Bignum.X86

theorem word_address (p : BitVec 32) {n i : Nat} (fit : p.toNat + 4 * n ≤ 2 ^ 32) (index : i < n) :
    addr (p + BitVec.ofNat 32 (4 * i)) 0 = off (byteAddr p) (4 * i) := by
  change byteAddr (p + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 0) = _
  rw [BitVec.add_zero, byteAddr_add (by omega_using [fit, index])]

theorem pointer_zf (p : BitVec 32) {n i : Nat} (lengthBound : 4 * n < 2 ^ 32) (index : i < n) :
    (p + BitVec.ofNat 32 (4 * (i + 1)) - (p + BitVec.ofNat 32 (4 * n)) == 0) = decide (i + 1 = n) := by
  by_cases done : i + 1 = n
  · rw [done, BitVec.sub_self, decide_eq_true rfl]
    rfl
  · have different : p + BitVec.ofNat 32 (4 * (i + 1)) ≠ p + BitVec.ofNat 32 (4 * n) := by
      intro equal
      have small := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp equal)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [lengthBound, index] : 4 * (i + 1) < 2 ^ 32),
        Nat.mod_eq_of_lt lengthBound] at small
      omega_using [done, small]
    have nonzero : p + BitVec.ofNat 32 (4 * (i + 1)) - (p + BitVec.ofNat 32 (4 * n)) ≠ 0 := by
      intro zero
      apply different
      calc p + BitVec.ofNat 32 (4 * (i + 1)) =
          (p + BitVec.ofNat 32 (4 * (i + 1)) - (p + BitVec.ofNat 32 (4 * n))) +
            (p + BitVec.ofNat 32 (4 * n)) := (BitVec.sub_add_cancel _ _).symm
        _ = p + BitVec.ofNat 32 (4 * n) := by rw [zero]; exact BitVec.zero_add _
    rw [beq_eq_false_iff_ne.mpr nonzero, decide_eq_false done]

end VG.Proof.RsaKeyGen.X86.Trial
