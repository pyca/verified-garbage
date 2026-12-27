module

public import VerifiedGarbage.Proof.Weierstrass.X86.LadderPCall
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Weierstrass.X86.Ladder
import VerifiedGarbage.Proof.X25519.X86.Column
public import VerifiedGarbage.Proof.Rc2.PairMem
public import VerifiedGarbage.Proof.Rc2.Select
public import VerifiedGarbage.Proof.Rc2.Word
public import VerifiedGarbage.Proof.Weierstrass.Pow
public import VerifiedGarbage.Proof.Weierstrass.Words
public import VerifiedGarbage.Proof.Weierstrass.X86.MontBody
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Weierstrass.X86.Bits
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Spec.X25519
import VerifiedGarbage.Proof.Framework.Contract

/-!
# The ladder by calls of the point functions, on x86 (32-bit)

`ladderP L S ao` (`Impl/Weierstrass/X86/LadderP.lean`) meets what
`ladder_ok` states of `ladder L S` (`ladderP_ok`), but that it also writes
the point functions' slots and own working space (`ptW`, empty for P-521,
whose ladder is `ladder`), as on 32-bit ARM
(`Proof/Weierstrass/Arm/LadderP.lean`). Its calls use 28 bytes of stack
below `esp`, apart from the working space, and load `edi` again from the
caller's argument at `[esp + ao]`, which they leave alone (`LadArg`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Point

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass.X86.Point
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86
  VG.Proof.Weierstrass.X86.Mont

/-- The point functions' slots and own working space, which the ladder
writes if it calls them. -/
def ptW (n : Nat) : List (Nat × Nat) :=
  if 3 ≤ n ∧ n ≤ 6 then [(Impl.Weierstrass.Point.oAt n, 4096 - Impl.Weierstrass.Point.oAt n)] else []

/-- The ladder's slots and modulus lie below the point functions' slots. -/
structure LadPt (L : LadderCfg) : Prop where
  k3 : 3 ≤ L.M.n
  sl : ∀ x ∈ ladSlots L, x + 8 * L.M.n ≤ Impl.Weierstrass.Point.oAt L.M.n
  mo : L.M.mo + 8 * L.M.n ≤ Impl.Weierstrass.Point.oAt L.M.n

theorem MulOk.odd {n m : Nat} (h : MulOk n m) : m % 2 = 1 := by
  obtain h2 : (m * minv m + 1) % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 2 ∣ 2 ^ 64 by decide), h.inv]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [Nat.add_mod, Nat.mul_mod, h0] at h2
  · exact h1

/-- The point functions' `Q`, `a` and `3b` in `m` hold `G`, `a` and `3b` of
`m₀`. -/
def CpOk (L : LadderCfg) (base : Addr) (m m₀ : Mem) : Prop :=
  wordsVal m base (Impl.Weierstrass.Point.qAt L.M.n) L.M.n = wordsVal m₀ base L.G.x L.M.n ∧
  wordsVal m base (Impl.Weierstrass.Point.qAt L.M.n + Impl.Weierstrass.Point.elemBytes L.M.n) L.M.n =
    wordsVal m₀ base L.G.y L.M.n ∧
  wordsVal m base (Impl.Weierstrass.Point.qAt L.M.n + 2 * Impl.Weierstrass.Point.elemBytes L.M.n) L.M.n =
    wordsVal m₀ base L.G.z L.M.n ∧
  wordsVal m base (Impl.Weierstrass.Point.aAt L.M.n) L.M.n = wordsVal m₀ base L.S.a L.M.n ∧
  wordsVal m base (Impl.Weierstrass.Point.b3At L.M.n) L.M.n = wordsVal m₀ base L.S.b3 L.M.n

/-- The copies survive changes apart from them. -/
theorem CpOk.keep {L : LadderCfg} {base : Addr} {m m' m₀ : Mem} (h : CpOk L base m m₀)
    (hk3 : 3 ≤ L.M.n) (hk6 : L.M.n ≤ 6) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ Impl.Weierstrass.Point.qAt L.M.n ∨ Impl.Weierstrass.Point.ownAt L.M.n ≤ w.1) :
    CpOk L base m' m₀ := by
  obtain hl := lay_nums hk3 hk6
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; omega_arith) (by omega_arith)]; exact h1
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; omega_arith) (by omega_arith)]; exact h2
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; omega_arith) (by omega_arith)]; exact h3
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; omega_arith) (by omega_arith)]; exact h4
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; omega_arith) (by omega_arith)]; exact h5

/-- The caller's argument at `[esp + ao]` holding `edi`, readable, apart
from the working space and from the 28 bytes of stack below `esp`, which
are apart from the working space too. -/
structure LadArg (s : State) (base : Addr) (ao : Nat) : Prop where
  s28 : 28 ≤ (s.gpr .esp).toNat
  sz : (s.gpr .esp).toNat ≤ base.toNat ∨ base.toNat + 8192 + 28 ≤ (s.gpr .esp).toNat
  rd : InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) ao) 4
  val : s.mem.readW (addr (s.gpr .esp) ao) 32 = s.gpr .edi
  aw : Region.Disjoint ⟨addr (s.gpr .esp) ao, 4⟩ ⟨base, 8192⟩
  as : Region.Disjoint ⟨addr (s.gpr .esp) ao, 4⟩ (below (s.gpr .esp) 28)

/-- The argument survives a change of the registers but `esp` and `edi`, and
of memory within the working space and the stack below `esp`. -/
theorem LadArg.keep {s s' : State} {base : Addr} {ao : Nat} (h : LadArg s base ao)
    (hsp : s'.gpr .esp = s.gpr .esp) (hedi : s'.gpr .edi = s.gpr .edi) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hf : Frame [⟨base, 8192⟩, below (s.gpr .esp) 28] s.mem s'.mem) :
    LadArg s' base ao := by
  refine ⟨by rw [hsp]; exact h.s28, by rw [hsp]; exact h.sz, by rw [hsp, hrd, hwr]; exact h.rd, ?_,
    by rw [hsp]; exact h.aw, by rw [hsp]; exact h.as⟩
  rw [hsp, hedi, hf.readW (r := ⟨addr (s.gpr .esp) ao, 4⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.aw
    · exact h.as) (by decide), h.val]

/-- The `z` bytes below `sp` (`z ≥ 28`) apart from the working space. -/
theorem sep_of {sp : BitVec 32} {base : Addr} {z : Nat} (hz : 28 ≤ z)
    (hn : base.toNat + 8192 ≤ 2 ^ 32)
    (hd : Region.Disjoint ⟨sp.setWidth 64 - BitVec.ofNat 64 z, z⟩ ⟨base, 8192⟩) :
    sp.toNat ≤ base.toNat ∨ base.toNat + 8192 + 28 ≤ sp.toNat := by
  by_contra h
  simp only [not_or, Nat.not_le] at h
  have hb := sp.isLt
  by_cases hc : base.toNat + z ≤ sp.toNat
  · refine hd (sp.setWidth 64 - BitVec.ofNat 64 z) ?_ ?_
    · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith
    · simp only [Region.Contains]
      bv_omega
  · refine hd base ?_ ?_
    · simp only [Region.Contains]
      bv_omega
    · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith

/-- The argument at `[esp + ao]`, from a caller's `z ≥ 28` bytes of stack
apart from the working space. -/
theorem LadArg.of {s : State} {base : Addr} {ao z : Nat} (hz : 28 ≤ z) (hsp : z ≤ (s.gpr .esp).toNat)
    (hfit : (s.gpr .esp).toNat + ao + 4 ≤ 2 ^ 32) (hn : base.toNat + 8192 ≤ 2 ^ 32)
    (hd : Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 z, z⟩ ⟨base, 8192⟩)
    (hrd : InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) ao) 4)
    (hval : s.mem.readW (addr (s.gpr .esp) ao) 32 = s.gpr .edi)
    (haw : Region.Disjoint ⟨addr (s.gpr .esp) ao, 4⟩ ⟨base, 8192⟩) : LadArg s base ao := by
  obtain ha : (addr (s.gpr .esp) ao).toNat = (s.gpr .esp).toNat + ao := by
    simp only [addr, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith
  refine ⟨by omega_arith, sep_of hz hn hd, hrd, hval, haw, Region.disjoint_of_le (.inr (by
    show (below (s.gpr .esp) 28).base.toNat + 28 ≤ (addr (s.gpr .esp) ao).toNat
    rw [below_toNat _ (by omega_arith), ha]; omega_arith)) (by show _ + 4 ≤ _; rw [ha]; omega_arith)
    (by show (below (s.gpr .esp) 28).base.toNat + 28 ≤ _; rw [below_toNat _ (by omega_arith)]; omega_arith)⟩

/-- Apart from each of a few ranges, for numbers of the layout. -/
tactic_template "apart_ranges" : tactic => `(tactic| (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq_or_imp, forall_eq, List.mem_singleton]; omega_arith))

/-- As `apart_ranges`, among which memory past the working space. -/
macro "apart_rangesW" : tactic => `(tactic| plain_simp_names (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq_or_imp, forall_eq, List.mem_singleton, VG.Proof.Weierstrass.X86.Mont.outW]; omega_arith))

/-- Within the point functions' slots and own working space. -/
macro "in_pt" : tactic => `(tactic| plain_simp_names (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq_or_imp, forall_eq, List.mem_singleton, exists_eq_left]; omega_arith))

end VG.Proof.Weierstrass.X86.Point
