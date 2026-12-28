module

public import VerifiedGarbage.Proof.Fe48.X86_64.DuoSym
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ZSym
import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
import VerifiedGarbage.Proof.Sha3.X86_64.Lines.Rounds
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the instructions' semantics, for any program, build alongside the checker's soundness and `P521DuoVal`

/-!
# Straight-line code on 512-bit vectors of two field elements: the x86-64 instructions

The code of a list of `Duo.DI` (`Duo.code`) does what `Duo.run` says, on the quadwords of the registers and of the rows,
where the rows may be written and are apart from each other and from the constants (`Env`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Duo

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.Duo
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Proof.P256.X86_64.Ifma (vm)
open VG.Proof.Fe48.X86_64.P384.CombSel (vreg_inj qword_ternlog ternW ternW_bit)
open VG.Proof.Sha3.X86_64.Lines (vzqword_setVz qword_maskLane qword_qwordLane)
open VG.Proof.Poly1305.X86_64.Avx2 (qword_paddq qword256_perm qword256_eq sel4 sel4_lt)
open VG.Proof.Bignum.X86_64.Ifma (qword256_cat2)
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat qword_madd52 qword_psubq)

/-- Where the code runs: `N` rows that it may write, and `K` constant vectors `C`. -/
structure Env (L : Lay) (N K : Nat) (C : Nat → Nat → BitVec 64) (s₀ : State) : Prop where
  rw : ∀ r < N, InRegions s₀.wr (s₀.ea (L.row r)) 64
  sep : ∀ r < N, ∀ r' < N, r ≠ r' → Mem.Sep (s₀.ea (L.row r)) 64 (s₀.ea (L.row r')) 64
  crd : ∀ c < K, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (L.cst c)) 64
  csep : ∀ c < K, ∀ r < N, Mem.Sep (s₀.ea (L.cst c)) 64 (s₀.ea (L.row r)) 64
  cst : ∀ c < K, ∀ j < 8, s₀.mem.readW (s₀.ea (L.cst c) + BitVec.ofNat 64 (8 * j)) 64 = C c j
  ks : ∀ o, ∀ j < 8, (s₀.kreg (kOf o)).getLsbD j = isM o j

/-- What the code has made of `s₀`: the vector registers, and the rows. -/
structure At (L : Lay) (N : Nat) (s₀ s : State) (u : MS) : Prop where
  eq : vm s₀ s = s
  reg : ∀ r < 32, ∀ j < 8, s.vzqword (vreg r) j = u.r r j
  row : ∀ r < N, ∀ j < 8, s.mem.readW (s₀.ea (L.row r) + BitVec.ofNat 64 (8 * j)) 64 = u.m r j
  mem : ∀ x, (∀ r < N, ¬ (x - s₀.ea (L.row r)).toNat < 64) → s.mem x = s₀.mem x

/-- The operands are ones that `Env` allows. -/
def exOk (N K : Nat) : DI → Bool
  | .mov d a => decide (d < 32 ∧ a < 32)
  | .zero d => decide (d < 32)
  | .add d a b | .sub d a b | .addM _ d a b | .subM _ d a b | .blend _ d a b | .perm2 d a b | .andor d a b | .madd _ d a b
  | .shlv d a b | .shrv d a b => decide (d < 32 ∧ a < 32 ∧ b < 32)
  | .perm d a n => decide (d < 32 ∧ a < 32 ∧ n < 256)
  | .align d a b n => decide (d < 32 ∧ a < 32 ∧ b < 32 ∧ n < 8)
  | .shl d a n | .shr d a n => decide (d < 32 ∧ a < 32 ∧ n < 64)
  | .ldc d c => decide (d < 32 ∧ c < K)
  | .addc d a c | .andc d a c => decide (d < 32 ∧ a < 32 ∧ c < K)
  | .st r a => decide (r < N ∧ a < 32)
  | .ld d r => decide (d < 32 ∧ r < N)
  | .bc2 d r l => decide (d < 32 ∧ r < N ∧ l < 4)
  | .bc1 d r q => decide (d < 32 ∧ r < N ∧ q < 8)

theorem ea_more (s : State) (m : MemOp) (d : Nat) : s.ea (more m d) = s.ea m + BitVec.ofNat 64 d := by
  have e : BitVec.ofInt 64 (m.disp + (d : Int)) = BitVec.ofInt 64 m.disp + BitVec.ofNat 64 d := by
    rw [BitVec.ofInt_add]; rfl
  cases h : m.index <;> simp only [State.ea, more, h, e, BitVec.add_assoc]

variable {L : Lay} {N K : Nat} {C : Nat → Nat → BitVec 64} {s₀ s : State} {u : MS}

theorem At.gpr (h : At L N s₀ s u) : s.gpr = s₀.gpr := by rw [← h.eq]; rfl
theorem At.rd (h : At L N s₀ s u) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem At.wr (h : At L N s₀ s u) : s.wr = s₀.wr := by rw [← h.eq]; rfl
theorem At.kreg (h : At L N s₀ s u) : s.kreg = s₀.kreg := by rw [← h.eq]; rfl
theorem At.ea (h : At L N s₀ s u) (m : MemOp) : s.ea m = s₀.ea m := by simp only [State.ea, h.gpr]

theorem vm_setVz {s₀ s : State} (h : vm s₀ s = s) (d : VReg) (a b c e : BitVec 128) :
    vm s₀ (s.setVz d a b c e) = s.setVz d a b c e := by
  rw [← h]; cases d <;> rfl

theorem mem_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : (s.setVz d a b c e).mem = s.mem := by
  cases d <;> rfl

theorem At.set (h : At L N s₀ s u) {d : Nat} (hd : d < 32) (f : Nat → BitVec 128) {v : Nat → BitVec 64}
    (hv : ∀ j < 8, qword (f (j / 2)) (j % 2) = v j) :
    At L N s₀ (s.setVz (vreg d) (f 0) (f 1) (f 2) (f 3)) { u with r := upd u.r d v } := by
  refine ⟨vm_setVz h.eq .., fun r hr j hj => ?_, fun r hr j hj => ?_, fun x hx => ?_⟩
  · rw [vzqword_setVz _ _ _ _ hj]
    simp only [upd]
    by_cases e : r = d
    · rw [ite_eq_left ((vreg_inj hr hd).2 e), ite_eq_left e]; exact hv j hj
    · rw [ite_eq_right (fun h => e ((vreg_inj hr hd).1 h)), ite_eq_right e]; exact h.reg r hr j hj
  · rw [mem_setVz]; exact h.row r hr j hj
  · rw [mem_setVz]; exact h.mem x hx

theorem inside {rs : List Region} {a : Addr} (h : InRegions rs a 64) {d n : Nat} (hd : d + n ≤ 64) (hn : 0 < n) :
    InRegions rs (a + BitVec.ofNat 64 d) n := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold Region.Contains at *
  have e : a + BitVec.ofNat 64 d - r.base = a - r.base + BitVec.ofNat 64 d := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d)]
  have := Nat.mod_le ((a - r.base).toNat + d) (2 ^ 64)
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  omega

theorem inReg_right {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions ws a n) : InRegions (rs ++ ws) a n := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, List.mem_append_right _ hr, h⟩

/-- Quadword `j` of 64 bytes loaded. -/
theorem qword_load (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    qword ((m.readW a 512).extractLsb' (128 * (j / 2)) 128) (j % 2) = m.readW (a + BitVec.ofNat 64 (8 * j)) 64 := by
  rw [← readW_extract m a (w := 512) (k := 8 * j) (n := 8) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 64 * (j % 2) + i < 128 by omega]
  exact congrArg _ (by omega)

/-- Quadword `j` of 16 bytes loaded. -/
theorem qword_load2 (m : Mem) (a : Addr) {j : Nat} (hj : j < 2) :
    qword (m.readW a 128) j = m.readW (a + BitVec.ofNat 64 (8 * j)) 64 := by
  rw [← readW_extract m a (w := 128) (k := 8 * j) (n := 8) (by omega), qword]
  exact congrArg (fun i => (m.readW a 128).extractLsb' i 64) (by omega)

/-- Quadword `j` of four lanes. -/
theorem qword_cat4 (z : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    (z 3 ++ z 2 ++ z 1 ++ z 0 : BitVec 512).extractLsb' (8 * (8 * j)) (8 * 8) = qword (z (j / 2)) (j % 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  rcases (by omega : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3) with e | e | e | e <;> rw [e]
  · rw [ite_eq_left (by omega)]; exact congrArg _ (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact congrArg _ (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact congrArg _ (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact congrArg _ (by omega)

/-- The constants stay. -/
theorem At.cst (E : Env L N K C s₀) (h : At L N s₀ s u) {c : Nat} (hc : c < K) {j : Nat} (hj : j < 8) :
    s.mem.readW (s₀.ea (L.cst c) + BitVec.ofNat 64 (8 * j)) 64 = C c j := by
  rw [← E.cst c hc j hj]
  refine Mem.readW_congr fun i hi => h.mem _ fun r hr => E.csep c hc r hr _ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
  omega

theorem maddQ_eq (h : Bool) (d a b : BitVec 64) : mad52 h d a b = maddQ h d a b := by
  apply BitVec.eq_of_toNat_eq
  rw [mad52_toNat, maddQ, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

private theorem andor_eq (a b c : BitVec 64) : ternW a b c 0xEA = (a &&& b) ||| c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

theorem qword_vvar (f : BitVec 64 → Nat → BitVec 64) (hf : ∀ x n, 64 ≤ n → f x n = 0) (a b : BitVec 128) {i : Nat} (hi : i < 2) :
    qword ((if (qword b 1).toNat < 64 then f (qword a 1) (qword b 1).toNat else 0) ++
      (if (qword b 0).toNat < 64 then f (qword a 0) (qword b 0).toNat else 0 : BitVec 64)) i =
      f (qword a i) (qword b i).toNat := by
  rw [VG.X86_64.StraightY.qword_app _ _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ite_eq_left rfl]; split
    · rfl
    · rw [hf _ _ (by omega)]
  · rw [ite_eq_right (by decide)]; split
    · rfl
    · rw [hf _ _ (by omega)]

/-- One instruction. -/
theorem step_exec (E : Env L N K C s₀) (h : At L N s₀ s u) {i : DI} (hi : exOk N K i = true) :
    ∃ s', exec (i.instr L) s = some s' ∧ At L N s₀ s' (step C u i) := by
  have m2 : ∀ j, j % 2 < 2 := fun j => Nat.mod_lt _ (by decide)
  have R : ∀ {r : Nat}, r < 32 → ∀ {j : Nat}, j < 8 → qword (s.vz (vreg r) (j / 2)) (j % 2) = u.r r j :=
    fun hr _ hj => h.reg _ hr _ hj
  cases i <;> simp only [exOk, decide_eq_true_eq] at hi
  case mov d a => exact ⟨_, rfl, h.set hi.1 (fun i => s.vz (vreg a) i) fun j hj => R hi.2 hj⟩
  case zero d =>
    refine ⟨_, rfl, h.set hi (fun i => XBinOp.eval .pxor (s.vz (vreg d) i) (s.vz (vreg d) i)) fun j hj => ?_⟩
    simp only [XBinOp.eval, BitVec.xor_self, val]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [qword]
  case add d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => XBinOp.eval .paddq (s.vz (vreg a) i) (s.vz (vreg b) i)) fun j hj => ?_⟩
    rw [qword_paddq _ _ (m2 j), R hi.2.1 hj, R hi.2.2 hj]; rfl
  case sub d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => XBinOp.eval .psubq (s.vz (vreg a) i) (s.vz (vreg b) i)) fun j hj => ?_⟩
    rw [qword_psubq _ _ (m2 j), R hi.2.1 hj, R hi.2.2 hj]; rfl
  case addM o d a b =>
    refine ⟨_, by cases o <;> rfl, h.set hi.1 (fun i => maskLane 8 (s.kreg (kOf o))
      (XBinOp.eval .paddq (s.vz (vreg a) i) (s.vz (vreg b) i)) (s.vz (vreg d) i) i) fun j hj => ?_⟩
    rw [qword_maskLane _ _ _ (by omega) (m2 j), show 2 * (j / 2) + j % 2 = j by omega, h.kreg, E.ks o j hj,
      qword_paddq _ _ (m2 j), R hi.2.1 hj, R hi.2.2 hj, R hi.1 hj]; rfl
  case subM o d a b =>
    refine ⟨_, by cases o <;> rfl, h.set hi.1 (fun i => maskLane 8 (s.kreg (kOf o))
      (XBinOp.eval .psubq (s.vz (vreg a) i) (s.vz (vreg b) i)) (s.vz (vreg d) i) i) fun j hj => ?_⟩
    rw [qword_maskLane _ _ _ (by omega) (m2 j), show 2 * (j / 2) + j % 2 = j by omega, h.kreg, E.ks o j hj,
      qword_psubq _ _ (m2 j), R hi.2.1 hj, R hi.2.2 hj, R hi.1 hj]; rfl
  case blend o d a b =>
    refine ⟨_, by cases o <;> rfl, h.set hi.1 (fun i => maskLane 8 (s.kreg (kOf o))
      (s.vz (vreg b) i) (s.vz (vreg a) i) i) fun j hj => ?_⟩
    rw [qword_maskLane _ _ _ (by omega) (m2 j), show 2 * (j / 2) + j % 2 = j by omega, h.kreg, E.ks o j hj,
      R hi.2.1 hj, R hi.2.2 hj]; rfl
  case perm d a n =>
    have en : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨_, rfl, h.set hi.1 (fun i => (if i < 2 then permQwords (s.vz (vreg a) 1 ++ s.vz (vreg a) 0) (BitVec.ofNat 8 n)
      else permQwords (s.vz (vreg a) 3 ++ s.vz (vreg a) 2) (BitVec.ofNat 8 n)).extractLsb' (128 * (i % 2)) 128)
      fun j hj => ?_⟩
    have hs := sel4_lt n (j % 4)
    refine Eq.trans ?_ (R hi.2.1 (show 4 * (j / 4) + sel4 n (j % 4) < 8 by omega))
    have ht : j % 4 < 4 := Nat.mod_lt _ (by decide)
    have key : ∀ x y : BitVec 128, qword ((permQwords (x ++ y) (BitVec.ofNat 8 n)).extractLsb' (128 * (j / 2 % 2)) 128) (j % 2) =
        qword (if sel4 n (j % 4) < 2 then y else x) (sel4 n (j % 4) % 2) := fun x y => by
      rw [show j / 2 % 2 = j % 4 / 2 by omega, show j % 2 = j % 4 % 2 by omega, ← qword256_eq, qword256_perm _ _ ht, en,
        qword256_cat2 _ _ hs]
    show _ = qword (s.vz (vreg a) ((4 * (j / 4) + sel4 n (j % 4)) / 2)) ((4 * (j / 4) + sel4 n (j % 4)) % 2)
    split
    · rw [key, show (4 * (j / 4) + sel4 n (j % 4)) % 2 = sel4 n (j % 4) % 2 by omega]
      split
      · rw [show (4 * (j / 4) + sel4 n (j % 4)) / 2 = 0 by omega]
      · rw [show (4 * (j / 4) + sel4 n (j % 4)) / 2 = 1 by omega]
    · rw [key, show (4 * (j / 4) + sel4 n (j % 4)) % 2 = sel4 n (j % 4) % 2 by omega]
      split
      · rw [show (4 * (j / 4) + sel4 n (j % 4)) / 2 = 2 by omega]
      · rw [show (4 * (j / 4) + sel4 n (j % 4)) / 2 = 3 by omega]
  case perm2 d a b =>
    refine ⟨_, rfl, h.set hi.1 (qwordLane (s.vperm2Qword (vreg d) (vreg a) (vreg b))) fun j hj => ?_⟩
    rw [qword_qwordLane]
    simp only [State.vperm2Qword, val, h.reg d hi.1 j hj]
    have := Nat.mod_lt (u.r d j).toNat (show 16 > 0 by decide)
    split
    · exact h.reg _ hi.2.1 _ ‹_›
    · exact h.reg _ hi.2.2 _ (by omega)
  case align d a b n =>
    refine ⟨_, rfl, h.set hi.1 (qwordLane (alignElts 8 (zqwordOf (s.vz (vreg a))) (zqwordOf (s.vz (vreg b)))
      (BitVec.ofNat 8 n))) fun j hj => ?_⟩
    rw [qword_qwordLane]
    simp only [alignElts, val, BitVec.toNat_ofNat]
    rw [show n % 2 ^ 8 % 8 = n by omega]
    split
    · exact h.reg _ hi.2.2.1 _ ‹_›
    · exact h.reg _ hi.2.1 _ (by omega)
  case andor d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => ternlog (s.vz (vreg d) i) (s.vz (vreg a) i) (s.vz (vreg b) i) 0xEA) fun j hj => ?_⟩
    rw [qword_ternlog _ _ _ _ (m2 j), andor_eq, R hi.1 hj, R hi.2.1 hj, R hi.2.2 hj]; rfl
  case madd hh d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => madd52 hh (s.vz (vreg d) i) (s.vz (vreg a) i) (s.vz (vreg b) i)) fun j hj => ?_⟩
    rw [qword_madd52 _ _ _ _ (m2 j), maddQ_eq, R hi.1 hj, R hi.2.1 hj, R hi.2.2 hj]; rfl
  case shl d a n =>
    have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨_, rfl, h.set hi.1 (fun i => XShiftOp.eval .psllq (s.vz (vreg a) i) (BitVec.ofNat 8 n)) fun j hj => ?_⟩
    rw [VG.X86_64.StraightY.qword_psllq _ (by omega) (m2 j), e, R hi.2.1 hj]; rfl
  case shr d a n =>
    have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨_, rfl, h.set hi.1 (fun i => XShiftOp.eval .psrlq (s.vz (vreg a) i) (BitVec.ofNat 8 n)) fun j hj => ?_⟩
    rw [VG.X86_64.StraightY.qword_psrlq _ (by omega) (m2 j), e, R hi.2.1 hj]; rfl
  case shlv d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => VVarOp.eval .vpsllvq (s.vz (vreg a) i) (s.vz (vreg b) i)) fun j hj => ?_⟩
    refine (qword_vvar (· <<< ·) (fun x n hn => BitVec.shiftLeft_eq_zero hn) _ _ (m2 j)).trans ?_
    rw [R hi.2.1 hj, R hi.2.2 hj]; rfl
  case shrv d a b =>
    refine ⟨_, rfl, h.set hi.1 (fun i => VVarOp.eval .vpsrlvq (s.vz (vreg a) i) (s.vz (vreg b) i)) fun j hj => ?_⟩
    refine (qword_vvar (· >>> ·) (fun x n hn => BitVec.ushiftRight_eq_zero hn) _ _ (m2 j)).trans ?_
    rw [R hi.2.1 hj, R hi.2.2 hj]; rfl
  case ldc d c =>
    have hr := E.crd c hi.2
    rw [← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, State.load512, hr, ite_true, Option.map_some],
      h.set hi.1 (fun i => (s.mem.readW (s.ea (L.cst c)) 512).extractLsb' (128 * i) 128) fun j hj => ?_⟩
    rw [qword_load _ _ hj, h.ea, h.cst E hi.2 hj]; rfl
  case addc d a c =>
    have hr := E.crd c hi.2.2
    rw [← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, EMemOp.align, EMemOp.bytes, State.loadZ, Nat.mod_one, hr, ite_true,
      Option.map_some, BitVec.setWidth_eq], h.set hi.1 (EMemOp.lane (.bin .vpaddq (vreg a)) s (vreg d)
        (s.mem.readW (s.ea (L.cst c)) 512)) fun j hj => ?_⟩
    simp only [EMemOp.lane, EBinOp.sse]
    rw [qword_paddq _ _ (m2 j), qword_load _ _ hj, R hi.2.1 hj, h.ea, h.cst E hi.2.2 hj]; rfl
  case andc d a c =>
    have hr := E.crd c hi.2.2
    rw [← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, EMemOp.align, EMemOp.bytes, State.loadZ, Nat.mod_one, hr, ite_true,
      Option.map_some, BitVec.setWidth_eq], h.set hi.1 (EMemOp.lane (.bin .vpandq (vreg a)) s (vreg d)
        (s.mem.readW (s.ea (L.cst c)) 512)) fun j hj => ?_⟩
    simp only [EMemOp.lane, EBinOp.sse]
    show qword (_ &&& _) _ = _
    rw [VG.X86_64.StraightY.qword_and, qword_load _ _ hj, R hi.2.1 hj, h.ea, h.cst E hi.2.2 hj]; rfl
  case st r a =>
    have hr := E.rw r hi.1
    rw [← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, State.store512, hr, ite_true]; rfl, ?_⟩
    rw [h.ea]
    refine ⟨?_, fun r' hr' j hj => ?_, fun r' hr' j hj => ?_, fun x hx => ?_⟩
    · have e := h.eq
      generalize s.vz (vreg a) 3 ++ s.vz (vreg a) 2 ++ s.vz (vreg a) 1 ++ s.vz (vreg a) 0 = w
      rw [← e]; rfl
    · refine Eq.trans ?_ (h.reg r' hr' j hj)
      generalize vreg r' = q
      cases q <;> rfl
    · simp only [step, upd]
      by_cases e : r' = r
      · subst e
        rw [ite_eq_left rfl]
        refine (readW_writeW_inside _ _ _ (k := 8 * j) (n := 8) (by omega) (by decide)).trans ?_
        rw [← R hi.2 hj]
        exact qword_cat4 (s.vz (vreg a)) hj
      · rw [ite_eq_right e, ← h.row r' hr' j hj]
        refine Mem.readW_writeW_sep (fun y hy => E.sep r' hr' r hi.1 e y ?_) (by decide)
        rw [Offset.sub_add_eq, Offset.toNat_sub_ofNat] at hy
        have := (y - s₀.ea (L.row r')).isLt
        simp only [Nat.reduceDiv] at hy
        omega
    · exact (Mem.write_apply (hx r hi.1)).trans (h.mem x hx)
  case ld d r =>
    have hr := inReg_right (rs := s₀.rd) (E.rw r hi.2)
    rw [← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, State.load512, hr, ite_true, Option.map_some],
      h.set hi.1 (fun i => (s.mem.readW (s.ea (L.row r)) 512).extractLsb' (128 * i) 128) fun j hj => ?_⟩
    rw [qword_load _ _ hj, h.ea, h.row r hi.2 j hj]; rfl
  case bc2 d r l =>
    have hr := inside (inReg_right (rs := s₀.rd) (E.rw r hi.2.1)) (d := 16 * l) (n := 16) (by omega) (by decide)
    rw [← ea_more, ← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, EMemOp.align, EMemOp.bytes, State.loadZ, Nat.mod_one, hr, ite_true,
      Option.map_some], h.set hi.1 (EMemOp.lane .vbroadcasti32x4 s (vreg d)
        ((s.mem.readW (s.ea (more (L.row r) (16 * l))) 128).setWidth 512)) fun j hj => ?_⟩
    simp only [EMemOp.lane]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, h.ea, ea_more]
    refine Eq.trans ?_ (h.row r hi.2.1 (2 * l + j % 2) (by omega))
    rw [qword_load2 _ _ (m2 j), BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * l + 8 * (j % 2) = 8 * (2 * l + j % 2) by omega]
  case bc1 d r q =>
    have hr := inside (inReg_right (rs := s₀.rd) (E.rw r hi.2.1)) (d := 8 * q) (n := 8) (by omega) (by decide)
    rw [← ea_more, ← h.rd, ← h.wr, ← h.ea] at hr
    refine ⟨_, by simp only [DI.instr, exec, EMemOp.align, EMemOp.bytes, State.loadZ, Nat.mod_one, hr, ite_true,
      Option.map_some], h.set hi.1 (EMemOp.lane .vpbroadcastq s (vreg d)
        ((s.mem.readW (s.ea (more (L.row r) (8 * q))) 64).setWidth 512)) fun j hj => ?_⟩
    simp only [EMemOp.lane]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, h.ea, ea_more, h.row r hi.2.1 q hi.2.2,
      VG.X86_64.StraightY.qword_app _ _ (m2 j)]
    split <;> rfl

/-- The code. -/
theorem run_exec (E : Env L N K C s₀) : ∀ (is : List DI) {s : State} {u : MS}, is.all (exOk N K) = true → At L N s₀ s u →
    WP isa (.block (code L is)) s fun s' => At L N s₀ s' (run C u is)
  | [], _, _, _, h => WP.block_nil h
  | i :: is, s, u, ho, h => by
    rw [List.all_cons, Bool.and_eq_true] at ho
    obtain ⟨s', hx, h'⟩ := step_exec E h ho.1
    exact WP.block_cons_iff.2 ⟨s', hx, run_exec E is ho.2 h'⟩

end VG.Proof.Fe48.X86_64.Duo
