module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLow
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBuild
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaSteps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaComm
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym

/-!
# The IFMA inversion on x86-64: a batch

A batch's update and divsteps (`iter`), the next batch's low words and matrix.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64

theorem st256_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 32 ≤ size)
    (v : BitVec 256) : s.store256 (s.ea (sc d)) v = some { s with mem := s.mem.writeW (off base d) v } := by
  rw [ea_sc, hs.rdi, State.store256, ite_eq_left ⟨_, hs.wr, hs.contains hd (by decide)⟩]

theorem word_w256_in (m : Mem) (base : Addr) (d : Nat) (v : BitVec 256) {k : Nat} (hk : k < 4) :
    word (m.writeW (off base d) v) base (d + 8 * k) = qword256 v k := by
  simp only [Mont.word, off]
  rw [show base + BitVec.ofNat 64 (d + 8 * k) = base + BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * k) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add],
    readW_writeW_inside _ _ _ (k := 8 * k) (n := 8) (by omega) (by decide), qword256,
    show 64 * k = 8 * (8 * k) by omega]

theorem word_w256_out (m : Mem) (base : Addr) {d e : Nat} (v : BitVec 256) (h : d + 8 ≤ e ∨ e + 32 ≤ d)
    (hd : d + 8 ≤ 2 ^ 64) (he : e + 32 ≤ 2 ^ 64) : word (m.writeW (off base e) v) base d = word m base d :=
  Mem.readW_writeW_sep (Offset.sep base h hd he) (by decide)

theorem writeW256_outside' (m : Mem) (base : Addr) {d : Nat} (v : BitVec 256) (h : d + 32 ≤ 2 ^ 64) :
    Outside base d 32 m (m.writeW (off base d) v) :=
  VG.Proof.Bignum.X86_64.AmmSym.writeW256_outside m base v h

theorem vy_mem (s : State) (m : Mem) (r : VReg) : ({ s with mem := m } : State).vy r = s.vy r := by
  cases r <;> rfl

theorem evst_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : VReg) {d : Nat}
    (hd : d + 32 ≤ size) :
    WP isa (.block [.evStore (sc d) r]) s fun t => t = { s with mem := s.mem.writeW (off base d) (s.vy r) } := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, st256_sc hs hd, Option.some.injEq, exists_eq_left']

/-- `cwStores`: limbs `0 … 2` of the four numbers into `CW`. -/
theorem cwStores_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat)
    (hD : oCW D + 96 ≤ size) :
    WP isa (.block (cwStores D)) s fun t => t = { s with mem := t.mem } ∧
      (∀ j < 3, ∀ k < 4, word t.mem base (oCW D + 32 * j + 8 * k) = qword256 (s.vy (X j)) k) ∧
      Outside base (oCW D) 96 s.mem t.mem := by
  have nw := hs.nowrap
  rw [show cwStores D = [.evStore (sc (oCW D + 32 * 0)) (X 0)] ++ ([.evStore (sc (oCW D + 32 * 1)) (X 1)] ++
      [.evStore (sc (oCW D + 32 * 2)) (X 2)]) from rfl, WP.block_append_iff]
  refine WP.mono (evst_ok hs (X 0) (by omega)) fun s₁ e1 => ?_
  have hs₁ : Scr s₁ base size := by subst e1; exact ⟨hs.rdi, hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (evst_ok hs₁ (X 1) (by omega)) fun s₂ e2 => ?_
  have hs₂ : Scr s₂ base size := by subst e2; exact ⟨hs₁.rdi, hs₁.wr, hs₁.nowrap⟩
  refine WP.mono (evst_ok hs₂ (X 2) (by omega)) fun t e3 => ?_
  subst e1; subst e2; subst e3
  refine ⟨rfl, fun j hj k hk => ?_, fun x hx => ?_⟩
  · simp only [vy_mem]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [word_w256_out _ _ _ (by omega) (by omega) (by omega), word_w256_out _ _ _ (by omega) (by omega) (by omega),
        word_w256_in _ _ _ _ hk]
    · rw [word_w256_out _ _ _ (by omega) (by omega) (by omega), word_w256_in _ _ _ _ hk]
    · rw [word_w256_in _ _ _ _ hk]
  · dsimp only
    rw [writeW256_outside' _ _ _ (by omega) x (by omega), writeW256_outside' _ _ _ (by omega) x (by omega),
      writeW256_outside' _ _ _ (by omega) x (by omega)]

end VG.Proof.Weierstrass.X86_64.IV
