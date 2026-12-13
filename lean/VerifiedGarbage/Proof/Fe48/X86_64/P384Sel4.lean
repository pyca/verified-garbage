module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Fe48.X86_64.P384SelKfrt
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

-- separate module: the selection's proof, which no change to the loop's proof should repeat
/-!
# P-384 on x86-64 with AVX512_IFMA: the entries of the comb of four rounds

The entry of digit `rbx` of `VG_P384_HCOMB64` (16 combs of 6 teeth 4 bits
apart, `Impl/Fe48/X86_64/P384HComb4.lean`), selected to `en` (`selBody`):
its words, and in `r9` the mask of its top tooth's being clear.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb4

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.X25519.X86_64 (Keeps)

section
variable {base : Addr}

/-- `n` words `256` bytes apart from `T + d`: a coordinate of an entry of the tables stored by columns. -/
def colsVal (m : Mem) (T : Addr) (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m.readW (T + BitVec.ofNat 64 d) 64).toNat + 2 ^ 64 * colsVal m T (d + 256) k

theorem colsVal_congr {m m' : Mem} {T : Addr} : ∀ (n d : Nat), (∀ i < n, m'.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64 =
    m.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64) → colsVal m' T d n = colsVal m T d n
  | 0, _, _ => rfl
  | n + 1, d, h => by
    simp only [colsVal]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    have h1 : ∀ i < n, m'.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 = m.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 :=
      fun i hi => by have := h (i + 1) (by omega); rw [show d + 256 * (i + 1) = d + 256 + 256 * i by omega] at this; exact this
    rw [h0, colsVal_congr n (d + 256) h1]

theorem words_cols {m m' : Mem} {B T : Addr} : ∀ (n o d : Nat), (∀ i < n, Mont.word m B (o + 8 * i) =
    m'.readW (T + BitVec.ofNat 64 (d + 256 * i)) 64) → wordsVal m B o n = colsVal m' T d n
  | 0, _, _, _ => rfl
  | n + 1, o, d, h => by
    simp only [wordsVal, colsVal]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    have h1 : ∀ i < n, Mont.word m B (o + 8 + 8 * i) = m'.readW (T + BitVec.ofNat 64 (d + 256 + 256 * i)) 64 := fun i hi => by
      have := h (i + 1) (by omega)
      rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega, show d + 256 * (i + 1) = d + 256 + 256 * i by omega] at this
      exact this
    rw [h0, words_cols n (o + 8) (d + 256) h1]

/-- `rdx` at the table of comb `j mod 16`. -/
theorem table4_ok {s : State} {j : Nat} (hj : j < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table4) s fun t => (t.gpr .rdx = s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (3072 * (j % 16)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table4
  xrun [hb]
  have s15 : BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 (2 ^ 4 - 1) := by decide
  have w : (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 := by decide
  have e : (BitVec.ofNat 64 j &&& BitVec.signExtend 64 (15 : BitVec 32)).toNat * (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 * (j % 16) := by
    rw [BitVec.toNat_and, s15, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 4 - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  rw [e]
  rfl

end

section
variable {base T : Addr}

/-- The table at `T`, readable and away from the working space. -/
structure HTab4 (base T : Addr) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB64" = T
  rd : InRegions (s.rd ++ s.wr) T 49152
  far : Far base T 49152

/-- The bits that a pass reads, at `TB4`: bit `q` of `X`. -/
def Bits4 (X : Nat) (base : Addr) (m : Mem) : Prop := ∀ q < 768, m (off base (2240 + q)) = if X.testBit q then 1 else 0

theorem kw4 : K4.w = 6 := rfl
theorem kb4 : K4.bits = 2240 := rfl

theorem mov9 (s : State) : WP isa (.block [.mov .r9 (.reg .rcx)]) s fun t => (t.gpr .r9 = s.gpr .rcx ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The entry of digit `j` to `en`, at `r11`: entry `hIdx X 6 4 j 0` of comb `j mod 16`, and `r9` the mask of its top tooth's being clear. -/
theorem selBody_ok {X : Nat} {s : State} (hs : Scr s base 8192) (hT : HTab4 base T s) (hB : Bits4 X base s.mem) {en : Nat}
    (hen' : en + 120 ≤ 8192) (h11 : s.gpr .r11 = base + BitVec.ofNat 64 en) {j : Nat} (hj : j < 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa selBody s fun t => KeepRegs Wide.eR s t ∧ Unch base [(en, 120)] s.mem t.mem ∧ t.gpr .r12 = sg false ∧
      t.gpr .r9 = bmask (!hTop X 6 4 j 0) ∧ t.syms = s.syms ∧
      ∀ i < 12, word t.mem base (en + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (3072 * (j % 16) + 256 * i + 8 * hIdx X 6 4 j 0)) 64 := by
  have nw := hs.nowrap
  have he : hIdx X 6 4 j 0 < 32 := hIdx_lt X 6 4 j 0
  unfold selBody
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (hsignMask_ok K4 hs (B := X) (st := 4) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by rw [kw4]; omega) (by decide) hb hB)
    fun a ⟨a1, ka⟩ sa => ?_
  have ha := hs.of_keepRegs (Keeps.regs ka) (by decide)
  refine WP.mono_syms (mov9 a) fun b ⟨⟨b9, bm⟩, kb⟩ sb => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 j := by rw [kb.gpr _ (by decide), ka.1 _ (by decide), hb]
  refine WP.mono_syms (hdigit_ok K4 hb' (B := X) (st := 4) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by decide) (by rw [kw4]; omega) (by decide) bbx
    (by rw [bm, ka.2.1]; exact hB)) fun c ⟨c1, c8, kc⟩ sc => ?_
  refine WP.mono_syms (index_ok (m := hIdx X 6 4 j 0 + 1) (by omega) c1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [ite_eq_right (by omega : ¬ hIdx X 6 4 j 0 + 1 = 0), Nat.add_sub_cancel] at d8
  rw [decide_eq_false (by omega)] at d12
  refine WP.mono_syms (table4_ok (j := j) (by omega) (by rw [kd.gpr _ (by decide), kc.1 _ (by decide), bbx])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs Wide.eR s f := ((((Keeps.regs ka).mono (by decide)).trans (kb.mono (by decide))).trans (((Keeps.regs kc).mono (by decide)).trans (kd.mono (by decide)))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (kc.2.1.trans (bm.trans ka.2.1)))
  have hc' := hs.of_keepRegs k0 (by decide)
  have o16 : 3072 * (j % 16) + 3072 ≤ 49152 := by have := Nat.mod_lt j (show 16 > 0 by decide); omega
  rw [sd, sc, sb, sa, hT.sym] at fd
  refine WP.mono_syms (P384.SelKfrt.selK_ok hc' hen'
    (by rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), kb.gpr _ (by decide), ka.1 _ (by decide)]; exact h11) he (by rw [kf.gpr _ (by decide)]; exact d8) fd (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o16)
    fun i hi => by rw [Offset.add_add]; exact hT.far _ (by omega)) fun g ⟨kg, ug, wg⟩ sg' => ?_
  refine ⟨k0.trans (kg.mono (by decide)), by rw [← m0]; exact ug, by rw [kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12,
    by rw [kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), b9, a1, kw4], by rw [sg', sf, sd, sc, sb, sa], fun i hi => ?_⟩
  rw [wg i hi, m0, Offset.add_add]
  congr 3 <;> omega

end

end VG.Proof.Fe48.X86_64.P384.HComb4
