module

public import VerifiedGarbage.Proof.MillerRabin.Contract
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Exp1
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Exp4
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.St
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Bignum.OddDivision
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Loads
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Exp3
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Instr
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Loads
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Ops
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Seqs
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint5
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Words
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St

/-! # A candidate on ARMv7: `sigMasks` and `powWord` as a piece (`St.psigPow`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- The header words the masks and the word `2^(t mod 64)` set, from `t`. -/
def VSg (t : Nat) (V : Nat → Nat) : Nat → Nat :=
  upd (upd (upd (upd (upd V sS1 (sg (BitVec.ofNat 32 t)).1.toNat) sS2 (sg (BitVec.ofNat 32 t)).2.1.toNat)
    sS3 (sg (BitVec.ofNat 32 t)).2.2.toNat) sLo (pw (BitVec.ofNat 32 t)).1.toNat) sHi (pw (BitVec.ofNat 32 t)).2.toNat

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

theorem St.psigPow (cert : Cert (.block (sigMasks ++ powWord))) (ht : sTc ∈ LS) (hlt : ∀ σ, E σ → V σ sTc < 2 ^ 32) :
    VP (St P E A L V LS) (.block (sigMasks ++ powWord))
      (St P E A L (fun σ => VSg (V σ sTc) (V σ)) (sHi :: sLo :: sS3 :: sS2 :: sS1 :: LS)) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    have tl := hlt σ e
    generalize et : V σ sTc = t at tl
    have ht' : V σ sTc = t := et
    simp only [sigMasks, powWord, VG.Impl.Bignum.Arm.TwoPower.code, List.cons_append, List.nil_append, List.append_assoc]
    refine h.ldr hw ht (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    rw [ht'] at u1
    refine wp_dp (op2_imm (by decide)) fun s2 u2 => wp_dp (op2_imm (by decide)) fun s3 u3 =>
      wp_mov (op2_lsr (by decide)) fun s4 u4 => wp_dp (op2_imm (by decide)) fun s5 u5 =>
      wp_dp (op2_imm (by decide)) fun s6 u6 => wp_mov (op2_lsr (by decide)) fun s7 u7 =>
      wp_dp (op2_imm (by decide)) fun s8 u8 => wp_dp (op2_imm (by decide)) fun s9 u9 =>
      wp_mov (op2_lsr (by decide)) fun s10 u10 => wp_dp (op2_imm (by decide)) fun s11 u11 => ?_
    have k11 : Rest [.r1, .r2, .r3, .r4] s1 s11 := (u2.rest (by simp)).trans ((u3.rest (by simp)).trans
      ((u4.rest (by simp)).trans ((u5.rest (by simp)).trans ((u6.rest (by simp)).trans ((u7.rest (by simp)).trans
      ((u8.rest (by simp)).trans ((u9.rest (by simp)).trans ((u10.rest (by simp)).trans (u11.rest (by simp))))))))))
    have m11 : s11.mem = s1.mem := by
      rw [u11.mem, u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem]
    have h11 := h1.of_rest k11 m11
    have hw11 := hw1.rest k11
    -- The masks.
    have x3 : s2.gpr .r1 = BitVec.ofNat 32 t &&& 3 := by rw [u2.gpr, dpVal, u1.gpr]
    have z4 : s4.gpr .r2 = (sg (BitVec.ofNat 32 t)).2.2 := by
      rw [u4.gpr, u3.gpr, dpVal, x3]; rfl
    have x7 : s7.gpr .r3 = ((BitVec.ofNat 32 t &&& 3 ^^^ 1) - 1) >>> 31 := by
      rw [u7.gpr, u6.gpr, dpVal, u5.gpr, dpVal, u4.other _ (by decide), u3.other _ (by decide), x3]
    have x10 : s10.gpr .r4 = ((BitVec.ofNat 32 t &&& 3 ^^^ 3) - 1) >>> 31 := by
      rw [u10.gpr, u9.gpr, dpVal, u8.gpr, dpVal, u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide), x3]
    have s1v : s11.gpr .r3 = (sg (BitVec.ofNat 32 t)).1 := by
      rw [u11.gpr, dpVal, u10.other _ (by decide), u9.other _ (by decide), u8.other _ (by decide), x7]; rfl
    refine h11.str hw11 (d := sS1) (by decide) fun s12 h12 hw12 m12 => ?_
    rw [s1v] at h12
    refine wp_dp (op2_reg _ _) fun s13 u13 => ?_
    have h13 := h12.of_rest (u13.rest (ws := [.r4]) (by simp)) u13.mem
    have hw13 := hw12.of_upd u13 (by decide) (by decide) (by decide)
    have s2v : s13.gpr .r4 = (sg (BitVec.ofNat 32 t)).2.1 := by
      rw [u13.gpr, dpVal, m12.gpr, u11.other _ (by decide), x10, u11.other _ (by decide), u10.other _ (by decide),
        u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), z4]; rfl
    refine h13.str hw13 (d := sS2) (by decide) fun s14 h14 hw14 m14 => ?_
    rw [s2v] at h14
    have s3v : s14.gpr .r2 = (sg (BitVec.ofNat 32 t)).2.2 := by
      rw [m14.gpr, u13.other _ (by decide), m12.gpr, u11.other _ (by decide), u10.other _ (by decide),
        u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), z4]
    refine h14.str hw14 (d := sS3) (by decide) fun s15 h15 hw15 m15 => ?_
    rw [s3v] at h15
    -- The word.
    refine h15.ldr hw15 (by simp [ht]) (r := .r1) (by decide) fun s16 h16 hw16 u16 => ?_
    have t16 : upd (upd (upd (V σ) sS1 (sg (BitVec.ofNat 32 t)).1.toNat) sS2 (sg (BitVec.ofNat 32 t)).2.1.toNat)
        sS3 (sg (BitVec.ofNat 32 t)).2.2.toNat sTc = t := by
      simp (config := {decide := true}) only [upd, ↓reduceIte]; exact ht'
    rw [t16] at u16
    refine wp_dp (op2_imm (by decide)) fun s17 u17 => wp_mov (op2_imm (by decide)) fun s18 u18 => ?_
    have x18 : s18.gpr .r1 = BitVec.ofNat 32 t &&& 63 := by rw [u18.other _ (by decide), u17.gpr, dpVal, u16.gpr]
    refine powStep_ok (by decide) x18 u18.gpr fun s19 k19 m19 x19 y19 => ?_
    refine powStep_ok (by decide) x19 y19 fun s20 k20 m20 x20 y20 => ?_
    refine powStep_ok (by decide) x20 y20 fun s21 k21 m21 x21 y21 => ?_
    refine powStep_ok (by decide) x21 y21 fun s22 k22 m22 x22 y22 => ?_
    refine powStep_ok (by decide) x22 y22 fun s23 k23 m23 x23 y23 => ?_
    refine wp_mov (op2_lsr (by decide)) fun s24 u24 => wp_dp (op2_imm (by decide)) fun s25 u25 =>
      wp_mov (op2_imm (by decide)) fun s26 u26 => wp_dp (op2_reg _ _) fun s27 u27 =>
      wp_dp (op2_reg _ _) fun s28 u28 => wp_dp (op2_reg _ _) fun s29 u29 => ?_
    have k29 : Rest [.r1, .r2, .r3, .r4] s16 s29 :=
      ((u17.rest (by simp)).trans ((u18.rest (by simp)).trans (((k19.trans (k20.trans (k21.trans (k22.trans
        k23))))).mono (by simp)))).trans ((u24.rest (by simp)).trans ((u25.rest (by simp)).trans
        ((u26.rest (by simp)).trans ((u27.rest (by simp)).trans ((u28.rest (by simp)).trans (u29.rest (by simp)))))))
    have m29 : s29.mem = s16.mem := by
      rw [u29.mem, u28.mem, u27.mem, u26.mem, u25.mem, u24.mem, m23, m22, m21, m20, m19, u18.mem, u17.mem]
    have h29 := h16.of_rest k29 m29
    have hw29 := hw16.rest k29
    have b25 : s25.gpr .r3 = (BitVec.ofNat 32 t &&& 63) >>> 5 &&& 1 := by
      rw [u25.gpr, dpVal, u24.gpr, x23]
    have hi28 : s28.gpr .r3 = (pw (BitVec.ofNat 32 t)).2 := by
      rw [u28.gpr, dpVal, u27.gpr, dpVal, u26.gpr, u26.other _ (by decide), b25, u27.other _ (by decide),
        u26.other _ (by decide), u25.other _ (by decide), u24.other _ (by decide), y23]; rfl
    have lo29 : s29.gpr .r2 = (pw (BitVec.ofNat 32 t)).1 := by
      rw [u29.gpr, dpVal, u28.other _ (by decide), u27.other _ (by decide), u26.other _ (by decide),
        u25.other _ (by decide), u24.other _ (by decide), y23, hi28]; rfl
    have hi29 : s29.gpr .r3 = (pw (BitVec.ofNat 32 t)).2 := by rw [u29.other _ (by decide), hi28]
    refine h29.str hw29 (d := sLo) (by decide) fun s30 h30 hw30 m30 => ?_
    rw [lo29] at h30
    refine h30.str hw30 (d := sHi) (by decide) fun s31 h31 hw31 m31 => WP.block_nil ⟨e, ?_, hw31⟩
    rw [m30.gpr, hi29] at h31
    show KS P σ (A σ) L (VSg (V σ sTc) (V σ)) _ s31
    rw [ht']
    exact h31

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! # A candidate on ARMv7: conditional halvings and the exponent's top word

`St.phalfIf sl`: `[aEx]` halved if the header word `sl` holds 1;
`St.pexpTop`: the words `W − 2` and `W − 1` of the array `mBase + 27` set
from the header words `sLo` and `sHi`; `shift_div`: the halvings under the
masks divide by `2^σ`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- Halved if `b` is 1. -/
def hIf (x b : Nat) : Nat := if b = 0 then x else x / 2

/-- The halvings under the masks of `σ > 1`, `σ > 2` and `σ > 3` divide by
`2^σ`, `σ = 4` for `t ≡ 0` and `t mod 4` otherwise. -/
theorem shift_div (c t : Nat) :
    hIf (hIf (hIf (c / 2) (b2n (decide (t % 4 ≠ 1)))) (b2n (decide (t % 4 = 3 ∨ t % 4 = 0))))
      (b2n (decide (t % 4 = 0))) = c / 2 ^ (if t % 4 = 0 then 4 else t % 4) := by
  obtain h := Nat.mod_lt t (show 0 < 4 by decide)
  rcases (by omega_arith : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;>
    simp [e, hIf, b2n, Nat.div_div_eq_div_mul]

/-- For an odd `c`, `(c − 1) / 2^σ = c / 2^σ` (`σ ≥ 1`). -/
theorem odd_div {c s : Nat} (hc : c % 2 = 1) (hs : 1 ≤ s) : (c - 1) / 2 ^ s = c / 2 ^ s := by
  exact VG.Proof.Bignum.odd_div hc hs

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `halfIf sl`: `[aEx]` halved if the header word `sl` holds 1. -/
theorem St.phalfIf {sl : Nat} (cs : Cert (sel aEx aH1 aH2 sl)) (hx : aEx ∈ L) (hsl : sl ∈ LS)
    (bit : ∀ σ, E σ → V σ sl ≤ 1) :
    VP (St P E A L V LS) (seqs (halfIf sl))
      (St P E (fun σ => upd (upd (upd (A σ) aH1 (A σ aEx)) aH2 (A σ aEx / 2)) aEx (hIf (A σ aEx) (V σ sl)))
        (aEx :: aH2 :: aH1 :: L) V LS) := by
  simp only [halfIf, seqs]
  refine VP.seq (St.pcopy copyH1Ex_taint (by decide) hx (by decide)) ?_
  refine VP.seq (St.pcopy copyH2Ex_taint (by decide) (by simp [hx]) (by decide)) ?_
  refine VP.seq (St.pmov11 mov11_taint) ?_
  refine VP.seq (St.phalf halfH2_taint (by simp)) ?_
  refine (St.psel cs (by decide) (by simp) (by simp) (by decide) (by decide) hsl bit).mono (fun _ _ h => h)
    fun σ s h => h.mono (fun j hj => ⟨by
      simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h | h <;> simp [h], ?_⟩) fun j hj => ⟨hj, rfl⟩
  simp only [List.mem_cons] at hj
  by_cases e1 : j = aEx
  · subst e1; simp (config := {decide := true}) only [upd, ↓reduceIte, hIf]
  · by_cases e2 : j = aH2
    · subst e2; simp (config := {decide := true}) only [upd, ↓reduceIte]
    · by_cases e3 : j = aH1
      · subst e3; simp (config := {decide := true}) only [upd, ↓reduceIte]
      · simp only [upd, e1, e2, e3, ↓reduceIte]

/-- `expTop`: the words `W − 2` and `W − 1` of `[mBase + 27]` := the header
words `sLo` and `sHi`. -/
theorem St.pexpTop (cert : Cert (.block expTop)) (hj : mBase + 27 ∈ L) (hlo : sLo ∈ LS) (hhi : sHi ∈ LS)
    (hv : ∀ σ, E σ → In P σ → A σ (mBase + 27) < 2 ^ (32 * (P.W - 2)) ∧ V σ sLo < 2 ^ 32 ∧ V σ sHi < 2 ^ 32) :
    VP (St P E A L V LS) (.block expTop)
      (St P E (fun σ => upd (A σ) (mBase + 27)
        (A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * (V σ sLo + 2 ^ 32 * V σ sHi))) ((mBase + 27) :: L) V LS) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    have pre := h.pre
    obtain ⟨ha, hl, hh⟩ := hv σ e pre
    have hW := pre.W_eq
    have wl := pre.wle
    have wg := pre.wge
    obtain fit := hw.arr_fit (j := mBase + 27) (by decide)
    have hS : S P.W = 4 * (P.W + 2) := rfl
    have nw := hw.nowrap
    obtain ea := h.arrs _ hj
    unfold expTop
    refine ptr_ok hw (by decide) (by decide) fun s1 p1 r1 m1 h1 => ?_
    refine wp_dp (op2_lsl (by decide)) fun s2 u2 => wp_dp (op2_imm (by decide)) fun s3 u3 => ?_
    obtain e3 : s3.gpr .r0 = P.B + BitVec.ofNat 32 (arr P.W (mBase + 27) + 4 * (P.W - 2)) := by
      rw [u3.gpr, dpVal, u2.gpr, dpVal, p1, h1.r9]
      have : BitVec.ofNat 32 P.W <<< 2 = BitVec.ofNat 32 (P.W * 2 ^ 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := P.W) (by omega_arith)]
      rw [this, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
        VG.Proof.Rsa.Arm.Recover.add_ofNat_sub32 _ (by omega_arith)]
      congr 2; omega_arith
    obtain k3 : Rest [.r0] s s3 := (r1.mono (by simp)).trans ((u2.rest (by simp)).trans (u3.rest (by simp)))
    obtain m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, m1]
    obtain h3 := h.of_rest k3 m3
    obtain hw3 := hw.rest k3
    refine h3.ldr hw3 hlo (r := .r1) (by decide) fun s4 h4 hw4 u4 => ?_
    obtain a4 : State.addr (s4.gpr .r0 + BitVec.ofNat 32 0) = off (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 2)) := by
      rw [u4.other _ (by decide), e3, BitVec.add_zero]; exact hw.addr (by omega_arith)
    refine wp_str (by decide) a4 (hw4.write (by omega_arith)) fun s5 m5 => ?_
    obtain o5 := writeW32_outside s4.mem (State.addr P.B) (d := arr P.W (mBase + 27) + 4 * (P.W - 2)) (s4.gpr .r1)
      (by omega_arith)
    rw [← m5.mem] at o5
    obtain n5 : num s5.mem P.B P.W (mBase + 27) = A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo := by
      change val32 _ _ _ _ = _
      rw [m5.mem, val32_write_any _ _ _ (show P.W - 2 < P.W by omega_arith) (by omega_arith), u4.gpr,
        ofNat_toNat_lt hl]
      obtain e4 : val32 s4.mem (State.addr P.B) (arr P.W (mBase + 27)) P.W = A σ (mBase + 27) := by
        rw [u4.mem, m3]; exact ea
      rw [e4, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide)
        (by omega_arith)))]
      omega_arith
    obtain h5 := h4.write1 (o := mBase + 27) (ds := []) (Keep.of_arr (d := 4 * (P.W - 2)) o5 (by omega_arith) (by simp))
      (by decide) (by simp) m5.sp m5.rd m5.wr n5 (by simp)
    obtain hw5 := hw4.of_mupd m5
    refine h5.ldr hw5 hhi (r := .r1) (by decide) fun s6 h6 hw6 u6 => ?_
    obtain a6 : State.addr (s6.gpr .r0 + BitVec.ofNat 32 4) =
        off (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 1)) := by
      rw [u6.other _ (by decide), m5.gpr, u4.other _ (by decide), e3, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [show arr P.W (mBase + 27) + 4 * (P.W - 2) + 4 = arr P.W (mBase + 27) + 4 * (P.W - 1) by omega_arith]
      exact hw.addr (by omega_arith)
    refine wp_str (by decide) a6 (hw6.write (by omega_arith)) fun s7 m7 => WP.block_nil ⟨e, ?_, hw6.of_mupd m7⟩
    obtain o7 := writeW32_outside s6.mem (State.addr P.B) (d := arr P.W (mBase + 27) + 4 * (P.W - 1)) (s6.gpr .r1)
      (by omega_arith)
    rw [← m7.mem] at o7
    obtain n7 : num s7.mem P.B P.W (mBase + 27) =
        A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * (V σ sLo + 2 ^ 32 * V σ sHi) := by
      change val32 _ _ _ _ = _
      rw [m7.mem, val32_write_any _ _ _ (show P.W - 1 < P.W by omega_arith) (by omega_arith), u6.gpr,
        ofNat_toNat_lt hh]
      obtain e6 : val32 s6.mem (State.addr P.B) (arr P.W (mBase + 27)) P.W =
          A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo := by rw [u6.mem]; exact n5
      rw [e6]
      obtain p1 : 2 ^ (32 * (P.W - 1)) = 2 ^ (32 * (P.W - 2)) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1 <;> omega_arith
      obtain p2 : 2 ^ (32 * (P.W - 1 + 1)) = 2 ^ (32 * (P.W - 2)) * 2 ^ 32 * 2 ^ 32 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1 <;> omega_arith
      obtain lt1 : A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo < 2 ^ (32 * (P.W - 1)) := by
        rw [p1]
        have : 2 ^ (32 * (P.W - 2)) * V σ sLo + 2 ^ (32 * (P.W - 2)) ≤ 2 ^ (32 * (P.W - 2)) * 2 ^ 32 := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
        omega_arith
      rw [Nat.mod_eq_of_lt lt1, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt1 (Nat.pow_le_pow_right (by decide)
        (by omega_arith))), p1, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    obtain h7 := h6.write1 (o := mBase + 27) (ds := []) (Keep.of_arr (d := 4 * (P.W - 1)) o7 (by omega_arith) (by simp))
      (by decide) (by simp) m7.sp m7.rd m7.wr n7 (by simp)
    refine h7.mono (fun j hj' => ⟨?_, ?_⟩) fun d hd => ⟨hd, rfl⟩
    · simp only [List.mem_cons] at hj' ⊢; rcases hj' with h' | h' <;> simp [h']
    · dsimp only
      by_cases e' : j = mBase + 27
      · subst e'; rw [upd_self, upd_self]
      · rw [upd_ne _ _ e', upd_ne _ _ e', upd_ne _ _ e']

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! # A candidate on ARMv7: the round's exponent (`expSetup_vp`)

From `S3`: the exponent of 2 in `c − 1`, `t`, by the halvings; `E = c / 2^σ`
(the round's `exponent c`) into the key array `mBase + 27`, followed by the
word `2^(t mod 64)` (`EX`): the stage `SX`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- The exponent of 2 in `c − 1`. -/
def tv (P : CP) (σ : State) : Nat := (Spec.Rsa.splitTwos (cv P σ - 1)).1

/-- The round's exponent, followed by the word `2^(t mod 64)`. -/
def EX (P : CP) (σ : State) : Nat :=
  Proof.MillerRabin.Round.exponent (cv P σ) + 2 ^ (32 * (P.W - 2)) * 2 ^ (tv P σ % 64)

def AX (P : CP) (σ : State) : Nat → Nat := upd (A3 P σ) (mBase + 27) (EX P σ)
abbrev LX : List Nat := [mBase + 27, aCm1, aTwo, aOne, aC]

/-- After the exponent. -/
abbrev SX (P : CP) (E : State → Prop) : State → State → Prop := St P E (AX P) LX (V3 P) [sUsed]

section
variable {P : CP}

theorem tv_eq {σ : State} (pre : In P σ) : (hv P σ (8 * P.L)).2 = tv P σ := by
  rw [hv_done σ pre]; rfl

theorem tv_lt {σ : State} (pre : In P σ) : tv P σ < 2 ^ 32 := by
  rw [← tv_eq pre]; have := hv_le (P := P) σ (8 * P.L); have := pre.k2; omega_arith

theorem exp_eq {σ : State} (pre : In P σ) :
    hIf (hIf (hIf (cv P σ / 2) (b2n (decide (tv P σ % 4 ≠ 1)))) (b2n (decide (tv P σ % 4 = 3 ∨ tv P σ % 4 = 0))))
      (b2n (decide (tv P σ % 4 = 0))) = Proof.MillerRabin.Round.exponent (cv P σ) := by
  rw [shift_div]
  unfold Proof.MillerRabin.Round.exponent Proof.MillerRabin.Round.shift
  have hodd := (cv_shape (σ := σ) pre).1
  rw [odd_div hodd (by dsimp only; split <;> omega_arith)]
  rfl

theorem exponent_le (c : Nat) : Proof.MillerRabin.Round.exponent c ≤ c := by
  unfold Proof.MillerRabin.Round.exponent
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)

theorem expSetup_vp {E : State → Prop} (hE : ∀ σ, E σ → In P σ) :
    VP (S3 P E) (seqs expSetup) (SX P E) := by
  have e0 : expSetup = [halving, .block (sigMasks ++ powWord), copy aEx aC, .block [.mov .r11 (.imm 0)],
      half aEx] ++ (halfIf sS1 ++ (halfIf sS2 ++ (halfIf sS3 ++ [copy (mBase + 27) aEx, .block expTop]))) := rfl
  rw [e0]
  have sgb : ∀ t : Nat, (sg (BitVec.ofNat 32 t)).1.toNat ≤ 1 ∧ (sg (BitVec.ofNat 32 t)).2.1.toNat ≤ 1 ∧
      (sg (BitVec.ofNat 32 t)).2.2.toNat ≤ 1 := fun t => by
    obtain ⟨a, b, c⟩ := sg_val t
    rw [a, b, c]; exact ⟨VG.Proof.Rsa.b2n_le _, VG.Proof.Rsa.b2n_le _, VG.Proof.Rsa.b2n_le _⟩
  have p0 := VP.seq (halving_vp hE) (VP.seq (St.psigPow (A := AH P (8 * P.L)) (L := LH)
    (V := VH P (8 * P.L)) (LS := LSH) sigPow_taint (by simp) fun σ e => by
      simp (config := {decide := true}) only [VH, upd, ↓reduceIte]
      rw [tv_eq (hE σ e)]; exact tv_lt (hE σ e))
    (VP.seq (St.pcopy copyEx_taint (by decide) (by simp) (by decide))
      (VP.seq (St.pmov11 mov11_taint) (St.phalf halfEx_taint (by simp)))))
  have p1 := VP.seqs_app (a := [halving, .block (sigMasks ++ powWord), copy aEx aC, .block [.mov .r11 (.imm 0)],
    half aEx]) (by simp) (by simp [halfIf]) p0 (St.phalfIf selS1_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).1)
  have p2 := VP.seqs_app (by simp) (by simp [halfIf]) p1 (St.phalfIf selS2_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).2.1)
  have p3 := VP.seqs_app (by simp) (by simp [halfIf]) p2 (St.phalfIf selS3_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).2.2)
  have p4 := VP.seqs_app (b := [copy (mBase + 27) aEx, .block expTop]) (by simp) (by simp) p3
    (VP.seq (St.pcopy copyE27_taint (by decide) (by simp) (by decide))
      (St.pexpTop expTop_taint (by simp) (by simp) (by simp) fun σ e pre => ⟨?_, ?_, ?_⟩))
  · simp only [List.append_assoc] at p4
    refine p4.mono (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun j hj => ⟨by mem_sub, ?_⟩
    · have pre := hE σ h.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · simp (config := {decide := true}) only [upd, ↓reduceIte, AH, A3, A0, VSg, VH, AX, EX]
        rw [(sg_val _).1, (sg_val _).2.1, (sg_val _).2.2, tv_eq pre, exp_eq pre, pw_val]
      all_goals simp (config := {decide := true}) only [upd, ↓reduceIte, AH, AX]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      simp (config := {decide := true}) only [upd, ↓reduceIte, VSg, VH]
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH, A3, A0, VSg, VH]
    rw [(sg_val _).1, (sg_val _).2.1, (sg_val _).2.2, tv_eq pre, exp_eq pre]
    have := exponent_le (cv P σ)
    have := (cv_shape (σ := σ) pre).2.2
    have p : 2 ^ (8 * P.L) = 2 ^ (32 * (P.W - 2)) := by have := pre.W_eq; have := pre.L_eq; congr 1; omega_arith
    omega
  · simp (config := {decide := true}) only [upd, ↓reduceIte, VSg]; exact BitVec.isLt _
  · simp (config := {decide := true}) only [upd, ↓reduceIte, VSg]; exact BitVec.isLt _

end

end VG.Proof.RsaKeyGen.Arm.Cand
