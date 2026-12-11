module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombC
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombW
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombC
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by Hamburg's signed comb with the top combs undoubled, on 32-bit ARM

`hGenA_ok` and `hGenWB_ok` (`Proof/Ecdsa/Arm/HComb.lean`,
`Proof/Ecdsa/Arm/HCombW.lean`) for `Cfg.hGenC` and `Cfg.hGenWC`
(`Impl/Ecdsa/Arm/HCombC.lean`), by `combC_ok` and `combCI_ok`
(`Proof/Weierstrass/Arm/TCombC.lean`), with the table `tbl ++ S` of the
combs' rows and the top comb's scaled rows (`HambS`).
-/

-- separate module: only the generators of the curves whose comb reads the scaled rows use it.

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Weierstrass.Arm (TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH VG.Proof.Weierstrass.Arm.TCombHI Spec.Weierstrass

variable {c : Cfg}

/-- `hGenA_ok` for `Cfg.hGenC`. -/
theorem hGenC_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.Arm.TCombA.HSafe c.C K.J K.w st)
    (hSc : HambS c.C P K.J K.w st S)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    {src k : Nat} {red : Bool} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenC K st red src) s (GeneratorPost c base k s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenC
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (VG.Proof.Weierstrass.Arm.TCombC.combC_ok K h hC hS hSc encTop hsu hfu htu (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW
  refine ⟨(ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk, UW.mono (genW_sub c),
    modP_of hc Ft.mp, by rw [hL] at lt; exact lt, ?_⟩
  rw [hL, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
  unfold Cfg.hC0 at rep
  rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
    hc.n_odd hkk] at rep
  exact rep

/-- `hGenWB_ok` for `Cfg.hGenWC`. -/
theorem hGenWC_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC))
    (hC : Law c.C) (hA : VG.Proof.Weierstrass.Arm.TCombAI.AccOk K (c.sl ACC) c.accW)
    (hS : VG.Proof.Weierstrass.Arm.TCombA.HSafe c.C K.J K.w st)
    (hSc : HambS c.C P K.J K.w st S)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWWf c ++ [(c.sl ACC, 8 * c.n)] ++ VG.Proof.Weierstrass.Arm.TCombAI.wA K c.accW,
      ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWC K st src) s (GeneratorPost c base k s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlenN)))
  have hB : k + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk' : k < 2 ^ (K.w * st * K.J - 1) :=
      Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) (by omega_using [hlenN]))
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain eW : c.hbW = 4096 + 64 * c.n * 3 := bitsAt_eq c 3
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenWC
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hn2 hs hf hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepWW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eACC, e12, eW, h7])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 8192⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 8192) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eACC, eW, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  have hd4 : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 4096⟩ :=
    hd.sub_right (Region.sub_prefix (by decide))
  refine WP.mono (VG.Proof.Weierstrass.Arm.TCombC.combCI_ok K h hA hC hS hSc encTop hsu hfu (by rw [hL]; exact modP_of hc Fu.mp) htu (by rw [syu]; exact sym) hd4
    (by rw [hz, hL]; exact Fu.zero) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap)
    (by rw [hL]; exact Fu.b3p) (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, mt, lt, rep⟩ => ?_
  obtain U1 : Unch base (VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c) s.mem u.mem :=
    (unch_hPrepWWf (by omega_using [hn2]) ou).cover fun w hw =>
      hcover w (List.mem_append_left _ (List.mem_append_left _ hw))
  obtain U2 : Unch base (VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c) u.mem t.mem := by
    rw [hL] at ut
    refine ut.cover fun w hw => ?_
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hcover _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    · rcases List.mem_append.mp hw with hw | hw
      · rw [hL] at hw
        exact ⟨w, List.mem_append_left _ (List.mem_append_left _ hw), Nat.le_refl _, Nat.le_refl _⟩
      · exact hcover _ (List.mem_append_right _ hw)
  refine ⟨(ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk,
    (U1.trans U2).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
      Nat.le_refl _⟩,
    by rw [hL] at mt; exact mt, by rw [hL] at lt; exact lt, ?_⟩
  rw [hL, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
  unfold Cfg.hC0 at rep
  rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
    hc.n_odd rfl] at rep
  exact rep

end VG.Proof.Ecdsa.Arm
