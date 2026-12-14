module

public import VerifiedGarbage.Proof.Weierstrass.X86.Pow
import VerifiedGarbage.Proof.Weierstrass.X86.ScalarPower
import VerifiedGarbage.Proof.Weierstrass.X86.P256Power
import VerifiedGarbage.Proof.Ecdsa.X86.CallWs
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed
import VerifiedGarbage.Proof.Weierstrass.X86.Fprog

/-! ### `Ecdsa.X86.InvLays`, which this module and modules that import it used -/

section

/-! # Working space for P-256 divstep inversion -/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86 VG.Impl.Ecdsa.X86
  VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass.X86.Inv
variable {c : Cfg}

/-- What the powers and the inversions write: their slots, the copy of the
modulus their shared function reads (`invMod`), the inversions' table at
`invAt` and the arguments of their shared function past it (420 bytes after
the slots), and `wkW`. -/
abbrev pwW (c : Cfg) (l : List Nat := [ACC, PT, TMP]) : List (Nat × Nat) :=
  slW c l ++ (invMod, 32) :: (c.sl 45, 420) :: wkW c

theorem invAt_eq (c : Cfg) : invAt c.n = c.sl 45 := rfl

/-- The inversions' table is below the field arithmetic's own working space,
for `n = 4` (where the code inverts by divsteps). -/
theorem inv_below_wk (c : Cfg) (h4 : c.n = 4) : c.sl 45 + 420 ≤ c.wk := by
  rw [sl_eq, wk_eq, h4]; decide

theorem apart_pwW {l : List Nat} {i : Nat} (hi : i < 45) (hl : i ∉ l) (hn : c.n < 10 := by n10) :
    ∀ w ∈ pwW c l, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact apart_slW hl w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (by simp only [invMod, sl_eq]; omega_using [])
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl (sl_lt c hi)
  · exact (apart_wk hi) w hw

theorem fixedOk_pwW {l : List Nat} (hl : ∀ i ∈ l, i = TMP ∨ 12 ≤ i := by decide) (hn : c.n < 10 := by n10) :
    FixedOk c (pwW c l) := by
  refine (fixedOk_slW hl).append ?_
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl (Or.inr rfl)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (by decide)))
  · exact (fixedOk_wk) w hw

theorem tbl_apart_pwW {l : List Nat} {j t : Nat} (hj : j < 3) (ht : t < 64 * c.n) (hl : ∀ i ∈ l, i < 45 := by decide)
    (hn : c.n < 10 := by n10) :
    ∀ w ∈ pwW c l, bitsAt c.n j + t + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n j + t := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (tbl_apart_slW hl j t) w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (by simp only [invMod, bitsAt]; omega_using [])
  rcases List.mem_cons.mp hw with rfl | hw
  · refine Or.inr ?_
    have := wk_below_bits c j
    have : 8 * c.n * 45 ≤ 8 * 9 * 45 := Nat.mul_le_mul_right _ (by omega_using [hn])
    simp only [sl_eq, wk_eq] at *
    omega_arith
  · exact (tbl_apart_wk hj ht) w hw

theorem flag_unch_pwW {l : List Nat} {base : Addr} {m m' : Mem} (hu : Unch base (pwW c l) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 32) (hl : FLAG ∉ l := by decide) :
    m'.readW (off base (c.sl FLAG)) 32 = m.readW (off base (c.sl FLAG)) 32 := by
  have hF := sl_le c h7 (i := FLAG) (by decide)
  refine Unch.readW32 hu (fun w hw => ?_) (by omega_using [hn, hF])
  rcases apart_pwW (c := c) (i := FLAG) (by decide) hl h7 w hw with h | h
  · exact Or.inl (by omega_using [h0, h])
  · exact Or.inr h

theorem invLay_of' (hc : CfgOk c) (h4 : c.n = 4) {M : Mod} {F : Impl.Weierstrass.Mont.Modulus} (hMn : M.n = c.n)
    {jm : Nat} (hmo : M.mo = c.sl jm) (hjm : jm = MP ∨ jm = MN) (htmp : M.tmp = c.sl TMP)
    {base : Nat} (hb : base = RZ ∨ base = KM) (m : Nat) :
    InvLay (InvCfg.ofMod M F (c.sl ACC) (c.sl base) (invAt c.n) invMod m) size := by
  have hjm45 : jm < 45 := by rcases hjm with rfl | rfl <;> decide
  have hb45 : base < 45 := by rcases hb with rfl | rfl <;> decide
  have hinv := inv_below_wk c h4
  have hwk : c.wk = Mont.own 4 := by simp only [Cfg.wk, h4]
  have hjT : jm ≠ TMP := by rcases hjm with rfl | rfl <;> decide
  have modTmp := sl_apart c hjT
  have outTmp := sl_apart c (show ACC ≠ TMP by decide)
  have lt45 : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ c.sl 45 := fun hi => sl_lt c hi
  simp only [h4] at modTmp outTmp lt45
  constructor
  · exact ⟨hMn.trans h4, by simp only [InvCfg.ofMod, invAt_eq]; have := wk_own c (by omega_using [h4]); show _ ≤ 8192; omega_using [hinv, this],
      by simpa only [InvCfg.ofMod, hmo, h4] using sl_le c hc.n10 hjm45,
      by simpa only [InvCfg.ofMod, htmp, h4] using sl_le c hc.n10 (i := TMP) (by decide),
      Or.inr (by simpa only [InvCfg.ofMod, hmo, invAt_eq] using lt45 hjm45),
      Or.inr (by simpa only [InvCfg.ofMod, htmp, invAt_eq] using lt45 (i := TMP) (by decide)),
      by simpa only [InvCfg.ofMod, hmo, htmp] using modTmp,
      by simp only [InvCfg.ofMod, invAt_eq]; have := wk_own c (by omega_using [h4]); show _ ≤ 8192; omega_using [hinv, this],
      Or.inr (by simpa only [InvCfg.ofMod, htmp, invAt_eq] using lt45 (i := TMP) (by decide))⟩
  · simpa only [InvCfg.ofMod, h4] using sl_le c hc.n10 hb45
  · exact Or.inl (by simpa only [InvCfg.ofMod, invAt_eq] using lt45 hb45)
  · simpa only [InvCfg.ofMod, h4] using sl_le c hc.n10 (i := ACC) (by decide)
  · simpa only [InvCfg.ofMod, htmp] using outTmp
  · rfl
  · simp only [InvCfg.ofMod, invAt_eq, ← hwk]; omega_using [hinv]
  · simp only [InvCfg.ofMod, ← hwk]
    have := lt45 (i := ACC) (by decide)
    omega_using [hinv, this]
  · simp only [InvCfg.ofMod, invAt_eq, ← hwk]; omega_using [hinv]
  · simpa only [InvCfg.ofMod, hmo, invAt_eq] using lt45 hjm45
  · simpa only [InvCfg.ofMod, htmp, invAt_eq] using lt45 (i := TMP) (by decide)
  · simpa only [InvCfg.ofMod, invAt_eq] using lt45 hb45
  · simpa only [InvCfg.ofMod, invAt_eq] using lt45 (i := ACC) (by decide)

/-- The layout of an inversion and of its shared function, which reads the
modulus at `invMod`, below the slots. -/
theorem invLay_of (hc : CfgOk c) (h4 : c.n = 4) {M : Mod} {F : Impl.Weierstrass.Mont.Modulus} (hMn : M.n = c.n)
    {jm : Nat} (hmo : M.mo = c.sl jm) (hjm : jm = MP ∨ jm = MN) (htmp : M.tmp = c.sl TMP)
    {base : Nat} (hb : base = RZ ∨ base = KM) (m : Nat) :
    InvLayS (InvCfg.ofMod M F (c.sl ACC) (c.sl base) (invAt c.n) invMod m) size := by
  have hinv := inv_below_wk c h4
  have hwk : c.wk = Mont.own 4 := by simp only [Cfg.wk, h4]
  refine ⟨invLay_of' hc h4 hMn hmo hjm htmp hb m, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [InvCfg.ofMod, invMod, hmo, htmp, sl_eq, invAt_eq, ← hwk] at hinv ⊢ <;> omega_arith

end VG.Proof.Ecdsa.X86

end

end

/-! # Field and scalar inversion through the shared divstep backend -/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Ecdsa.X86
  VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass.X86.Inv
variable {c : Cfg}

theorem invW_pwW {M : Mod} {F : Impl.Weierstrass.Mont.Modulus} (h4 : c.n = 4) (htmp : M.tmp = c.sl TMP)
    {base m : Nat} :
    ∀ w ∈ invW (InvCfg.ofMod M F (c.sl ACC) (c.sl base) (invAt c.n) invMod m),
      ∃ w' ∈ pwW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  intro w hw
  simp only [invW, InvCfg.ofMod, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(invMod, 32), by simp, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨(c.sl 45, 420), by simp, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨(c.sl ACC, 8 * c.n), by simp, Nat.le_refl _, by simp only [h4]; omega_using []⟩
  · exact ⟨(c.sl TMP, 8 * c.n), by simp, by simp only [htmp]; exact Nat.le_refl _, by simp only [htmp, h4]; omega_using []⟩
  · exact ⟨(c.wk, 64 * c.n), by simp [wkW], by simp only [Cfg.wk, h4]; exact Nat.le_refl _,
      by simp only [Cfg.wk, h4]; omega_using []⟩
  · exact ⟨Mont.outW, by simp [wkW], Nat.le_refl _, Nat.le_refl _⟩

theorem powW_pwW {P : PowCfg} (h : powWx P c.wk = slW c [ACC, PT, TMP] ++ wkW c) :
    ∀ w ∈ powWx P c.wk, ∃ w' ∈ pwW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  intro w hw
  rw [h] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)), Nat.le_refl _,
      Nat.le_refl _⟩

/-- The inversion, its calls of the shared function among it, from 24 bytes
of stack below `esp` apart from the writable regions. -/
theorem invCall_ok {p : Nat} [NeZero p] (sound : InvSound p) {P : InvCfg} {name : String}
    (L : InvLayS P size) (hp : 2 < p) (hR : UnitMod p (2 ^ 256))
    {base : Addr} {s : State} {dd e : Nat} (hs : Scr s base size dd)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + e)) r)
    (hsp24 : 24 + e ≤ (s.gpr .esp).toNat) (hsp : NoSp (P.inv name))
    (hM : ModOkW P.M size p s.mem base) (hB : val32 s.mem base P.base 8 < p) (ok : InvOk P p)
    (hd : Mont.mulDepth P.F ≤ dd) :
    WP isa (P.inv name) s fun z => Keeps powClob s z ∧
      Unch base (invW P) s.mem z.mem ∧ val32 z.mem base P.out 8 < p ∧
      toM p (2 ^ 256) (val32 z.mem base P.out 8) =
        toM p (2 ^ 256) (val32 s.mem base P.base 8) ^ (p - 2) :=
  sound L hp hR (hs.mono hd) hst hsp24 hsp hM hB ok

/-- A call of a Montgomery function uses 20 bytes of stack beyond its body's. -/
theorem stackUse_callOp (f : String) (body : Prog isa) (o a b : Nat) :
    stackUse (Mont.callOp f body o a b) = stackUse body + 20 := by
  simp only [Mont.callOp, stackUse, frameBytes, List.length_cons, List.length_nil, Nat.zero_max, Nat.add_assoc]

/-- The field's powers use the stack of their multiplication's calls. -/
theorem powField_stackUse (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (m : Nat) :
    stackUse (powField P F m) ≤ stackUse (Mont.mulFn F.k F.m) + 20 := by
  obtain hop : ∀ op, stackUse (powerOpOf P F (Mont.mulFn F.k F.m) op) ≤ stackUse (Mont.mulFn F.k F.m) + 20 := by
    intro op
    cases op with
    | save => simp only [powerOpOf, stackUse]; exact Nat.zero_le _
    | squares n =>
      cases n with
      | zero => simp only [powerOpOf, squareRunOf, stackUse]; exact Nat.zero_le _
      | succ n =>
        simp only [powerOpOf, squareRunOf, stackUse, stackUse_callOp, Nat.max_le]; omega_arith
    | mulBase => simp only [powerOpOf, stackUse_callOp, Nat.le_refl]
    | mulSaved => simp only [powerOpOf, stackUse_callOp, Nat.le_refl]
  obtain hch : ∀ ops, stackUse (powerChainOf P F (Mont.mulFn F.k F.m) ops) ≤
      stackUse (Mont.mulFn F.k F.m) + 20 := by
    intro ops
    induction ops with
    | nil => simp only [powerChainOf, stackUse]; exact Nat.zero_le _
    | cons op ops ih => simp only [powerChainOf, stackUse, Nat.max_le]; exact ⟨hop op, ih⟩
  unfold powField
  split
  · simp only [p256Power, powerChain, stackUse, Nat.max_le]; exact ⟨Nat.zero_le _, hch p256PowerOps⟩
  · split
    · simp only [chainPower, powerChain, stackUse, Nat.max_le]; exact ⟨Nat.zero_le _, hch p521PowerOps⟩
    · simp only [pow, powBody, Mont.mulCall, stackUse, stackUse_callOp, Nat.max_le]; omega_arith

theorem readsP_of (h : ¬(c.n = 4 ∧ c.divsteps = true)) (h₁ : c.C.p ≠ p256Prime)
    (h₂ : c.C.p ≠ Impl.Weierstrass.X86.Mont.p521Prime) : c.readsP = true := by
  simp only [Cfg.readsP, h, h₁, h₂, decide_false, Bool.not_false, Bool.and_self]

theorem pPow_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) (hsp : NoSp c.pPow)
    (hM : ModOkW c.MP' size c.C.p s.mem base) (hB : wordsVal s.mem base (c.sl RZ) c.n < c.C.p)
    (hO : wordsVal s.mem base (c.sl ONEP) c.n = 2 ^ (64 * c.n) % c.C.p)
    (hbits : c.readsP = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 1 + t)) = if (c.C.p - 2).testBit t then 1 else 0)
    (he : c.C.p - 2 < 2 ^ (64 * c.n)) :
    WP isa c.pPow s fun z => Keeps powClob s z ∧ Unch base (pwW c) s.mem z.mem ∧
      wordsVal z.mem base (c.sl ACC) c.n < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (wordsVal z.mem base (c.sl ACC) c.n) =
        toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base (c.sl RZ) c.n) ^ (c.C.p - 2) := by
  have hR := unitMod_pow_two hc.p_odd (64 * c.n)
  unfold Cfg.pPow
  split
  · rename_i hfast
    have h4 := hfast.1
    obtain ⟨sound, ok⟩ := hc.inv_p hfast
    have H := invCall_ok (name := "vg_inv256_mod_p") sound (invLay_of hc h4 (M := c.MP') rfl (jm := MP) rfl (Or.inl rfl) rfl
      (base := RZ) (Or.inl rfl) c.C.p) (by have := hc.p_ge; omega_using [this])
      (by simpa only [h4] using hR) hs hst hsp24 (by
        intro i hi
        apply hsp i
        rw [Cfg.pPow, ite_eq_left hfast]
        exact hi) hM (by simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using hB) ok (Nat.le_refl _)
    refine WP.mono H fun z ⟨K, U, lt, v⟩ => ⟨K.mono (by decide), Unch.cover U (invW_pwW h4 rfl), ?_, ?_⟩
    · simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using lt
    · simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using v
  · rename_i hslow
    split
    · -- `vg_<curve>_inv_mod_p`: the power, called.
      rename_i hcall
      obtain hspB : SpOk (powField c.powP c.SP c.C.p) (20 + c.dep) := by
        refine ⟨fun i hi => hsp i (by rw [Cfg.pPow, ite_eq_right hslow, ite_eq_left hcall]; exact hi), ?_⟩
        have h := powField_stackUse c.powP c.SP c.C.p
        rw [Mont.stackUse_mulFn hc.fp.2.2] at h
        show _ ≤ 20 + Mont.mulDepth c.SP
        omega_using [h]
      obtain ⟨hsE, -, -, U₀, -, -⟩ := callEntry_ws hs hst hsp24
      obtain hn := hs.nowrap
      have hsz : size = 8192 := rfl
      obtain ap : ∀ {i}, i < 45 → ∀ w ∈ [Mont.outW], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
        fun hi w hw => by rw [List.mem_singleton.mp hw]; exact Or.inl (by have := sl_le c hc.n10 hi; omega_arith)
      obtain sv0 : ∀ {i}, i < 45 → wordsVal s.callEntry.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n :=
        fun hi => U₀.wordsVal (ap hi) (by have := sl_le c hc.n10 hi; omega_arith)
      obtain bt0 : ∀ t < 64 * c.n, s.callEntry.mem (off base (bitsAt c.n 1 + t)) = s.mem (off base (bitsAt c.n 1 + t)) :=
        fun t ht => U₀.byte (fun w hw => by
          rw [List.mem_singleton.mp hw]
          exact Or.inl (show bitsAt c.n 1 + t + 1 ≤ 8192 by have := bitsAt_le c hc.n10 (j := 1) (by decide); omega_arith))
          (by have := bitsAt_le c hc.n10 (j := 1) (by decide); omega_arith)
      obtain hM' : ModOkW c.MP' size c.C.p s.callEntry.mem base := hM.unch U₀ (fun w hw => by
        rw [List.mem_singleton.mp hw]; exact Or.inl (by have := hM.mo; omega_arith)) (by omega_arith)
      refine WP.mono (WP.callWs hs hst hsp24 hspB (Q := fun z => Unch base (pwW c) s.mem z.mem ∧
        wordsVal z.mem base (c.sl ACC) c.n < c.C.p ∧
        toM c.C.p (2 ^ (64 * c.n)) (wordsVal z.mem base (c.sl ACC) c.n) =
          toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base (c.sl RZ) c.n) ^ (c.C.p - 2))
        (WP.mono (powField_ok (P := c.powP) (powLayP hc) (powWkP hc) hR hsE hM'
          (by simp only [Cfg.powP, Cfg.MP']; rw [sv0 (by decide)]; exact hB)
          (by simp only [Cfg.powP, Cfg.MP']; rw [sv0 (by decide)]; exact hO)
          (fun h₁ h₂ t ht => by simp only [Cfg.powP] at ht ⊢; rw [bt0 t ht]; exact hbits (readsP_of hslow h₁ h₂) t ht) he)
          fun u ⟨K, U, lt, v⟩ => ⟨K, ?_, lt, ?_⟩)) fun z ⟨K, q⟩ => ⟨K, q⟩
      · exact Unch.cover (U₀.trans U) fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · rw [List.mem_singleton.mp hw]
            exact ⟨Mont.outW, by simp [pwW, wkW], Nat.le_refl _, Nat.le_refl _⟩
          · exact powW_pwW (powWxP_eq c) w hw
      · simp only [Cfg.powP, Cfg.MP'] at v; rw [sv0 (by decide)] at v; exact v
    · exact WP.mono (powField_ok (P := c.powP) (powLayP hc) (powWkP hc) hR hs hM hB hO
        (fun h₁ h₂ => hbits (readsP_of hslow h₁ h₂)) he)
        fun z ⟨K, U, lt, v⟩ => ⟨K.mono (by decide), Unch.cover U (powW_pwW (powWxP_eq c)), lt, v⟩

theorem nPow_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) (hsp : NoSp c.nPow)
    (hM : ModOkW c.MN' size c.C.n s.mem base) (hB : wordsVal s.mem base (c.sl KM) c.n < c.C.n)
    (hO : wordsVal s.mem base (c.sl ONEN) c.n = 2 ^ (64 * c.n) % c.C.n)
    (hbits : c.readsN = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 2 + t)) = if (c.C.n - 2).testBit t then 1 else 0)
    (he : c.C.n - 2 < 2 ^ (64 * c.n)) :
    WP isa c.nPow s fun z => Keeps powClob s z ∧ Unch base (pwW c) s.mem z.mem ∧
      wordsVal z.mem base (c.sl ACC) c.n < c.C.n ∧
      toM c.C.n (2 ^ (64 * c.n)) (wordsVal z.mem base (c.sl ACC) c.n) =
        toM c.C.n (2 ^ (64 * c.n)) (wordsVal s.mem base (c.sl KM) c.n) ^ (c.C.n - 2) := by
  have hR := unitMod_pow_two hc.n_odd (64 * c.n)
  unfold Cfg.nPow
  split
  · rename_i hfast
    have h4 := hfast.1
    obtain ⟨sound, ok⟩ := hc.inv_n hfast
    have H := invCall_ok (name := "vg_inv256_mod_n") sound (invLay_of hc h4 (M := c.MN') rfl (jm := MN) rfl (Or.inr rfl) rfl
      (base := KM) (Or.inr rfl) c.C.n) (by have := hc.n_ge; omega_using [this])
      (by simpa only [h4] using hR) hs hst hsp24 (by
        intro i hi
        apply hsp i
        rw [Cfg.nPow, ite_eq_left hfast]
        exact hi) hM (by simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using hB) ok hc.depN
    refine WP.mono H fun z ⟨K, U, lt, v⟩ => ⟨K.mono (by decide), Unch.cover U (invW_pwW h4 rfl), ?_, ?_⟩
    · simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using lt
    · simpa only [h4, wordsVal_eq_val32, InvCfg.ofMod] using v
  · rename_i hslow
    exact WP.mono (powScalar_ok (P := c.powN) (powLayN hc) (powWkN hc) hR (hs.mono hc.depN) hM hB hO
      (hbits (by simp only [Cfg.readsN, hslow, decide_false, Bool.not_false])) he)
      fun z ⟨K, U, lt, v⟩ => ⟨K.mono (by decide), Unch.cover U (powW_pwW (powWxN_eq c)), lt, v⟩

end VG.Proof.Ecdsa.X86
