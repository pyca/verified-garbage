module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombC
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombW
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombC
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by Hamburg's signed comb with the top combs undoubled, on PPC64LE

`Cfg.hGenC` and `Cfg.hGenWC` (`Impl/Ecdsa/PPC64LE/HCombC.lean`) meet
`GeneratorPost` as `hGenA_ok` and `hGenWA_ok` do, by `combC_ok` and
`combCI_ok` (`Proof/Weierstrass/PPC64LE/TCombC.lean`), from the table with
the top comb's scaled rows.
-/

-- separate module: only the generators of the curves whose comb reads the scaled rows use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenC`: `hGenA_ok`, by the comb with the top combs
undoubled (`combC_ok`), from the table with the scaled rows `S`. -/
theorem hGenC_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st) (hSc : HambS c.C P K.J K.w st S)
    (hJst : K.J + st < 2 ^ 15)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenC K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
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
  unfold Cfg.hGenC
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombC.combC_ok K h hC hS hSc hJst hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenWC`: `hGenWA_ok`, by the comb with the top combs
undoubled (`combCI_ok`), from the table with the scaled rows `S`. -/
theorem hGenWC_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hA : VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk K (c.sl ACC) c.hbW c.accW)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st) (hSc : HambS c.C P K.J K.w st S)
    (hJst : K.J + st < 2 ^ 15)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++
      (c.sl ACC, 8 * c.n) :: VG.Proof.Weierstrass.PPC64LE.TCombAI.lwA K c.accW,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWC K st src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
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
  unfold Cfg.hGenWC
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hw.ws hw.at3 hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombC.combCI_ok K h hA hC hS hSc hJst hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB]) (bm := c.mont c.C.b)
    (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf_W hn4 ou).trans (hKn ▸ ut)).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd rfl] at rep
    exact rep

end VG.Proof.Ecdsa.PPC64LE
