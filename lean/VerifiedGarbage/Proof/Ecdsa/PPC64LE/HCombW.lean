module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HComb
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombAI
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE, for wide curves

`Cfg.hPrepW` (`Impl/Ecdsa/PPC64LE/HCombW.lean`) leaves the bits of
`B = k + c₀` in the fifth table of bits (`hPrepW_ok`); `Cfg.hGenW`, the comb
with the addition inlined after it, meets `GeneratorPost` for `[k]G`
(`hGenW_ok`), by `combHI_ok` and `hamb_final_mod`.
-/

-- separate module: only the generators of the curves of more than 6 words use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

/-- What `Cfg.hPrepW` writes: `DX` and `ACC`, `n + 1` words each, and the
fifth table of bits. -/
abbrev hPrepWW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * (c.n + 1)), (c.sl ACC, 8 * (c.n + 1)), (c.hbW, 64 * (c.n + 1))]

/-- `Cfg.hPrepW`: the bits of `B = k + c₀` in the fifth table of bits. -/
theorem hPrepW_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1))) (hB : k + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepW N src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepWW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain hACC : c.sl ACC + 8 * c.n ≤ 4096 := sl_le c h7 (i := ACC) (by decide)
  unfold Cfg.hPrepW
  refine WP.seq (WP.mono (hSum_ok hc hs h3 hsrc1 hsrc2 hk hc0 hB) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (ku.ws hs) (ku.at h3) (n := c.n + 1) (src := c.sl ACC) (dst := c.hbW) (by omega_arith)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by decide)).trans (kt.mono (by decide))
  · exact (ou.trans ot.unch).cover fun w hw => ⟨w, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (rfl | rfl) | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩

/-- `hPrepWW` slot by slot, as `hPrepWf`, and the fifth table of bits. -/
theorem unch_hPrepWf_W (hn4 : 4 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepWW c) m m') :
    Unch base (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))]) m m' := by
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) ::
      [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  have h3 := unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenW`: the bits of `B = k + c₀` in the fifth table of
bits, then Hamburg's comb of `K` with the addition inlined, which leaves
`[2 B + 1 - 2^N]P = [k]G` in `R` (`hamb_final_mod`). -/
theorem hGenW_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ (c.sl ACC, 8 * c.n) :: ladWx K.L,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenW K st src) s (GeneratorPost c base k (G c.C) s) := by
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
  unfold Cfg.hGenW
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
  refine WP.mono (combHI_ok K h hC hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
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


open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenWA`: `hGenW_ok`, by the comb with incomplete
additions and one Jacobian accumulator in `accW` (`combBI_ok`), for a curve
`HSafe` holds of. -/
theorem hGenWA_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hA : VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk K (c.sl ACC) c.hbW c.accW)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++
      (c.sl ACC, 8 * c.n) :: VG.Proof.Weierstrass.PPC64LE.TCombAI.lwA K c.accW,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWA K st src) s (GeneratorPost c base k (G c.C) s) := by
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
  unfold Cfg.hGenWA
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
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombAI.combBI_ok K h hA hC hS hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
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
