module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombW
public import VerifiedGarbage.Proof.Ecdsa.Arm.HComb
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombAI
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on 32-bit ARM, for wide curves

`Cfg.hPrepW` (`Impl/Ecdsa/Arm/HCombW.lean`) leaves the bits of `B = k + c₀`
in the windows' table (`hPrepW_ok`); `Cfg.hGenW`, the comb with the
addition inlined after it, meets `GeneratorPost` for `[k]G` (`hGenW_ok`),
by `combHI_ok` and `hamb_final_mod`.
-/

-- separate module: only the generators of the curves of more than 6 words use it.

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Mont.Arm (wb setConst)
open VG.Impl.Weierstrass.Arm (sel bits TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.X25519.Arm (Rest)

variable {c : Cfg}

/-- What `Cfg.hPrepW` writes: `DX` and `ACC`, `n + 1` words each, and the
bits of `B` in the windows' table. -/
abbrev hPrepWW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * (c.n + 1)), (c.sl ACC, 8 * (c.n + 1)), (c.hbW, 64 * (c.n + 1))]

/-- `hPrepWW` slot by slot: two from `DX`, two from `ACC`, and the bits. -/
abbrev hPrepWWf (c : Cfg) : List (Nat × Nat) :=
  (List.range 2).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n)) ++
    (List.range 2).map (fun i => (c.sl ACC + 8 * c.n * i, 8 * c.n)) ++ [(c.hbW, 64 * (c.n + 1))]

theorem unch_hPrepWWf (hn1 : 1 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepWW c) m m') :
    Unch base (hPrepWWf c) m m' := by
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 2) :: [(c.sl ACC, 8 * c.n * 2), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn1]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn1]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  exact unch_runs (V := (List.range 2).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2

/-- `hPrepWW` by slots, but of `PT` only its first word, which `B` reaches. -/
abbrev hPrepWWg (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * c.n), (c.sl DX + 8 * c.n, 8 * c.n), (c.sl ACC, 8 * c.n), (c.sl ACC + 8 * c.n, 8),
    (c.hbW, 64 * (c.n + 1))]

theorem unch_hPrepWWg (hn1 : 1 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepWW c) m m') :
    Unch base (hPrepWWg c) m m' := fun x hx => h x fun w hw => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · obtain a := hx _ List.mem_cons_self
    obtain b := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only at a b ⊢; omega_using [a, b, hn1]
  · obtain a := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain b := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    dsimp only at a b ⊢; omega_using [a, b]
  · exact hx _ (by simp)

/-- `Cfg.hPrepW`: the bits of `B = k + c₀` in the windows' table. -/
theorem hPrepW_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Scr s base size)
    (hf : Far s base 8192) {N src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hk : sv c base s src = k) (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1))) (hB : k + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepW N src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k + c.hC0 N).testBit q then 1 else 0) ∧
      Rest [.r4, .r5, .r6, .r7, .r11] s t ∧ Unch base (hPrepWW c) s.mem t.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain eW : c.hbW = 4096 + 64 * c.n * 3 := bitsAt_eq c 3
  obtain hPT : PT = 30 := rfl
  obtain hs1 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hPT])
  obtain hs2 : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  obtain hsz : size = 4096 := rfl
  obtain en : ∀ n < 10, encodable (BitVec.ofNat 32 (8 * (n + 1))) = true := by decide
  unfold Cfg.hPrepW
  refine WP.seq (WP.mono (hSum_ok hc hs (a := src) (by omega_using [eS, hs2, hsz, h7])
    (by omega_using [eDX, eS, hs1, hn2]) (.inr (by omega_using [eACC, eS, hs1, hn2])) hk hc0 hB)
    fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (hs.of_rest ku (by decide)) (hf.of_rest ku) (n := c.n + 1) (src := c.sl ACC)
    (dst := c.hbW) (by omega_using []) (by omega_using [eACC, hsz, h7]) (by omega_using [eW, h7])
    (by omega_using [eW, h7]) (by omega_using [eW]) (.inl (by omega_using [eW, eACC, h7])) (en _ h7))
    fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by simp)).trans (kt.mono (by simp))
  · refine (ou.trans ot.unch).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl | rfl <;> simp

section
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombHI Spec.Weierstrass

/-- `[k]G` by `Cfg.hGenW`: the bits of `B = k + c₀` in the windows' table,
then Hamburg's comb of `K` with the addition inlined, which leaves
`[2 B + 1 - 2^N]P = [k]G` in `R` (`hamb_final_mod`). -/
theorem hGenW_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC))
    (hC : Law c.C)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWWf c ++ [(c.sl ACC, 8 * c.n)], ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenW K st src) s (GeneratorPost c base k s) := by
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
  unfold Cfg.hGenW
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
  have hd4 : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩ :=
    hd.sub_right (Region.sub_prefix (by decide))
  refine WP.mono (combHI_ok K h hC hsu hfu (by rw [hL]; exact modP_of hc Fu.mp) htu (by rw [syu]; exact sym) hd4
    (by rw [hz, hL]; exact Fu.zero) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap)
    (by rw [hL]; exact Fu.b3p) (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, mt, lt, rep⟩ => ?_
  obtain U1 : Unch base (VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c) s.mem u.mem :=
    (unch_hPrepWWf (by omega_using [hn2]) ou).cover fun w hw => hcover w (List.mem_append_left _ hw)
  obtain U2 : Unch base (VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c) u.mem t.mem := by
    rw [hL] at ut
    refine ut.cover fun w hw => ?_
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hcover _ (List.mem_append_right _ (List.mem_singleton_self _))
    · exact ⟨w, List.mem_append_left _ (List.mem_append_left _ hw), Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨(ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk,
    (U1.trans U2).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
      Nat.le_refl _⟩,
    by rw [hL] at mt; exact mt, by rw [hL] at lt; exact lt, ?_⟩
  rw [hL, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
  unfold Cfg.hC0 at rep
  rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
    hc.n_odd rfl] at rep
  exact rep


/-- `[k]G` by `Cfg.hGenWB`: `hGenW_ok` by the comb with incomplete additions
and one accumulator in `Cfg.accW` (`combBI_ok`), for a curve `HSafe` holds
of. -/
theorem hGenWB_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC))
    (hC : Law c.C) (hA : VG.Proof.Weierstrass.Arm.TCombAI.AccOk K (c.sl ACC) c.accW)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWWf c ++ [(c.sl ACC, 8 * c.n)] ++ VG.Proof.Weierstrass.Arm.TCombAI.wA K c.accW,
      ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWB K st src) s (GeneratorPost c base k s) := by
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
  unfold Cfg.hGenWB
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
  have hd4 : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩ :=
    hd.sub_right (Region.sub_prefix (by decide))
  refine WP.mono (VG.Proof.Weierstrass.Arm.TCombAI.combBI_ok K h hA hC hS encTop hsu hfu (by rw [hL]; exact modP_of hc Fu.mp) htu (by rw [syu]; exact sym) hd4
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

end

end VG.Proof.Ecdsa.Arm
