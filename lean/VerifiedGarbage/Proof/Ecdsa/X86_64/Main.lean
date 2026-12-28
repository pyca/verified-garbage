module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.Inv
import VerifiedGarbage.Proof.Ecdsa.Sign
import VerifiedGarbage.Proof.Ecdsa.X86_64.Scalar

/-!
# ECDSA on x86-64: the whole function

`sign_ok`: `Cfg.sign` computes the specification's signature of the hash
with `d` and `k`, for any curve the proof of the code supports (`CfgOk`)
whose group law the proofs support (`Law`), with its comb's tables, if
any, right (`CombTbls`), and restores the callee-saved registers. Four
stages, each a lemma: the setup and the table of `k`'s bits (`stage₁`, in
`Stages.lean`), `[k]G` (`gMulK_ok`) and `Z^(p-2)` (`stage₂`, `pPow_ok`), `x`,
`r`, the checks and `k^(n-2)` (`stage₃`, `nPow_ok`), and `s`, its check and the result
(`stage₄`); `signWith_eq` connects what they compute to the specification.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

variable {c : Cfg}

/-- After `[k]G` and `Z^(p-2)`. -/
structure St₂ (c : Cfg) (hs : Option Nat) (s₀ : State) (base : Addr) (s : State) : Prop
    extends Keep c s₀ base s where
  k : sv c base s K = kv c s₀
  d : sv c base s D = dv c s₀ >>> shAt c hs D
  e : sv c base s E = ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len) >>> shAt c hs E
  flag : word s.mem base (c.sl FLAG) = BitVec.allOnes 64
  rep : 0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c s₀) (G c.C))
  acc_lt : sv c base s ACC < c.C.p
  acc : toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC) = tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rz_lt : sv c base s RZ < c.C.p

/-- The program `P` computes `R = [k]G` for a secret `k` after the setup and
(unless `skip`) the table of its bits, and writes only `W`, which misses what
the later steps read, with the working space writable (`Pre`). -/
structure GMul (c : Cfg) (skip : Bool) (P : Prog isa) (W : List (Nat × Nat)) (N : Nat := 8192) : Prop where
  le : size ≤ N
  fixed : FixedOk c W
  apart : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i
  run : ∀ {hs : Option Nat} {s₀ : State}, Pre c s₀ N → ∀ {s : State}, St₁ c hs s₀ (s₀.gpr .r8) s skip →
    WP isa P s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch (s₀.gpr .r8) W s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem (s₀.gpr .r8) ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem (s₀.gpr .r8) x c.n < c.C.p) ∧
      (0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RX)) (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RY))
        (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RZ)) (mul (kv c s₀) (G c.C)))

theorem apart_gWA4 : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ gWA c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun i hi => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> exact apart_gWA (by decide) (by decide) (by decide)

/-- `P` returns the low 64 bits of `xmm10`, where the setup keeps `out`, as they were. Code that
writes no `xmm10` does (`GMul.keepsOut`); code that does may keep them elsewhere meanwhile. -/
def KeepsOut (c : Cfg) (skip : Bool) (P : Prog isa) (N : Nat := 8192) : Prop :=
  ∀ {hs : Option Nat} {s₀ : State}, Pre c s₀ N → ∀ {s : State}, St₁ c hs s₀ (s₀.gpr .r8) s skip →
    WP isa P s fun s' => (s'.xmm .xmm10).extractLsb' 0 64 = (s.xmm .xmm10).extractLsb' 0 64

theorem GMul.keepsOut {skip : Bool} {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c skip P W N)
    (hx : keepsXCode .xmm10 P = true) : KeepsOut c skip P N :=
  fun {_ _} hp {_} hS => WP.mono (WP.xKeep hx (hP.run hp hS)) fun _ ⟨_, e⟩ => by rw [e]

/-- Two postconditions of the same code, which runs one way. -/
theorem WP.and_det {P : Prog isa} {s : State} {Q₁ Q₂ : State → Prop} (h₁ : WP isa P s Q₁) (h₂ : WP isa P s Q₂) :
    WP isa P s fun s' => Q₁ s' ∧ Q₂ s' :=
  let ⟨t, s', e, q⟩ := h₁
  let ⟨_, _, e', q'⟩ := h₂
  ⟨t, s', e, q, by rw [(Exec.det e e').2]; exact q'⟩

/-- `gMulKCI_ok`, as a `GMul`. -/
theorem gMulKCI_gMul (hc : BaseCfgOk c) (hmb : MulBaseOkI c) (hC : Law c.C) (hT : CombTbls c) {N : Nat} (hN : size ≤ N := by decide) :
    GMul c c.callsMul (gMulKCI c) (gWA c) N :=
  ⟨hN, fixedOk_gWA, apart_gWA4, fun hp _ hS =>
    WP.mono (gMulKCI_ok hc hmb hC hT hp hS hN) fun _ ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun _ => R'⟩⟩

/-- `[k]G`, then `Z^(p-2)`. -/
theorem stage₂ (hc : BaseCfgOk c) {skip : Bool} {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c skip P W N)
    (hPx : KeepsOut c skip P N) (hx : keepsXCode .xmm10 c.pPow.inline = true)
    {hs : Option Nat} {s₀ : State} (hp : Pre c s₀ N) {base : Addr}
    (hb : base = s₀.gpr .r8) {s : State} (hS : St₁ c hs s₀ base s skip)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₂ c hs s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq P (.seq c.pPow.inline rest)) s Q := by
  subst hb
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have F := hS.fixed
  refine WP.seq (WP.mono (WP.and_det (hP.run hp hS) (hPx hp hS)) fun s₅ ⟨⟨K₅, U₅, M₅, L₅, R₅⟩, x₅⟩ => ?_)
  obtain hs₅ := hS.scr.of_keepRegs K₅ (rdi_not_powClob _)
  obtain F₅ := F.unch h7 hn hP.fixed U₅
  refine WP.seq (WP.mono (WP.xKeep hx (pPow_ok hc hs₅ M₅
    (L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))) fun s₆ ⟨⟨K₆, U₆, lt₆, v₆⟩, x₆⟩ => h s₆ ?_)
  obtain e₆ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → i ∈ [K, D, E, FLAG] →
      sv c (s₀.gpr .r8) s₆ i = sv c (s₀.gpr .r8) s i := fun hi h₁ h₂ =>
    (sv_unch U₆ h7 hn hi (apart_pwW hi h₁)).trans (sv_unch U₅ h7 hn hi (hP.apart _ h₂))
  obtain r₆ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c (s₀.gpr .r8) s₆ i = sv c (s₀.gpr .r8) s₅ i := fun hi h₁ =>
    sv_unch U₆ h7 hn hi (apart_pwW hi h₁)
  have hF₅ : word s₅.mem (s₀.gpr .r8) (c.sl FLAG) = word s.mem (s₀.gpr .r8) (c.sl FLAG) := by
    have hF := sl_le c h7 (i := FLAG) (by decide)
    refine U₅.word (fun w hw => ?_) (by omega_using [h0, hn, hF])
    rcases hP.apart FLAG (by decide) w hw with h | h
    · exact Or.inl (by omega_using [h0, h])
    · exact Or.inr h
  refine ⟨⟨hs₅.of_keepRegs K₆ (rdi_not_invClob _), ?_, by rw [K₆.wr, K₅.wr, hS.wr],
    F₅.unch h7 hn fixedOk_pwW U₆⟩,
    by rw [e₆ (by decide) (by decide) (by decide), hS.k],
    by rw [e₆ (by decide) (by decide) (by decide), hS.d],
    by rw [e₆ (by decide) (by decide) (by decide), hS.e],
    by rw [flag_unch_pwW U₆ h7 h0 hn, hF₅, hS.flag], ?_, lt₆, ?_,
    ?_⟩
  · rw [x₆, x₅, hS.out]
  · show _ → _ → Rep c.C (toM _ _ (sv c (s₀.gpr .r8) s₆ RX)) (toM _ _ (sv c (s₀.gpr .r8) s₆ RY)) (toM _ _ (sv c (s₀.gpr .r8) s₆ RZ)) _
    rw [r₆ (i := RX) (by decide) (by decide), r₆ (i := RY) (by decide) (by decide),
      r₆ (i := RZ) (by decide) (by decide)]
    exact R₅
  · show _ = toM _ _ (sv c (s₀.gpr .r8) s₆ RZ) ^ _
    rw [r₆ (i := RZ) (by decide) (by decide)]
    exact v₆
  · rw [r₆ (i := RZ) (by decide) (by decide)]
    exact L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- After `x`, `r`, the checks and `k^(n-2)`. -/
structure St₃ (c : Cfg) (s₀ : State) (base : Addr) (s : State) : Prop extends Keep c s₀ base s where
  d : sv c base s D = dv c s₀
  e : sv c base s E = ev c s₀
  rep : 0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c s₀) (G c.C))
  x_lt : sv c base s X < c.C.p
  x : Fin.ofNat c.C.p (sv c base s X) =
    tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rr : sv c base s RR = sv c base s X % c.C.n
  flag : word s.mem base (c.sl FLAG) = BitVec.allOnes 64 &&&
    mask (0 < dv c s₀ ∧ dv c s₀ < c.C.n) &&& mask (0 < kv c s₀ ∧ kv c s₀ < c.C.n) &&&
    mask (sv c base s X % c.C.n ≠ 0)
  acc : toM c.C.n (2 ^ (64 * c.n)) (sv c base s ACC) = Fin.ofNat c.C.n (kv c s₀) ^ (c.C.n - 2)

/-- `x`, `r`, `k R mod n` and the checks, then `k^(n-2)`. -/
theorem stage₃ (hc : BaseCfgOk c) {s₀ : State} {base : Addr} {s : State} (hS : St₂ c (some E) s₀ base s)
    (hx : [c.middle.inline, c.nPow.inline].all (keepsXCode .xmm10) = true) {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₃ c s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq c.middle.inline (.seq c.nPow.inline rest)) s Q := by
  obtain hSd : sv c base s D = dv c s₀ := by rw [hS.d, shAt_E_D, Nat.shiftRight_zero]
  obtain hSe : sv c base s E = ev c s₀ := by rw [hS.e, shAt_self]
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have F := hS.fixed
  refine WP.seqsX_keepX [c.middle.inline, c.nPow.inline] hx (M := fun s' => s'.xmm .xmm10 = s.xmm .xmm10 → St₃ c s₀ base s')
    ?_ fun s' m e => h s' (m e)
  refine WP.seq ?_
  rw [middle_eq hc]
  refine midOps_ok hc hS.scr (modP_of hc F.mp) (modN_of hc F.mn) hS.acc_lt F.one F.zero F.r2n
    fun s₇ Mp => ?_
  obtain F₇ := F.unch h7 hn (fixedOk_slW (l := [XM, X, RR, KM, TMP]) (by decide)) Mp.unch
  refine WP.mono (checks_ok hc Mp.scr F₇.mn) fun s₈ ⟨f₈, k₈, O₈⟩ => ?_
  obtain hs₈ := Mp.scr.of_keepRegs k₈ (by decide)
  obtain F₈ := F₇.unch h7 hn fixedOk_flag O₈.unch
  obtain e₈ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₈ i = sv c base s₇ i := fun hi hf =>
    sv_flag O₈ h0 h7 hn hi hf
  obtain e₇ : ∀ {i}, i < 45 → i ∉ [XM, X, RR, KM, TMP] → sv c base s₇ i = sv c base s i := fun hi hl =>
    sv_unch Mp.unch h7 hn hi (apart_slW hl)
  refine WP.seq (WP.mono (nPow_ok hc hs₈ (modN_of hc F₈.mn)
    (lt_of_eq_of_lt (e₈ (i := KM) (by decide) (by decide)) Mp.km_lt)) fun s₉ ⟨K₉, U₉, lt₉, v₉⟩ => WP.block_nil_iff.mpr fun xm₉ => ?_)
  obtain e₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₉ i = sv c base s₈ i := fun hi hl =>
    sv_unch U₉ h7 hn hi (apart_pwW hi hl)
  -- The slots `middle` and the power do not write.
  obtain a₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → i ≠ FLAG → i ∉ [XM, X, RR, KM, TMP] →
      sv c base s₉ i = sv c base s i := fun hi h₁ h₂ h₃ =>
    ((e₉ hi h₁).trans (e₈ hi h₂)).trans (e₇ hi h₃)
  obtain x₉ : sv c base s₉ X = sv c base s₇ X :=
    (e₉ (i := X) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain rr₉ : sv c base s₉ RR = sv c base s₇ RR :=
    (e₉ (i := RR) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain tR : ∀ i ∈ [RX, RY, RZ], tmv c.C c.n base s₉ (c.sl i) = tmv c.C c.n base s (c.sl i) := by
    intro i hi
    show toM _ _ (sv c base s₉ i) = toM _ _ (sv c base s i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rw [a₉ (by decide) (by decide) (by decide) (by decide)]
  refine ⟨⟨hs₈.of_keepRegs K₉ (rdi_not_invClob _), ?_, by rw [K₉.wr, k₈.wr, Mp.wr, hS.wr],
    F₈.unch h7 hn fixedOk_pwW U₉⟩,
    by rw [a₉ (i := D) (by decide) (by decide) (by decide) (by decide), hSd],
    by rw [a₉ (i := E) (by decide) (by decide) (by decide) (by decide), hSe],
    by rw [tR RX (by simp), tR RY (by simp), tR RZ (by simp)]; exact hS.rep,
    by rw [x₉]; exact Mp.x_lt,
    by rw [x₉, Mp.x, tR RX (by simp), tR RZ (by simp), hS.acc],
    by rw [rr₉, x₉]; exact Mp.rr, ?_, ?_⟩
  · rw [xm₉, hS.out]
  · rw [flag_unch_pwW U₉ h7 h0 hn, f₈, flag_unch Mp.unch h7 h0 hn (by decide), hS.flag,
      e₇ (i := D) (by decide) (by decide), e₇ (i := K) (by decide) (by decide), hSd, hS.k, Mp.rr, x₉]
  · refine v₉.trans ?_
    show toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ KM) ^ _ = _
    rw [e₈ (i := KM) (by decide) (by decide), Mp.km, hS.k]

/-- The result the contract asks for: the specification's signature of the
hash with `d` and `k`, big-endian, and `1`, or zeros and `0`. -/
def SignPost (c : Cfg) (s₀ s' : State) : Prop :=
  match Spec.Ecdsa.signWith c.C (dv c s₀)
      (Spec.Ecdsa.hashToInt c.C (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len)) (kv c s₀) with
  | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧
      Spec.Ecdsa.bytesAt s'.mem (s₀.gpr .rdi) (2 * c.C.len) = Spec.Ecdsa.encode c.C rs
  | none => (s'.gpr .rax).setWidth 32 = 0 ∧
      Spec.Ecdsa.bytesAt s'.mem (s₀.gpr .rdi) (2 * c.C.len) = List.replicate (2 * c.C.len) 0

/-- `s`, its check, and the result. -/
theorem keepsX_checkNonzero (c : Cfg) (a : Nat) : keepsXCode .xmm10 (.block (c.checkNonzero a)) = true := by
  simp [keepsXCode, Cfg.checkNonzero, Cfg.nonzero, Cfg.andFlag, keepsXI, scalarI]

/-- The field operations of `Cfg.scalar`, before its checks and `finish`. -/
def scalarOps (c : Cfg) : List (Prog isa) :=
  [(opProgN c.MN' (.mul (c.sl RM) (c.sl RR) (c.sl R2N))).inline,
    (opProgN c.MN' (.mul (c.sl DM) (c.sl D) (c.sl R2N))).inline,
    (opProgN c.MN' (.mul (c.sl EM) (c.sl E) (c.sl R2N))).inline,
    (opProgN c.MN' (.mul (c.sl TT) (c.sl RM) (c.sl DM))).inline,
    .block (add c.MN' (c.sl TT) (c.sl TT) (c.sl EM)),
    (opProgN c.MN' (.mul (c.sl SM) (c.sl ACC) (c.sl TT))).inline,
    (opProgN c.MN' (.mul (c.sl SS) (c.sl SM) (c.sl ONE))).inline]

theorem scalar_seqsX (c : Cfg) :
    c.scalar.inline = seqsX (scalarOps c) (.block (c.checkNonzero (c.sl SS) ++ c.finish)) := scalar_eq c

theorem stage₄ (hc : BaseCfgOk c) (hC : Law c.C) {s₀ : State} {N : Nat} (hN : size ≤ N) (hp : Pre c s₀ N) {base : Addr} (hb : base = s₀.gpr .r8)
    {s : State} (hS : St₃ c s₀ base s) (hx : (scalarOps c).all (keepsXCode .xmm10) = true) :
    WP isa c.scalar.inline s fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have F := hS.fixed
  rw [scalar_seqsX]
  refine WP.seqsX_keepX (scalarOps c) hx (M := fun s' => s'.xmm .xmm10 = s.xmm .xmm10 →
    WP isa (.block (c.checkNonzero (c.sl SS) ++ c.finish)) s' _) ?_ fun _ m e => m e
  refine scalarIn_ok hc hS.scr (modN_of hc F.mn) F.r2n
    fun s₁₀ hs₁₀ hM₁₀ g₁₀ _ wr₁₀ U₁₀ _ dm em trm tdm tem => ?_
  obtain F₁₀ := F.unch h7 hn (fixedOk_slW (l := [RM, DM, EM, TT, SM, SS, TMP]) (by decide)) U₁₀
  refine scalarOut_ok hc hs₁₀ hM₁₀ F₁₀.one dm em
    fun s₁₁ hs₁₁ g₁₁ _ wr₁₁ U₁₁ ss_lt ss => ?_
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine WP.block_nil_iff.mpr fun x₁₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (WP.xKeep (keepsX_checkNonzero c _) (checkNonzero_ok c hs₁₁ h0 (sl_le c h7 (i := SS) (by decide)) (by omega_using [h0, hF]))) fun s₁₂ ⟨⟨f₁₂, k₁₂, O₁₂⟩, x₁₂⟩ => ?_
  obtain hs₁₂ := hs₁₁.of_keepRegs k₁₂ (by decide)
  obtain F₁₂ := (F₁₀.unch h7 hn (fixedOk_slW (l := [RM, DM, EM, TT, SM, SS, TMP]) (by decide)) U₁₁).unch
    h7 hn fixedOk_flag O₁₂.unch
  obtain acc₁₀ : sv c base s₁₀ ACC = sv c base s ACC := sv_unch U₁₀ h7 hn (by decide) (apart_slW (by decide))
  obtain rr₁₂ : sv c base s₁₂ RR = sv c base s RR :=
    ((sv_flag O₁₂ h0 h7 hn (i := RR) (by decide) (by decide)).trans
      (sv_unch U₁₁ h7 hn (by decide) (apart_slW (by decide)))).trans
      (sv_unch U₁₀ h7 hn (by decide) (apart_slW (by decide)))
  obtain ss₁₂ : sv c base s₁₂ SS = sv c base s₁₁ SS := sv_flag O₁₂ h0 h7 hn (by decide) (by decide)
  -- The flag.
  obtain hflag : word s₁₂.mem base (c.sl FLAG) =
      if decide ((((0 < dv c s₀ ∧ dv c s₀ < c.C.n) ∧ (0 < kv c s₀ ∧ kv c s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) then BitVec.allOnes 64 else 0 := by
    rw [f₁₂, flag_unch U₁₁ h7 h0 hn (by decide), flag_unch U₁₀ h7 h0 hn (by decide), hS.flag,
      BitVec.allOnes_and, mask_and, mask_and, mask_and]
    simp only [mask, decide_eq_true_eq]
  obtain hrsi : (s₁₂.xmm .xmm10).extractLsb' 0 64 = s₀.gpr .rdi := by
    rw [x₁₂, x₁₁, hS.out]
  obtain hw : (⟨s₀.gpr .rdi, 2 * c.C.len⟩ : Region) ∈ s₁₂.wr := by
    rw [k₁₂.wr, wr₁₁, wr₁₀, hS.wr, hp.wr]; simp
  refine WP.mono (finish_ok hc hs₁₂ hrsi hw (hb ▸ hp.out_sc.sub_right (Region.sub_prefix hN)) hp.out_fit F₁₂.saved _ hflag)
    fun s' ⟨bytes, rax, saved, _⟩ => ⟨saved, ?_⟩
  -- The specification.
  obtain hsig := signWith_eq_of_pos hC (C := c.C) (d := dv c s₀) (e := ev c s₀) (k := kv c s₀) hS.rep hS.x_lt hS.x
    (s := wordsVal s₁₁.mem base (c.sl SS) c.n) ss_lt (by
      rw [ss, trm, tdm, tem, acc₁₀, hS.acc, hS.rr, hS.d, hS.e, Lean.Grind.AddCommMonoid.add_comm])
  unfold SignPost
  rw [hashToInt_eq c, hsig]
  rw [ss₁₂, rr₁₂, hS.rr] at bytes
  by_cases hP : 1 ≤ dv c s₀ ∧ dv c s₀ < c.C.n ∧ 1 ≤ kv c s₀ ∧ kv c s₀ < c.C.n ∧
      sv c base s X % c.C.n ≠ 0 ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0
  · have hd : decide ((((0 < dv c s₀ ∧ dv c s₀ < c.C.n) ∧ (0 < kv c s₀ ∧ kv c s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) = true := by
      simp only [decide_eq_true_eq]; omega_using [hP]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
    refine ⟨by rw [rax, hd]; rfl, ?_⟩
    rw [bytes, hd, ite_eq_left_of_eq_true _ _ (eq_true rfl), Spec.Ecdsa.encode]
  · have hd : decide ((((0 < dv c s₀ ∧ dv c s₀ < c.C.n) ∧ (0 < kv c s₀ ∧ kv c s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) = false := by
      simp only [decide_eq_false_iff_not]; omega_using [hP]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    refine ⟨by rw [rax, hd]; rfl, ?_⟩
    rw [bytes, hd]; rfl

theorem kBitsIf_inline (c : Cfg) (b : Bool) : (c.kBitsIf b).inline = c.kBitsIf b := by
  cases b <;> rfl

/-- The signature inlined: only `[k]G` and the inversions call functions. -/
theorem sign_inline (c : Cfg) : c.sign.inline = .seq (c.setupWith (some E)) (.seq c.kBits
    (.seq c.gMulKC.inline (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))))) := by
  show Code.seq _ (Code.seq c.kBits.inline (Code.seq _
    (Code.seq c.pPow.inline (Code.seq c.middle.inline (Code.seq c.nPow.inline c.scalar.inline))))) = _
  rw [Cfg.kBits, kBitsIf_inline]
  rfl

/-- The signature as the proofs run it: inlined, with `[k]G` as `P`. -/
def signP (c : Cfg) (P : Prog isa) : Prog isa := .seq (c.setupWith (some E)) (.seq c.kBits
    (.seq P (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline)))))

/-- The signature as the proofs run it: inlined, with `[k]G` as `gMulKCI`. -/
def signI (c : Cfg) : Prog isa := signP c (gMulKCI c)

/-- Where `vg_<curve>_mul_base` calls nothing, the signature inlined is `signI`. -/
theorem sign_inline_signI {c : Cfg} (hmb : MulBaseOk c) : c.sign.inline = signI c := by
  rw [sign_inline, gMulKC_inline hmb]; rfl

/-- What the signature runs after its setup and the table of `k`'s bits, with `[k]G` by `P`:
it keeps `out` in `xmm10` meanwhile. -/
def signTail (c : Cfg) (P : Prog isa) : Prog isa :=
  .seq P (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline)))

/-- Whether the code after a signature's setup and table of bits (`signTail`) writes no
`xmm10`, where the setup keeps `out`. -/
def tailX : Prog isa → Bool
  | .seq _ (.seq _ t) => keepsXCode .xmm10 t
  | _ => false

/-- `signTail`'s check, split into the stages' (`stage₂`, `stage₃`, `stage₄`). -/
theorem signTail_x {c : Cfg} {P : Prog isa} (h : keepsXCode .xmm10 (signTail c P) = true) :
    [P, c.pPow.inline].all (keepsXCode .xmm10) = true ∧
    [c.middle.inline, c.nPow.inline].all (keepsXCode .xmm10) = true ∧
    (scalarOps c).all (keepsXCode .xmm10) = true := by
  unfold signTail at h
  rw [scalar_seqsX] at h
  simp only [keepsXCode, keepsXCode_seqsX, Bool.and_eq_true] at h
  obtain ⟨hP, hW, hM, hN, hS, -⟩ := h
  exact ⟨by simp only [List.all_cons, List.all_nil, hP, hW, Bool.and_self],
    by simp only [List.all_cons, List.all_nil, hM, hN, Bool.and_self], hS⟩

/-- What follows `[k]G` in a signature. -/
def signRest (c : Cfg) : Prog isa :=
  .seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))

theorem signTail_eq (c : Cfg) (P : Prog isa) : signTail c P = .seq P (signRest c) := rfl

/-- Whether the code after a signature's setup, table of bits and `[k]G` (`signRest`) writes no
`xmm10`. -/
def tailXP : Prog isa → Bool
  | .seq _ (.seq _ (.seq _ t)) => keepsXCode .xmm10 t
  | _ => false

/-- `signRest`'s check, split into the stages'. -/
theorem signRest_x {c : Cfg} (h : keepsXCode .xmm10 (signRest c) = true) :
    keepsXCode .xmm10 c.pPow.inline = true ∧
    [c.middle.inline, c.nPow.inline].all (keepsXCode .xmm10) = true ∧
    (scalarOps c).all (keepsXCode .xmm10) = true := by
  unfold signRest at h
  rw [scalar_seqsX] at h
  simp only [keepsXCode, keepsXCode_seqsX, Bool.and_eq_true] at h
  obtain ⟨hW, hM, hN, hS, -⟩ := h
  exact ⟨hW, by simp only [List.all_cons, List.all_nil, hM, hN, Bool.and_self], hS⟩

/-- The signature, with `[k]G` by `P`, which keeps `out` (`KeepsOut`). -/
theorem sign_okPX (hc : BaseCfgOk c) (hC : Law c.C) {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c c.callsMul P W N)
    (hPx : KeepsOut c c.callsMul P N) (hx : keepsXCode .xmm10 (signRest c) = true) {s₀ : State} (hp : Pre c s₀ N) :
    WP isa (signP c P) s₀ fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' :=
  stage₁ hc (Or.inr (Or.inr rfl)) (hp.setup hP.le) fun _ S₁ => stage₂ hc hP hPx (signRest_x hx).1 hp rfl S₁ fun _ S₂ =>
    stage₃ hc S₂ (signRest_x hx).2.1 fun _ S₃ => stage₄ hc hC hP.le hp rfl S₃ (signRest_x hx).2.2

/-- Whether a signature's `[k]G` brings back `out` to `xmm10` (`parkCode`), as the vector code
does, which keeps it in `rsi` meanwhile. -/
def parkP : Prog isa → Bool
  | .seq _ (.seq _ (.seq P _)) => (parkCode .xmm10 .rsi P (true, false)).1
  | _ => false

theorem GMul.keepsOutP {skip : Bool} {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c skip P W N)
    (hx : (parkCode .xmm10 .rsi P (true, false)).1 = true) : KeepsOut c skip P N :=
  fun {_ _} hp {_} hS => WP.mono (WP.parkKeep (by decide) hx (hP.run hp hS)) fun _ ⟨_, e⟩ => e

/-- `sign_okPX`, with both checks on the signature's code (`parkP`, `tailXP`), which a
registration evaluates on its literal. -/
theorem sign_okV (hc : BaseCfgOk c) (hC : Law c.C) {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c c.callsMul P W N)
    (hk : parkP (signP c P) = true) (hx : tailXP (signP c P) = true) {s₀ : State} (hp : Pre c s₀ N) :
    WP isa (signP c P) s₀ fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' :=
  sign_okPX hc hC hP (hP.keepsOutP hk) hx hp

/-- The signature, with `[k]G` by `P`. -/
theorem sign_okP (hc : BaseCfgOk c) (hC : Law c.C) {P : Prog isa} {W : List (Nat × Nat)} {N : Nat} (hP : GMul c c.callsMul P W N)
    (hx : keepsXCode .xmm10 (signTail c P) = true) {s₀ : State} (hp : Pre c s₀ N) :
    WP isa (signP c P) s₀ fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  have h := hx
  rw [signTail_eq] at h
  simp only [keepsXCode, Bool.and_eq_true] at h
  exact sign_okPX hc hC hP (hP.keepsOut h.1) h.2 hp

theorem sign_okI (hc : BaseCfgOk c) (hC : Law c.C) (hT : CombTbls c) {s₀ : State} {N : Nat} (hp : Pre c s₀ N)
    (hmb : MulBaseOkI c) (hx : keepsXCode .xmm10 (signTail c (gMulKCI c)) = true) (hN : size ≤ N := by decide) :
    WP isa (signI c) s₀ fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' :=
  sign_okP hc hC (gMulKCI_gMul hc hmb hC hT hN) hx hp

theorem sign_ok (hc : BaseCfgOk c) (hC : Law c.C) (hT : CombTbls c) {s₀ : State} {N : Nat} (hp : Pre c s₀ N)
    (hx : keepsXCode .xmm10 (signTail c (gMulKCI c)) = true) (hmb : MulBaseOk c := by exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩) (hN : size ≤ N := by decide) :
    WP isa c.sign.inline s₀ fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  rw [sign_inline_signI hmb]
  exact sign_okI hc hC hT hp hmb.toI hx hN

end VG.Proof.Ecdsa.X86_64
