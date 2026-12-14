module

public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed
public import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
public import VerifiedGarbage.Proof.Ecdsa.X86.Setup
import VerifiedGarbage.Proof.Weierstrass.X86.Bits
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Ecdsa.X86.CallWs
import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# ECDSA on x86 (32-bit): the setup and the tables of bits

The first stage of `Cfg.sign` (`stage₁`): the setup and the tables of bits
of `k`, `p - 2` and `n - 2`, and what the later stages share. None of it
needs the group law, which only the proofs of the results (`Main.lean`)
import.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg} {A : Args}

/-- The arguments' numbers, as the setup reads them (the slot `A.hs`
shifted). -/
abbrev kv (c : Cfg) (A : Args) (s₀ : State) : Nat :=
  ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ A.k) c.C.len) >>> shAt c A.hs K
abbrev dv (c : Cfg) (A : Args) (s₀ : State) : Nat :=
  ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ A.d) c.C.len) >>> shAt c A.hs D
abbrev ev (c : Cfg) (A : Args) (s₀ : State) : Nat :=
  ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ A.e) c.C.len) >>> shAt c A.hs E

theorem kv_eq {s₀ : State} (h : shAt c A.hs K = 0) :
    kv c A s₀ = ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ A.k) c.C.len) := by
  show _ >>> _ = _; rw [h, Nat.shiftRight_zero]

theorem dv_eq {s₀ : State} (h : shAt c A.hs D = 0) :
    dv c A s₀ = ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ A.d) c.C.len) := by
  show _ >>> _ = _; rw [h, Nat.shiftRight_zero]

/-- What the stages keep: the working space, `esp`, the regions, the
constants and the saved registers; and they change memory only in the
writable regions and the stack below `esp` that the calls use. -/
structure Keep (c : Cfg) (s₀ : State) (base : Addr) (s : State) : Prop where
  scr : Scr s base size c.dep
  esp : s.gpr .esp = s₀.gpr .esp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  fixed : Fixed c base s₀.gpr s.mem
  whole : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s.mem
  sp_lo : c.stk ≤ (s₀.gpr .esp).toNat

/-- Code that keeps `esp` and uses at most `c.stk` bytes of stack changes
memory only where the stages may. -/
theorem Keep.withSp {s₀ : State} {base : Addr} {s : State} (hK : Keep c s₀ base s) {code : Prog isa}
    (hsp : SpOk code c.stk) {Q : State → Prop}
    (h : WP isa code s fun s' => Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s'.mem → Q s') :
    WP isa code s Q :=
  WP.mono (WP.spFrame hsp (by rw [hK.esp]; exact hK.sp_lo) h) fun s' ⟨q, f⟩ =>
    q (hK.whole.trans (by rw [hK.wr, hK.esp] at f; exact f))

/-- The existing caller stack budget includes an internal call and its 20-byte body. -/
theorem Keep.sp24 {s₀ s : State} {base : Addr} (K : Keep c s₀ base s) :
    24 + c.dep ≤ (s.gpr .esp).toNat := by
  rw [K.esp]; exact Nat.le_trans (Cfg.stk_ge24d c) K.sp_lo

theorem Keep.stack24 {s₀ s : State} {base : Addr} (K : Keep c s₀ base s)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r) :
    ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r := by
  intro r hr
  rw [K.wr] at hr
  rw [K.esp]
  exact (hst r hr).sub_left (below_le_sub (Cfg.stk_ge24d c) K.sp_lo)

/-- The argument holding the working space, for the ladder's calls of the
point functions, after code that changed memory only where the stages may. -/
theorem Keep.ladArg {s₀ s : State} (K : Keep c s₀ (ptr s₀ A.sc) s) (hp : SetupPre c A s₀)
    (hd : ∀ r ∈ s₀.wr ++ [below (s₀.gpr .esp) c.stk], Region.Disjoint ⟨argAddr s₀ A.sc, 4⟩ r)
    (h28 : 28 ≤ c.stk) : Point.LadArg s (ptr s₀ A.sc) A.ao := by
  have hsc : A.sc ∈ A.idx := List.mem_cons_self
  obtain hv : s.mem.readW (argAddr s₀ A.sc) 32 = arg s₀ A.sc :=
    K.whole.readW (Region.contains_self _ _) hd (by decide)
  obtain he : s.gpr .edi = arg s₀ A.sc := by
    have := congrArg (BitVec.setWidth 32) K.scr.edi
    simpa only [ptr, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using this
  refine Point.LadArg.of h28 (by rw [K.esp]; exact hp.sp_lo)
    (by rw [K.esp]; have := hp.sp_fit _ hsc; simp only [Args.ao]; omega_arith) K.scr.nowrap
    (by rw [K.esp]; exact hp.stk_sc) (by rw [K.esp, K.rd, K.wr]; exact hp.arg_in _ hsc)
    (by rw [K.esp, he]; exact hv) (by rw [K.esp]; exact hp.arg_sc _ hsc)

/-- A change only in `[q, q + n)`, one of the regions `L`. -/
theorem frame_of_outside {L : List Region} {q : Addr} {n : Nat} {m m' : Mem}
    (ho : Outside q 0 n m m') (hin : (⟨q, n⟩ : Region) ∈ L) : Frame L m m' := fun x hx => by
  have := hx _ hin; simp only [Region.Contains] at this
  exact ho x (Or.inr (by simp only [ofs]; omega_arith))

/-- Numbered slots are in the working space. -/
theorem slW_le (h7 : c.n < 10) {l : List Nat} (hl : ∀ i ∈ l, i < 45) : ∀ w ∈ slW c l, w.1 + w.2 ≤ size := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact sl_le c h7 (hl i hi)

theorem flag_le (h0 : 0 < c.n) (h7 : c.n < 10) : ∀ w ∈ [(c.sl FLAG, 4)], w.1 + w.2 ≤ size := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  have := sl_le c h7 (i := FLAG) (by decide)
  dsimp only
  omega_arith

/-- Where the setup's call (of `vg_<curve>_setup`, or of
`vg_<curve>_consts`) leaves its return address. -/
def _root_.VG.Impl.Ecdsa.X86.Cfg.retR (_c : Cfg) (s₀ : State) : List Region :=
  [below (s₀.gpr .esp) 4]

/-- After the setup and the tables. -/
structure St₁ (c : Cfg) (A : Args) (s₀ : State) (base : Addr) (s : State) : Prop extends Keep c s₀ base s where
  k : sv c base s K = kv c A s₀
  d : sv c base s D = dv c A s₀
  e : sv c base s E = ev c A s₀
  rx : sv c base s RX = 0
  ry : sv c base s RY = c.mont 1
  rz : sv c base s RZ = 0
  flag : flagW c base s = BitVec.allOnes 32
  /-- The tables of bits, where the functions of `A` read them. -/
  t₀ : A.t₀ = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if (kv c A s₀).testBit t then 1 else 0
  t₁ : c.tab₁ A = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 1 + t)) = if (c.C.p - 2).testBit t then 1 else 0
  t₂ : c.tab₂ A = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 2 + t)) = if (c.C.n - 2).testBit t then 1 else 0
  gpr : ∀ r, r ∉ [.eax, .ebx, .edx, .esi, .edi] → s.gpr r = s₀.gpr r
  /-- The setup and the tables write only the working space, and the
  return address of the setup's call below `esp`. -/
  ws : Frame (⟨base, size⟩ :: c.retR s₀) s₀.mem s.mem
  /-- The argument holding the working space, for the ladder's calls of the
  point functions. -/
  arg : 28 ≤ c.stk → Point.LadArg s base A.ao

theorem tab₁_readsP (h : c.tab₁ A = true) : c.readsP = true := by
  simp only [Cfg.tab₁, Bool.and_eq_true] at h; exact h.1.2

theorem tab₂_readsN (h : c.tab₂ A = true) : c.readsN = true := by
  simp only [Cfg.tab₂, Bool.and_eq_true] at h; exact h.2

theorem tab₁_of (h : A.t₁ = true) (hp : A.proj = false) (hr : c.readsP = true) : c.tab₁ A = true := by
  simp only [Cfg.tab₁, h, hp, hr, Bool.false_and, Bool.not_false, Bool.and_self]

/-- Verification's table of `p - 2`, for a curve whose coordinates it does
not compare projectively. -/
theorem tab₁_proj (h : A.t₁ = true) (hnp : ¬(c.C.n < c.C.p ∧ c.C.p ≤ 2 * c.C.n)) (hr : c.readsP = true) :
    c.tab₁ A = true := by
  simp only [Cfg.tab₁, h, hr, hnp, decide_false, Bool.and_false, Bool.not_false, Bool.and_self]

theorem tab₂_of (h : A.t₂ = true) (hr : c.readsN = true) : c.tab₂ A = true := by
  simp only [Cfg.tab₂, h, hr, Bool.and_self]

/-- An argument's slot is apart from the 4 bytes below `esp`. -/
theorem arg_below4 {s : State} {i : Nat} (hfit : (s.gpr .esp).toNat + 8 + 4 * i ≤ 2 ^ 32)
    (h4 : 4 ≤ (s.gpr .esp).toNat) : Region.Disjoint ⟨argAddr s i, 4⟩ (below (s.gpr .esp) 4) :=
  ((below_disjoint_args (n := 4) (k := 4 * (i + 1)) h4 (by omega_arith) (by omega_arith)).symm).sub_left
    (arg_subN (k := i + 1) (by omega_arith) (by omega_arith))

/-- `setupP`: `setupLoads`, then the constants as a call of
`vg_<curve>_consts`, which writes its return address below `esp`. -/
theorem setupP_ok (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hns : NoSp c.constsCall) :
    WP isa (c.setupP A) s₀ (SetupPost c A s₀ (ptr s₀ A.sc)) := by
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  obtain he : 24 + (c.stk - 24) = c.stk := by have := Cfg.stk_ge24 c; omega_arith
  obtain hspB : SpOk (.block c.setupConsts : Prog isa) (20 + (c.stk - 24)) := ⟨hns, Nat.zero_le _⟩
  refine WP.seq (WP.mono (setupLoads_ok hc hp) fun s₁ L => ?_)
  obtain esp₁ : s₁.gpr .esp = s₀.gpr .esp := L.keep.1 _ (by decide)
  obtain hst₁ : ∀ r ∈ s₁.wr, Region.Disjoint (below (s₁.gpr .esp) (24 + (c.stk - 24))) r := fun r hr => by
    rw [L.keep.2.2] at hr; rw [esp₁, he]; exact hst r hr
  obtain hsp₁ : 24 + (c.stk - 24) ≤ (s₁.gpr .esp).toNat := by rw [esp₁, he]; exact hp.sp_lo
  obtain ⟨hsE, -, fr, U₀, -, -⟩ := callEntry_ws L.scr hst₁ hsp₁
  have hn := L.scr.nowrap
  refine WP.mono (WP.callWs L.scr hst₁ hsp₁ hspB (Q := SetupPost c A s₀ (ptr s₀ A.sc))
    (WP.mono (setupConstsB_ok hc hsE) fun u ⟨hc', hf, KB, U⟩ => ⟨KB.mono (by decide), ?_⟩))
    fun s₂ ⟨_, S⟩ => S
  obtain U' : Unch (ptr s₀ A.sc) ([Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)])) s₁.mem u.mem := U₀.trans U
  obtain hin := constW_flag_in (c := c) hc
  obtain ap16 : ∀ {d}, d + 4 ≤ 64 → ∀ w ∈ [Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)]),
      d + 4 ≤ w.1 ∨ w.1 + w.2 ≤ d := fun hd w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inl (by have := (hin w hw).1; omega_arith)
  obtain apS : ∀ {i}, 17 ≤ i → i < 44 →
      ∀ w ∈ [Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)]), c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun h17 h44 w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rw [List.mem_singleton.mp hw]
        exact Or.inl (by have := sl_le c h7 (i := 44) (by decide); have := sl_lt c h44; dsimp only; omega_arith)
      · exact apart_constW hc h17 h44 w hw
  obtain svS : ∀ {i}, 17 ≤ i → i < 44 → sv c (ptr s₀ A.sc) u i = sv c (ptr s₀ A.sc) s₁ i := fun h17 h44 =>
    U'.wordsVal (apS h17 h44) (by have := sl_le c h7 (i := 44) (by decide); have := sl_lt c h44; omega_arith)
  obtain rdW : ∀ {d}, d + 4 ≤ 64 → u.mem.readW (off (ptr s₀ A.sc) d) 32 = s₁.mem.readW (off (ptr s₀ A.sc) d) 32 :=
    fun hd => Unch.readW32 U' (ap16 hd) (by omega_arith)
  obtain hgpr : ∀ r, r ∉ [Reg.eax, .esp] → u.gpr r = s₁.gpr r := fun r hr => by
    rw [(KB.mono (rs' := [.eax, .esp]) (by decide)).1 r hr,
      State.callEntry_gpr _ (fun h => hr (by subst h; decide))]
  obtain esp₂ : (u.setReg .esp (s₁.gpr .esp)).gpr .esp = s₀.gpr .esp := by
    rw [RegUpd.gpr_setReg_self, esp₁]
  obtain g₂ : ∀ r, r ≠ .esp → (u.setReg .esp (s₁.gpr .esp)).gpr r = u.gpr r := fun r hr =>
    RegUpd.gpr_setReg_of_ne _ _ hr
  obtain wr₂ : (u.setReg .esp (s₁.gpr .esp)).wr = s₀.wr := by
    rw [RegUpd.wr_setReg, KB.2.2, State.callEntry_wr, L.keep.2.2]
  obtain rd₂ : (u.setReg .esp (s₁.gpr .esp)).rd = s₀.rd := by
    rw [RegUpd.rd_setReg, KB.2.1, State.callEntry_rd, L.keep.2.1]
  obtain me : (u.setReg .esp (s₁.gpr .esp)).mem = u.mem := rfl
  obtain F₁ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₀.mem s₁.mem :=
    frame_of_outside L.ws List.mem_cons_self
  obtain F₂ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₁.mem s₁.callEntry.mem := by
    rw [esp₁] at fr; exact fr.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp
  obtain F₃ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₁.callEntry.mem u.mem :=
    frame_of_outside (U.outside fun w hw => ⟨Nat.zero_le _, by have := (hin w hw).2; omega_arith⟩)
      List.mem_cons_self
  refine ⟨L.scr.of_eq (by rw [g₂ _ (by decide), hgpr _ (by decide)]) (by rw [esp₂, esp₁])
      (by rw [wr₂, L.keep.2.2]),
    ⟨fun r hr => ?_, rd₂, wr₂⟩, by rw [me]; exact (F₁.trans F₂).trans F₃,
    fun rd hrd => ?_, ?_, ?_, ?_, hc', hf, fun ht => ?_⟩
  · by_cases hre : r = .esp
    · rw [hre, esp₂]
    · rw [g₂ r hre, hgpr r (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact hr (List.mem_cons.mpr (.inl h))
        · exact hre h), L.keep.1 r hr]
  · have hlt : rd.2 + 4 ≤ 64 := by revert rd; decide
    rw [me, rdW hlt]; exact L.saved rd hrd
  · rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) K = sv c (ptr s₀ A.sc) u K from rfl,
      svS (by decide) (by decide)]; exact L.k
  · rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) D = sv c (ptr s₀ A.sc) u D from rfl,
      svS (by decide) (by decide)]; exact L.d
  · rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) E = sv c (ptr s₀ A.sc) u E from rfl,
      svS (by decide) (by decide)]; exact L.e
  · rw [me, rdW (d := Cfg.combPtr) (by decide)]; exact L.table ht

/-- `setupQ`: the setup inline, or `setupP`. -/
theorem setupQ_ok (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r) {inl : Bool} {n : Nat}
    (hsp : SpOk (c.setupQ inl A) n) :
    WP isa (c.setupQ inl A) s₀ (SetupPost c A s₀ (ptr s₀ A.sc)) := by
  unfold Cfg.setupQ at hsp ⊢
  split
  · exact setup_ok hc hp
  · rename_i h
    rw [ite_eq_right_iff.mpr fun h' => absurd h' h] at hsp
    exact setupP_ok hc hp hst hsp.right.1

/-- The setup, then the tables where `b₀`, `b₁` and `b₂` say, at least those
the functions of `A` read. -/
theorem stage₁G {b₀ b₁ b₂ : Bool} (e₀ : A.t₀ = true → b₀ = true) (e₁ : c.tab₁ A = true → b₁ = true)
    (e₂ : c.tab₂ A = true → b₂ = true)
    (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀) {setup rest : Prog isa} {Q : State → Prop}
    (hset : WP isa setup s₀ (SetupPost c A s₀ (ptr s₀ A.sc)))
    (h : ∀ s, St₁ c A s₀ (ptr s₀ A.sc) s → WP isa rest s Q) :
    WP isa (.seq setup (.seq (optBits b₀ (c.sl K) (bitsAt c.n 0) (8 * c.n))
      (.seq (optBits b₁ (c.sl EXPP) (bitsAt c.n 1) (8 * c.n))
      (.seq (optBits b₂ (c.sl EXPN) (bitsAt c.n 2) (8 * c.n)) rest)))) s₀ Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  refine WP.seq (WP.mono hset fun s₁ P => ?_)
  have hn := P.scr.nowrap
  have hc' : ∀ ix ∈ c.consts, sv c (ptr s₀ A.sc) s₁ ix.1 = ix.2 := P.consts
  obtain fx : Fixed c (ptr s₀ A.sc) s₀.gpr s₁.mem :=
    ⟨hc' (MP, c.C.p) (by simp [Cfg.consts]), hc' (MN, c.C.n) (by simp [Cfg.consts]),
      hc' (ZERO, 0) (by simp [Cfg.consts]), hc' (ONE, 1) (by simp [Cfg.consts]),
      (hc' (ONEP, c.mont 1) (by simp [Cfg.consts])).trans (by simp only [Cfg.mont, Cfg.R, Nat.one_mul]),
      hc' (AP, c.mont c.C.a) (by simp [Cfg.consts]), hc' (B3P, c.mont (3 * c.C.b)) (by simp [Cfg.consts]),
      hc' (GX, c.mont c.C.gx) (by simp [Cfg.consts]), hc' (GY, c.mont c.C.gy) (by simp [Cfg.consts]),
      hc' (R2N, c.R * c.R % c.C.n) (by simp [Cfg.consts]), hc' (ONEN, c.R % c.C.n) (by simp [Cfg.consts]),
      P.saved, P.table⟩
  obtain hsep : ∀ {i : Nat}, i < 45 → ∀ j, c.sl i + 8 * c.n ≤ bitsAt c.n j ∨ bitsAt c.n j + 64 * c.n ≤ c.sl i :=
    fun hi j => Or.inl (by have := sl_below_bits c hi j 0; omega_arith)
  obtain hsz : ∀ {j}, j < 3 → bitsAt c.n j + 64 * c.n ≤ size := fun hj => bitsAt_le c h7 hj
  -- The table of `k`.
  refine WP.seq (WP.mono (optBits_ok P.scr h0 (sl_le c h7 (i := K) (by decide)) (hsz (j := 0) (by decide))
    (hsep (i := K) (by decide) 0)) fun s₂ ⟨b₂, k₂, O₂⟩ => ?_)
  obtain hs₂ := P.scr.of_keeps k₂ (by decide)
  have u₂ := O₂.unch
  obtain v₂ : ∀ {i}, i < 45 → sv c (ptr s₀ A.sc) s₂ i = sv c (ptr s₀ A.sc) s₁ i := fun hi =>
    sv_unch u₂ h7 hn hi (apart_tbl hi 0)
  -- The table of `p - 2`.
  refine WP.seq (WP.mono (optBits_ok hs₂ h0 (sl_le c h7 (i := EXPP) (by decide)) (hsz (j := 1) (by decide))
    (hsep (i := EXPP) (by decide) 1)) fun s₃ ⟨b₃, k₃, O₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  have u₃ := O₃.unch
  obtain v₃ : ∀ {i}, i < 45 → sv c (ptr s₀ A.sc) s₃ i = sv c (ptr s₀ A.sc) s₁ i := fun hi =>
    (sv_unch u₃ h7 hn hi (apart_tbl hi 1)).trans (v₂ hi)
  -- The table of `n - 2`.
  refine WP.seq (WP.mono (optBits_ok hs₃ h0 (sl_le c h7 (i := EXPN) (by decide)) (hsz (j := 2) (by decide))
    (hsep (i := EXPN) (by decide) 2)) fun s₄ ⟨b₄, k₄, O₄⟩ => h s₄ ?_)
  have u₄ := O₄.unch
  obtain v₄ : ∀ {i}, i < 45 → sv c (ptr s₀ A.sc) s₄ i = sv c (ptr s₀ A.sc) s₁ i := fun hi =>
    (sv_unch u₄ h7 hn hi (apart_tbl hi 2)).trans (v₃ hi)
  have hk : (kv c A s₀) = sv c (ptr s₀ A.sc) s₁ K := P.k.symm
  obtain hp2 : c.C.p - 2 = sv c (ptr s₀ A.sc) s₁ EXPP := (hc' (EXPP, c.C.p - 2) (by simp [Cfg.consts])).symm
  obtain hn2 : c.C.n - 2 = sv c (ptr s₀ A.sc) s₁ EXPN := (hc' (EXPN, c.C.n - 2) (by simp [Cfg.consts])).symm
  obtain K₄ : Keeps [.eax, .ebx, .edx, .esi, .edi] s₀ s₄ :=
    (((P.keep.mono (by decide)).widen k₂).widen k₃).widen k₄
  obtain hws : Outside (ptr s₀ A.sc) 0 size s₁.mem s₄.mem := fun x hx => by
    rw [O₄ x (Or.inr (by have := bitsAt_le c h7 (j := 2) (by decide); omega_arith)),
      O₃ x (Or.inr (by have := bitsAt_le c h7 (j := 1) (by decide); omega_arith)),
      O₂ x (Or.inr (by have := bitsAt_le c h7 (j := 0) (by decide); omega_arith))]
  obtain WS : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₀.mem s₄.mem :=
    P.ws.trans (frame_of_outside hws List.mem_cons_self)
  obtain wh : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s₄.mem := by
    refine WS.sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_append_left _ hp.wr, fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        below_le_sub (by have := Cfg.stk_ge24 c; omega_arith) hp.sp_lo⟩
  refine ⟨⟨hs₃.of_keeps k₄ (by decide), K₄.1 _ (by decide), K₄.2.1, K₄.2.2, ?_,
    wh, hp.sp_lo⟩,
    by rw [v₄ (by decide), P.k], by rw [v₄ (by decide), P.d], by rw [v₄ (by decide), P.e],
    by rw [v₄ (by decide)]; exact hc' (RX, 0) (by simp [Cfg.consts]),
    by rw [v₄ (by decide)]; exact hc' (RY, c.mont 1) (by simp [Cfg.consts]),
    by rw [v₄ (by decide)]; exact hc' (RZ, 0) (by simp [Cfg.consts]), ?_, ?_, ?_, ?_, K₄.1,
    WS, ?_⟩
  · exact (fx.unch h7 hn (fixedOk_tbl 0) u₂ |>.unch h7 hn (fixedOk_tbl 1) u₃).unch h7 hn (fixedOk_tbl 2) u₄
  · have hF := sl_le c h7 (i := FLAG) (by decide)
    obtain ap : ∀ j, ∀ w ∈ [(bitsAt c.n j, 64 * c.n)], c.sl FLAG + 4 ≤ w.1 ∨ w.1 + w.2 ≤ c.sl FLAG :=
      fun j w hw => by
        rw [List.mem_singleton.mp hw]
        have := sl_below_bits c (i := FLAG) (by decide) j 0
        exact Or.inl (by dsimp only; omega_arith)
    rw [flagW, Unch.readW32 u₄ (ap 2) (by omega_arith), Unch.readW32 u₃ (ap 1) (by omega_arith),
      Unch.readW32 u₂ (ap 0) (by omega_arith), ← flagW, P.flag]
  · intro ht₀ t ht
    rw [tbl_unch u₄ h7 (j := 0) (by decide) ht (tbl_apart_tbl (by decide) ht),
      tbl_unch u₃ h7 (j := 0) (by decide) ht (tbl_apart_tbl (by decide) ht), b₂ (e₀ ht₀) t ht, hk]
  · intro ht₁ t ht
    rw [tbl_unch u₄ h7 (j := 1) (by decide) ht (tbl_apart_tbl (by decide) ht), b₃ (e₁ ht₁) t ht, hp2,
      ← v₂ (by decide)]
  · intro ht₂ t ht
    rw [b₄ (e₂ ht₂) t ht, hn2, ← v₃ (by decide)]
  · intro h28
    obtain esp₄ : s₄.gpr .esp = s₀.gpr .esp := K₄.1 _ (by decide)
    have hsc : A.sc ∈ A.idx := List.mem_cons_self
    obtain hs₄ := hs₃.of_keeps k₄ (by decide)
    obtain hv : s₄.mem.readW (argAddr s₀ A.sc) 32 = arg s₀ A.sc :=
      WS.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hp.arg_sc _ hsc
        · exact arg_below4 (hp.sp_fit _ hsc) (by have := Cfg.stk_ge24 c; have := hp.sp_lo; omega_arith))
        (by decide)
    obtain he : s₄.gpr .edi = arg s₀ A.sc := by
      have := congrArg (BitVec.setWidth 32) hs₄.edi
      simpa only [ptr, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using this
    refine Point.LadArg.of h28 (by rw [esp₄]; exact hp.sp_lo)
      (by rw [esp₄]; have := hp.sp_fit _ hsc; simp only [Args.ao]; omega_arith) hn (by rw [esp₄]; exact hp.stk_sc)
      (by rw [esp₄, K₄.2.1, K₄.2.2]; exact hp.arg_in _ hsc) (by rw [esp₄, he]; exact hv)
      (by rw [esp₄]; exact hp.arg_sc _ hsc)

/-- The setup, then the three tables. -/
theorem stage₁ (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s, St₁ c A s₀ (ptr s₀ A.sc) s → WP isa rest s Q) :
    WP isa (.seq (.block (c.setupWith A)) (.seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n))
      (.seq (bits (c.sl EXPP) (bitsAt c.n 1) (8 * c.n))
      (.seq (bits (c.sl EXPN) (bitsAt c.n 2) (8 * c.n)) rest)))) s₀ Q :=
  stage₁G (b₀ := true) (b₁ := true) (b₂ := true) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hc hp
    (setup_ok hc hp) h

/-- The tables of bits `vg_<curve>_setup` writes. -/
abbrev tblW (c : Cfg) : List (Nat × Nat) :=
  [(bitsAt c.n 0, 64 * c.n), (bitsAt c.n 1, 64 * c.n), (bitsAt c.n 2, 64 * c.n)]

/-- `vg_<curve>_setup`'s body, from any state with the working space at
`edi`: the constants, the flag, and the tables of the bits of `k` (from
its slot), `p - 2` and `n - 2`; only `eax`, `ebx`, `edx` and `esi`, and
those ranges change. -/
theorem setupBody_ok (hc : CfgOk c) {t : State} {base : Addr} {dd : Nat} (hs : Scr t base size dd) :
    WP isa c.setupBody t fun t' =>
      (∀ ix ∈ c.consts, sv c base t' ix.1 = ix.2) ∧ flagW c base t' = BitVec.allOnes 32 ∧
      (∀ x < 64 * c.n, t'.mem (off base (bitsAt c.n 0 + x)) = if (sv c base t K).testBit x then 1 else 0) ∧
      (c.readsP = true → ∀ x < 64 * c.n, t'.mem (off base (bitsAt c.n 1 + x)) = if (c.C.p - 2).testBit x then 1 else 0) ∧
      (c.readsN = true → ∀ x < 64 * c.n, t'.mem (off base (bitsAt c.n 2 + x)) = if (c.C.n - 2).testBit x then 1 else 0) ∧
      Keeps [.eax, .ebx, .edx, .esi] t t' ∧ Unch base (constW c ++ [(c.sl FLAG, 4)] ++ tblW c) t.mem t'.mem := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  unfold Cfg.setupBody
  refine WP.seq (WP.mono (setupConstsB_ok hc hs) fun s₁ ⟨hc', hf, k₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain hsep : ∀ {i : Nat}, i < 45 → ∀ j, c.sl i + 8 * c.n ≤ bitsAt c.n j ∨ bitsAt c.n j + 64 * c.n ≤ c.sl i :=
    fun hi j => Or.inl (by have := sl_below_bits c hi j 0; omega_arith)
  obtain hsz : ∀ {j}, j < 3 → bitsAt c.n j + 64 * c.n ≤ size := fun hj => bitsAt_le c h7 hj
  refine WP.seq (WP.mono (bits_ok hs₁ h0 (sl_le c h7 (i := K) (by decide)) (hsz (j := 0) (by decide))
    (hsep (i := K) (by decide) 0)) fun s₂ ⟨b₂, k₂, O₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  refine WP.seq (WP.mono (optBits_ok hs₂ h0 (sl_le c h7 (i := EXPP) (by decide)) (hsz (j := 1) (by decide))
    (hsep (i := EXPP) (by decide) 1)) fun s₃ ⟨b₃, k₃, O₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  refine WP.mono (optBits_ok hs₃ h0 (sl_le c h7 (i := EXPN) (by decide)) (hsz (j := 2) (by decide))
    (hsep (i := EXPN) (by decide) 2)) fun s₄ ⟨b₄, k₄, O₄⟩ => ?_
  have u₂ := O₂.unch
  have u₃ := O₃.unch
  have u₄ := O₄.unch
  obtain v₄ : ∀ {i}, i < 45 → sv c base s₄ i = sv c base s₁ i := fun hi =>
    (sv_unch u₄ h7 hn hi (apart_tbl hi 2)).trans
      ((sv_unch u₃ h7 hn hi (apart_tbl hi 1)).trans (sv_unch u₂ h7 hn hi (apart_tbl hi 0)))
  obtain hK : sv c base s₁ K = sv c base t K :=
    U₁.wordsVal (apart_constW hc (i := K) (by decide) (by decide)) (by have := sl_le c h7 (i := K) (by decide); omega_arith)
  refine ⟨fun ix hix => ?_, ?_, ?_, ?_, ?_, ((k₁.mono (by decide)).widen k₂).widen k₃ |>.widen k₄, ?_⟩
  · rw [v₄ (by have := (consts_bounds hc ix hix).1; omega_arith)]; exact hc' ix hix
  · have hF := sl_le c h7 (i := FLAG) (by decide)
    obtain ap : ∀ j, ∀ w ∈ [(bitsAt c.n j, 64 * c.n)], c.sl FLAG + 4 ≤ w.1 ∨ w.1 + w.2 ≤ c.sl FLAG :=
      fun j w hw => by
        rw [List.mem_singleton.mp hw]
        have := sl_below_bits c (i := FLAG) (by decide) j 0
        exact Or.inl (by dsimp only; omega_arith)
    rw [flagW, Unch.readW32 u₄ (ap 2) (by omega_arith), Unch.readW32 u₃ (ap 1) (by omega_arith),
      Unch.readW32 u₂ (ap 0) (by omega_arith), ← flagW, hf]
  · intro x hx
    rw [tbl_unch u₄ h7 (j := 0) (by decide) hx (tbl_apart_tbl (by decide) hx),
      tbl_unch u₃ h7 (j := 0) (by decide) hx (tbl_apart_tbl (by decide) hx), b₂ x hx]
    exact congrArg (fun v => if Nat.testBit v x then (1 : BitVec 8) else 0) hK
  · intro hr x hx
    obtain e := hc' (EXPP, c.C.p - 2) (by simp [Cfg.consts])
    rw [tbl_unch u₄ h7 (j := 1) (by decide) hx (tbl_apart_tbl (by decide) hx), b₃ hr x hx,
      sv_unch u₂ h7 hn (i := EXPP) (by decide) (apart_tbl (by decide) 0)]
    exact congrArg (fun v => if Nat.testBit v x then (1 : BitVec 8) else 0) e
  · intro hr x hx
    obtain e := hc' (EXPN, c.C.n - 2) (by simp [Cfg.consts])
    rw [b₄ hr x hx, sv_unch u₃ h7 hn (i := EXPN) (by decide) (apart_tbl (by decide) 1),
      sv_unch u₂ h7 hn (i := EXPN) (by decide) (apart_tbl (by decide) 0)]
    exact congrArg (fun v => if Nat.testBit v x then (1 : BitVec 8) else 0) e
  · exact ((U₁.trans u₂).trans u₃).trans u₄

/-- The bytes of a range apart from the regions a change of memory is in. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {P : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨P, n⟩ r) (hn : n ≤ 2 ^ 64) :
    Spec.Ecdsa.bytesAt m' P n = Spec.Ecdsa.bytesAt m P n := by
  simp only [Spec.Ecdsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  exact hf.bytes (R := ⟨P, n⟩) hd hn hi

/-- The setup and the tables as a call of `vg_<curve>_setup`, after
`setupLoads`. -/
theorem stage₁C (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hsp : SpOk (.call s!"vg_{c.SP.curve}_setup" c.setupBody) c.stk) :
    WP isa (.seq (.block (c.setupLoads A)) (.call s!"vg_{c.SP.curve}_setup" c.setupBody)) s₀
      (St₁ c A s₀ (ptr s₀ A.sc)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  obtain he : 24 + (c.stk - 24) = c.stk := by have := Cfg.stk_ge24 c; omega_arith
  obtain hspB : SpOk c.setupBody (20 + (c.stk - 24)) :=
    ⟨hsp.1, by
      have h := hsp.2; have := Cfg.stk_ge24 c
      change stackUse c.setupBody + 4 ≤ c.stk at h; omega_arith⟩
  refine WP.seq (WP.mono (setupLoads_ok hc hp) fun s₁ L => ?_)
  obtain esp₁ : s₁.gpr .esp = s₀.gpr .esp := L.keep.1 _ (by decide)
  obtain hst₁ : ∀ r ∈ s₁.wr, Region.Disjoint (below (s₁.gpr .esp) (24 + (c.stk - 24))) r := fun r hr => by
    rw [L.keep.2.2] at hr; rw [esp₁, he]; exact hst r hr
  obtain hsp₁ : 24 + (c.stk - 24) ≤ (s₁.gpr .esp).toNat := by rw [esp₁, he]; exact hp.sp_lo
  obtain ⟨hsE, -, fr, U₀, -, -⟩ := callEntry_ws L.scr hst₁ hsp₁
  have hn := L.scr.nowrap
  refine WP.mono (WP.callWs L.scr hst₁ hsp₁ hspB (Q := St₁ c A s₀ (ptr s₀ A.sc))
    (WP.mono (setupBody_ok hc hsE) fun u ⟨hc', hf, b0, b1, b2, KB, U⟩ => ⟨KB.mono (by decide), ?_⟩))
    fun s₂ ⟨_, S⟩ => S
  -- The state after the call: `u` with `esp` back.
  have hrA : c.retR s₀ = [below (s₀.gpr .esp) 4] := rfl
  obtain U' : Unch (ptr s₀ A.sc) ([Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)] ++ tblW c)) s₁.mem u.mem :=
    U₀.trans U
  obtain hin : ∀ w ∈ constW c ++ [(c.sl FLAG, 4)] ++ tblW c, 64 ≤ w.1 ∧ w.1 + w.2 ≤ size := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact constW_flag_in hc w hw
    · simp only [tblW, List.mem_cons, List.not_mem_nil, or_false] at hw
      have e := sl_below_bits c (i := 0) (by decide) 0 0
      rcases hw with rfl | rfl | rfl
      · exact ⟨by rw [bitsAt_eq]; omega_arith, bitsAt_le c h7 (j := 0) (by decide)⟩
      · exact ⟨by rw [bitsAt_eq]; omega_arith, bitsAt_le c h7 (j := 1) (by decide)⟩
      · exact ⟨by rw [bitsAt_eq]; omega_arith, bitsAt_le c h7 (j := 2) (by decide)⟩
  obtain ap16 : ∀ {d}, d + 4 ≤ 64 → ∀ w ∈ [Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)] ++ tblW c),
      d + 4 ≤ w.1 ∨ w.1 + w.2 ≤ d := fun hd w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inl (by have := (hin w hw).1; omega_arith)
  obtain apS : ∀ {i}, 17 ≤ i → i < 44 →
      ∀ w ∈ [Mont.outW] ++ (constW c ++ [(c.sl FLAG, 4)] ++ tblW c), c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun h17 h44 w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rw [List.mem_singleton.mp hw]
        exact Or.inl (by have := sl_le c h7 (i := 44) (by decide); have := sl_lt c h44; dsimp only; omega_arith)
      rcases List.mem_append.mp hw with hw | hw
      · exact apart_constW hc h17 h44 w hw
      · simp only [tblW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl (by have := sl_below_bits c (i := 44) (by decide) 0 0; have := sl_lt c h44; omega_arith)
        · exact Or.inl (by have := sl_below_bits c (i := 44) (by decide) 1 0; have := sl_lt c h44; omega_arith)
        · exact Or.inl (by have := sl_below_bits c (i := 44) (by decide) 2 0; have := sl_lt c h44; omega_arith)
  obtain svS : ∀ {i}, 17 ≤ i → i < 44 → sv c (ptr s₀ A.sc) u i = sv c (ptr s₀ A.sc) s₁ i := fun h17 h44 =>
    U'.wordsVal (apS h17 h44) (by have := sl_le c h7 (i := 44) (by decide); have := sl_lt c h44; omega_arith)
  obtain svE : sv c (ptr s₀ A.sc) s₁.callEntry K = sv c (ptr s₀ A.sc) s₁ K :=
    U₀.wordsVal (fun w hw => by
        rw [List.mem_singleton.mp hw]; exact Or.inl (by have := sl_le c h7 (i := K) (by decide); dsimp only; omega_arith))
      (by have := sl_le c h7 (i := K) (by decide); omega_arith)
  obtain rdW : ∀ {d}, d + 4 ≤ 64 → u.mem.readW (off (ptr s₀ A.sc) d) 32 = s₁.mem.readW (off (ptr s₀ A.sc) d) 32 :=
    fun hd => Unch.readW32 U' (ap16 hd) (by omega_arith)
  obtain hgpr : ∀ r, r ∉ [Reg.eax, .ebx, .edx, .esi, .esp] → u.gpr r = s₁.gpr r := fun r hr => by
    rw [(KB.mono (rs' := [.eax, .ebx, .edx, .esi, .esp]) (by decide)).1 r hr,
      State.callEntry_gpr _ (fun h => hr (by subst h; decide))]
  obtain esp₂ : (u.setReg .esp (s₁.gpr .esp)).gpr .esp = s₀.gpr .esp := by
    rw [RegUpd.gpr_setReg_self, esp₁]
  obtain g₂ : ∀ r, r ≠ .esp → (u.setReg .esp (s₁.gpr .esp)).gpr r = u.gpr r := fun r hr =>
    RegUpd.gpr_setReg_of_ne _ _ hr
  obtain wr₂ : (u.setReg .esp (s₁.gpr .esp)).wr = s₀.wr := by
    rw [RegUpd.wr_setReg, KB.2.2, State.callEntry_wr, L.keep.2.2]
  obtain rd₂ : (u.setReg .esp (s₁.gpr .esp)).rd = s₀.rd := by
    rw [RegUpd.rd_setReg, KB.2.1, State.callEntry_rd, L.keep.2.1]
  obtain me : (u.setReg .esp (s₁.gpr .esp)).mem = u.mem := rfl
  obtain hs₂ : Scr (u.setReg .esp (s₁.gpr .esp)) (ptr s₀ A.sc) size c.dep :=
    L.scr.of_eq (by rw [g₂ _ (by decide), hgpr _ (by decide)]) (by rw [esp₂, esp₁])
      (by rw [wr₂, L.keep.2.2])
  have hcs : ∀ ix ∈ c.consts, sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) ix.1 = ix.2 := hc'
  -- Memory: the working space and the return address below `esp`.
  obtain F₁ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₀.mem s₁.mem :=
    frame_of_outside L.ws List.mem_cons_self
  obtain F₂ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₁.mem s₁.callEntry.mem := by
    rw [esp₁] at fr; exact fr.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp
  obtain F₃ : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₁.callEntry.mem u.mem :=
    frame_of_outside (U.outside fun w hw => ⟨Nat.zero_le _, by have := (hin w hw).2; omega_arith⟩)
      List.mem_cons_self
  obtain WS : Frame [⟨ptr s₀ A.sc, size⟩, below (s₀.gpr .esp) 4] s₀.mem u.mem := (F₁.trans F₂).trans F₃
  have hsc : A.sc ∈ A.idx := List.mem_cons_self
  obtain sv₂ : ∀ rd ∈ Cfg.saved, (u.setReg .esp (s₁.gpr .esp)).mem.readW (off (ptr s₀ A.sc) rd.2) 32 =
      s₀.gpr rd.1 := fun rd hrd => by
    have hlt : rd.2 + 4 ≤ 64 := by revert rd; decide
    rw [me, rdW hlt]; exact L.saved rd hrd
  obtain tb₂ : c.comb.isSome = true →
      (u.setReg .esp (s₁.gpr .esp)).mem.readW (off (ptr s₀ A.sc) Cfg.combPtr) 32 = s₀.gpr .eax := fun ht => by
    rw [me, rdW (d := Cfg.combPtr) (by decide)]; exact L.table ht
  obtain wh₂ : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem (u.setReg .esp (s₁.gpr .esp)).mem := by
    rw [me]
    refine WS.sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_append_left _ hp.wr, fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        below_le_sub (by have := Cfg.stk_ge24 c; omega_arith) hp.sp_lo⟩
  refine ⟨⟨hs₂, esp₂, rd₂, wr₂,
    ⟨hcs (MP, c.C.p) (by simp [Cfg.consts]), hcs (MN, c.C.n) (by simp [Cfg.consts]),
      hcs (ZERO, 0) (by simp [Cfg.consts]), hcs (ONE, 1) (by simp [Cfg.consts]),
      (hcs (ONEP, c.mont 1) (by simp [Cfg.consts])).trans (by simp only [Cfg.mont, Cfg.R, Nat.one_mul]),
      hcs (AP, c.mont c.C.a) (by simp [Cfg.consts]), hcs (B3P, c.mont (3 * c.C.b)) (by simp [Cfg.consts]),
      hcs (GX, c.mont c.C.gx) (by simp [Cfg.consts]), hcs (GY, c.mont c.C.gy) (by simp [Cfg.consts]),
      hcs (R2N, c.R * c.R % c.C.n) (by simp [Cfg.consts]), hcs (ONEN, c.R % c.C.n) (by simp [Cfg.consts]),
      sv₂, tb₂⟩, wh₂, hp.sp_lo⟩,
    by rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) K = sv c (ptr s₀ A.sc) u K from rfl,
      svS (by decide) (by decide)]; exact L.k,
    by rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) D = sv c (ptr s₀ A.sc) u D from rfl,
      svS (by decide) (by decide)]; exact L.d,
    by rw [show sv c (ptr s₀ A.sc) (u.setReg .esp (s₁.gpr .esp)) E = sv c (ptr s₀ A.sc) u E from rfl,
      svS (by decide) (by decide)]; exact L.e,
    hcs (RX, 0) (by simp [Cfg.consts]), hcs (RY, c.mont 1) (by simp [Cfg.consts]),
    hcs (RZ, 0) (by simp [Cfg.consts]), hf,
    fun _ x hx => by rw [me, b0 x hx, svE, L.k], fun h => b1 (tab₁_readsP h), fun h => b2 (tab₂_readsN h),
    fun r hr => ?_, by rw [hrA, me]; exact WS, fun h28 => ?_⟩
  · by_cases he : r = .esp
    · rw [he, esp₂]
    · rw [g₂ r he, hgpr r (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
        rcases h with h | h | h | h | h
        · exact hr (.inl h)
        · exact hr (.inr (.inl h))
        · exact hr (.inr (.inr (.inl h)))
        · exact hr (.inr (.inr (.inr (.inl h))))
        · exact he h), L.keep.1 r (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
        rcases h with h | h | h | h
        · exact hr (.inl h)
        · exact hr (.inr (.inl h))
        · exact hr (.inr (.inr (.inl h)))
        · exact hr (.inr (.inr (.inr (.inr h)))))]
  · obtain hv : (u.setReg .esp (s₁.gpr .esp)).mem.readW (argAddr s₀ A.sc) 32 = arg s₀ A.sc := by
      rw [me, WS.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hp.arg_sc _ hsc
        · exact arg_below4 (hp.sp_fit _ hsc) (by have := Cfg.stk_ge24 c; have := hp.sp_lo; omega_arith)) (by decide)]
      rfl
    obtain he : (u.setReg .esp (s₁.gpr .esp)).gpr .edi = arg s₀ A.sc := by
      have := congrArg (BitVec.setWidth 32) hs₂.edi
      simpa only [ptr, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using this
    refine Point.LadArg.of h28 (by rw [esp₂]; exact hp.sp_lo)
      (by rw [esp₂]; have := hp.sp_fit _ hsc; simp only [Args.ao]; omega_arith) hn (by rw [esp₂]; exact hp.stk_sc)
      (by rw [esp₂, rd₂, wr₂]; exact hp.arg_in _ hsc) (by rw [esp₂, he]; exact hv)
      (by rw [esp₂]; exact hp.arg_sc _ hsc)

/-- The setup and the tables, as the curve has them (`prepareWith`). -/
theorem prep_wp (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hsp : SpOk (c.prepareWith A) c.stk) :
    WP isa (c.prepareWith A) s₀ (St₁ c A s₀ (ptr s₀ A.sc)) := by
  unfold Cfg.prepareWith at hsp ⊢
  split
  · rename_i hcall
    rw [ite_eq_left hcall] at hsp
    exact stage₁C hc hp hst hsp.right
  · rename_i hcall
    rw [ite_eq_right_iff.mpr fun h => absurd h hcall] at hsp
    exact stage₁G (fun h => h) (fun h => h) (fun h => h) hc hp (setupP_ok hc hp hst hsp.left.right.1)
      fun _ h => WP.block_nil h

/-- `prep_wp`, then `rest`. -/
theorem prep_ok (hc : CfgOk c) {s₀ : State} (hp : SetupPre c A s₀)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hsp : SpOk (c.prepareWith A) c.stk) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s, St₁ c A s₀ (ptr s₀ A.sc) s → WP isa rest s Q) :
    WP isa (.seq (c.prepareWith A) rest) s₀ Q :=
  WP.seq (WP.mono (prep_wp hc hp hst hsp) h)

theorem toM_cmont (hc : CfgOk c) (x : Nat) : toM c.C.p (2 ^ (64 * c.n)) (c.mont x) = Fin.ofNat c.C.p x :=
  toM_mont (unitMod_pow_two hc.p_odd _)

theorem mul_zero_pt (P : Point c.C) : Spec.Weierstrass.mul 0 P = .infinity := by
  rw [Spec.Weierstrass.mul]; simp

theorem ladWx_eq (c : Cfg) : ladWx c.ladderCfg c.wk = slW c [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
    T0, T1, T2, T3, T4, T5, TX, TY, TZ, TMP] ++ wkW c := rfl

theorem powWxP_eq (c : Cfg) : powWx c.powP c.wk = slW c [ACC, PT, TMP] ++ wkW c := rfl
theorem powWxN_eq (c : Cfg) : powWx c.powN c.wk = slW c [ACC, PT, TMP] ++ wkW c := rfl

theorem accLen_MP' (c : Cfg) : accLen c.MP' = 16 * c.n + 4 := accLen_eq _
/-- The flag word apart from numbered slots and the accumulator. -/
theorem flag_unch {base : Addr} {l : List Nat} {m m' : Mem}
    (hu : Unch base (slW c l ++ wkW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 32) (hl : FLAG ∉ l) :
    m'.readW (off base (c.sl FLAG)) 32 = m.readW (off base (c.sl FLAG)) 32 := by
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine Unch.readW32 hu (fun w hw => ?_) (by omega_arith)
  rcases List.mem_append.mp hw with hw | hw
  · rcases apart_slW (c := c) hl w hw with h | h
    · exact Or.inl (by omega_arith)
    · exact Or.inr h
  · rcases apart_wk (c := c) (i := FLAG) (by decide) (hn := h7) w hw with h | h
    · exact Or.inl (by omega_arith)
    · exact Or.inr h

/-- A change within the working space, one of the regions `L`. -/
theorem frame_of_unch {L : List Region} {base : Addr} {W : List (Nat × Nat)} {m m' : Mem}
    (hu : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ size) (hin : (⟨base, size⟩ : Region) ∈ L) :
    Frame L m m' := fun x hx => by
  obtain hx' : size ≤ ofs base x := by
    have := hx _ hin; simp only [Region.Contains] at this; simp only [ofs]; omega_arith
  exact hu x (fun w hw => Or.inr (by have := hW w hw; omega_arith))

/-- A hash of `len` bytes is its number without the bits that are not
`e`'s. -/
theorem hashToInt_eq (c : Cfg) (m : Mem) (q : Addr) :
    Spec.Ecdsa.hashToInt c.C (Spec.Ecdsa.bytesAt m q c.C.len) =
      ofBytes (Spec.Ecdsa.bytesAt m q c.C.len) >>> c.sh := by
  simp only [Spec.Ecdsa.hashToInt, length_bytesAt, Cfg.sh]
  split
  · rw [show 8 * c.C.len - Spec.Ecdsa.nBits c.C = 0 by omega_arith, Nat.shiftRight_zero]
  · rfl

end VG.Proof.Ecdsa.X86
