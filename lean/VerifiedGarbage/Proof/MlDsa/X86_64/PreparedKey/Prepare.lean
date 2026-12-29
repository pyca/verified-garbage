module

public import VerifiedGarbage.Impl.MlDsa.X86_64.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTCompute
public import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.MlDsa.X86_64.Lea
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Instrs
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.TopBase
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.X86_64.Round
meta import VerifiedGarbage.Impl.MlDsa.X86_64.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTCompute
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel

/-!
# ML-DSA on x86-64: preparing matrix keys

`prepare P p k` (`Impl/MlDsa/X86_64/PreparedKey.lean`) writes the matrix key of
the key at `rdi`. The layout: `key` (in `r14`) read, `prepared` (in `r12`) and
`scratch` (in `rbx`) written. `r15` is 1 exactly if each entry's seed has 256
coefficients in its first 1008 bytes of output (`Full`), so it is a function of
`ρ`, and then each entry is `RejNTTPoly`'s within that bound, and so within
`maxBounds` (`SP`). Everything is made in `prepared`, after the encoded key is
copied there: the entries of `Â` (`SM` while those just sampled move to their
places, `copyUp_ok`), and then the polynomial of the key before each row, its
transform reduced (`canonAt_ok`; `RP`).

Everything is public but the bytes of the key after `ρ`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify.Prepare

open VG VG.X86_64 VG.Impl.MlDsa.X86_64 VG.Impl.MlDsa.X86_64.Verify VG.Impl.MlDsa.X86_64.PreparedKey
open VG.Impl.MlKem.X86_64 (at_ xb xmov)
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa (KeyKind)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Verify (vRho aSeed t1Hat)
open VG.Proof.MlDsa.Sample (rnFold rejNTT_some)

/-- The size of `scratch` in bytes: more than verification's. -/
abbrev scrLen (_ : Params) : Nat := prepareScratchWords * 8

/-- The encoded key. -/
abbrev key (p : Params) (k : KeyKind) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) (k.len p)

/-- The precondition, with 32 bytes of stack. -/
structure PPre (p : Params) (k : KeyKind) (σ : State) : Prop where
  sp : 32 ≤ (σ.gpr .rsp).toNat
  rd : σ.rd = [⟨σ.gpr .rdi, k.len p⟩]
  wr : σ.wr = [⟨σ.gpr .rsi, keyB p k⟩, ⟨σ.gpr .rdx, scrLen p⟩]
  d1 : Region.Disjoint ⟨σ.gpr .rdi, k.len p⟩ ⟨σ.gpr .rsi, keyB p k⟩
  d2 : Region.Disjoint ⟨σ.gpr .rdi, k.len p⟩ ⟨σ.gpr .rdx, scrLen p⟩
  d3 : Region.Disjoint ⟨σ.gpr .rsi, keyB p k⟩ ⟨σ.gpr .rdx, scrLen p⟩
  r1 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdi, k.len p⟩
  r2 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rsi, keyB p k⟩
  r3 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdx, scrLen p⟩
  k1 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rdi, k.len p⟩
  k2 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rsi, keyB p k⟩
  k3 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rdx, scrLen p⟩
  n1 : (σ.gpr .rdi).toNat + k.len p ≤ 2 ^ 64
  n2 : (σ.gpr .rsi).toNat + keyB p k ≤ 2 ^ 64
  n3 : (σ.gpr .rdx).toNat + scrLen p ≤ 2 ^ 64

/-- What two runs agree on: the pointers, and `ρ`. -/
def PPub (p : Params) (k : KeyKind) (σ₁ σ₂ : State) : Prop :=
  σ₁.gpr .rdi = σ₂.gpr .rdi ∧ σ₁.gpr .rsi = σ₂.gpr .rsi ∧ σ₁.gpr .rdx = σ₂.gpr .rdx ∧
    σ₁.gpr .rsp = σ₂.gpr .rsp ∧ vRho (key p k σ₁) = vRho (key p k σ₂)

/-! ## The layout -/

abbrev pR (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.r14, k.len p)]
abbrev pW (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.r12, keyB p k), (.rbx, scrLen p)]
abbrev pB (p : Params) (k : KeyKind) : List (Reg × Nat) := pR p k ++ pW p k

/-- What holds throughout a run from `σ`. -/
structure TQ (σ s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbx : s.gpr .rbx = σ.gpr .rdx
  r14 : s.gpr .r14 = σ.gpr .rdi
  r12 : s.gpr .r12 = σ.gpr .rsi
  r13 : s.gpr .r13 = σ.gpr .rdx
  saved : ∀ j < 6, s.mem.readW (pa s (sc (oSV + 8 * j))) 64 = σ.gpr (savedReg j)
  /-- `rbp` is never written. -/
  bp : s.gpr .rbp = σ.gpr .rbp
  ret : s.mem.readW (σ.gpr .rsp) 64 = σ.mem.readW (σ.gpr .rsp) 64

/-- What holds once the encoded key is in `prepared`. -/
structure TP (p : Params) (k : KeyKind) (σ s : State) : Prop extends TQ σ s where
  key : bytesAt s.mem (pa s (.r12, 0)) (k.len p) = Prepare.key p k σ

theorem small_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ b ∈ pB p k, b.2 < 2 ^ 31 := by decide

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem TQ.lay {σ s : State} (hv : PPre p k σ) (h : TQ σ s) : Lay (pR p k) (pW p k) s := by
  have mem : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr =>
    ⟨r, by rw [h.rd, h.wr]; exact hr, Region.contains_self _ _⟩
  refine ⟨small_all p hp k (mem_kinds k), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h.rsp]; exact hv.sp⟩
  · intro b hb b' hb' hne hw
    simp only [pR, pW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    rcases hb with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      simp only [wRegs, List.mem_singleton, ne_eq, not_true_eq_false, reduceCtorEq, or_self] at hne hw <;>
      simp only [h.rbx, h.r14, h.r12]
    exacts [hv.d2, hv.d3, hv.d2.symm, hv.d3.symm]
  all_goals
    intro b hb
    simp only [pR, pW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.rsp]
    exacts [hv.k1, hv.k2, hv.k3]
  · rcases hb with rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12]
    exacts [hv.n1, hv.n2, hv.n3]
  · rcases hb with rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12]
    · exact mem ⟨σ.gpr .rdi, k.len p⟩ (by rw [hv.rd]; simp)
    · exact mem ⟨σ.gpr .rsi, keyB p k⟩ (by rw [hv.wr]; simp)
    · exact mem ⟨σ.gpr .rdx, scrLen p⟩ (by rw [hv.wr]; simp)
  · rcases hb with rfl | rfl
    · exact ⟨_, by rw [h.wr, hv.wr, h.r12]; simp, Region.contains_self _ _⟩
    · exact ⟨_, by rw [h.wr, hv.wr, h.rbx]; simp, Region.contains_self _ _⟩
  · rcases hb with rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.rsp]
    exacts [hv.r1, hv.r2, hv.r3]
  · rcases hb with rfl | rfl | rfl <;> simp only [bases, List.mem_cons, true_or, or_true]

omit hp in
/-- A piece that writes `ws` keeps `TQ`. -/
def tpChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 6).all (fun j => keepB (pB p k) ws (sc (oSV + 8 * j)) 8) && ws.all (fun w => inB (pB p k) w.1 w.2)

omit hp in
/-- A piece that writes `ws` keeps `TP`. -/
def tsChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  tpChk p k ws && keepB (pB p k) ws (.r12, 0) (k.len p)

theorem TQ.step {σ s s' : State} (hv : PPre p k σ) (h : TQ σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hc : tpChk p k ws = true) : TQ σ s' := by
  have L := h.lay hp hv
  simp only [tpChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hsv, hin⟩ := hc
  refine ⟨hP.rd.trans h.rd, hP.wr.trans h.wr, hP.rsp.trans h.rsp, (hP.bs .rbx (by decide)).trans h.rbx,
    (hP.bs .r14 (by decide)).trans h.r14, (hP.bs .r12 (by decide)).trans h.r12, (hP.bs .r13 (by decide)).trans h.r13,
    fun j hj => by rw [L.keepW hP (hsv j hj)]; exact h.saved j hj, hP.bp.trans h.bp, ?_⟩
  have := L.keepRet hP hin
  rw [h.rsp] at this
  rw [this, h.ret]

theorem TP.stepS {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hc : tsChk p k ws = true) : TP p k σ s' := by
  simp only [tsChk, Bool.and_eq_true] at hc
  exact ⟨h.toTQ.step hp hv hP hc.1, ((h.lay hp hv).keepBytes hP hc.2).trans h.key⟩

omit hp in
theorem TP.keySlice {σ s : State} (h : TP p k σ s) {off len : Nat} (hl : off + len ≤ k.len p) :
    bytesAt s.mem (pa s (.r12, off)) len = ((Prepare.key p k σ).drop off).take len := by
  rw [← h.key, pa, pa, BitVec.add_zero, Proof.MlKem.bytesAt_slice _ _ hl]

end

/-! ## The prologue, the encoded key and the epilogue -/

/-- After the prologue. -/
structure Pro0 (p : Params) (k : KeyKind) (σ s : State) : Prop where
  q : TQ σ s
  key : bytesAt s.mem (pa s (.r14, 0)) (k.len p) = Prepare.key p k σ
  r15 : s.gpr .r15 = flag True

/-- What copying the encoded key needs. -/
def keyChk (p : Params) (k : KeyKind) : Bool :=
  decide (0 < k.len p ∧ k.len p % 16 = 0) && decide (k.len p < 2 ^ 31) && inB (pB p k) (.r14, 0) (k.len p) &&
    inB (pW p k) (.r12, 0) (k.len p) && tpChk p k [((.r12, 0), k.len p)]

theorem keyChk_all : ∀ p ∈ params, ∀ k ∈ kinds, keyChk p k = true := by decide +kernel

theorem scr_big {p : Params} (hp : p ∈ params) : 896 ≤ scrLen p := by revert p; decide

theorem savedIn_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 6, inB (pB p k) (sc (oSV + 8 * j)) 8 = true := by decide +kernel

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem pro_ok {σ : State} (hv : PPre p k σ) :
    WP isa (.block PreparedKey.pro) σ fun s => Pro0 p k σ s := by
  have hb := scr_big hp
  have hS : ⟨σ.gpr .rdx, scrLen p⟩ ∈ σ.wr := by rw [hv.wr]; simp
  have hsl : scrLen p < 2 ^ 64 := by
    have := small_all p hp k (mem_kinds k) (.rbx, scrLen p) (by simp); simp only at this; omega_using [this]
  have c : ∀ o, o + 8 ≤ scrLen p → (⟨σ.gpr .rdx, scrLen p⟩ : Region).Contains (σ.gpr .rdx + BitVec.ofNat 64 o) 8 :=
    fun o ho => contains_offset' ho hsl
  have w : ∀ o, o + 8 ≤ scrLen p → InRegions σ.wr (σ.gpr .rdx + BitVec.ofNat 64 o) 8 := fun o ho => ⟨_, hS, c o ho⟩
  have w0 := w 840 (by omega_using [hb]); have w1 := w 848 (by omega_using [hb]); have w2 := w 856 (by omega_using [hb])
  have w3 := w 864 (by omega_using [hb]); have w4 := w 872 (by omega_using [hb]); have w5 := w 880 (by omega_using [hb])
  rw [show PreparedKey.pro = [.mov .rcx (.reg .rdx), .store (at_ .rcx 840) .rbx, .store (at_ .rcx 848) .r14,
    .store (at_ .rcx 856) .r12, .store (at_ .rcx 864) .r13, .store (at_ .rcx 872) .rbp, .store (at_ .rcx 880) .r15,
    .mov .rbx (.reg .rcx), .mov .r14 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx), .mov32 .r15 (.imm 1)] from rfl]
  refine WP.mono (WP.keep [.rcx, .rbx, .r14, .r12, .r13, .r15] (Q := fun s =>
    s.mem = (((((σ.mem.writeW (σ.gpr .rdx + BitVec.ofNat 64 840) (σ.gpr .rbx)).writeW
      (σ.gpr .rdx + BitVec.ofNat 64 848) (σ.gpr .r14)).writeW (σ.gpr .rdx + BitVec.ofNat 64 856) (σ.gpr .r12)).writeW
      (σ.gpr .rdx + BitVec.ofNat 64 864) (σ.gpr .r13)).writeW (σ.gpr .rdx + BitVec.ofNat 64 872) (σ.gpr .rbp)).writeW
      (σ.gpr .rdx + BitVec.ofNat 64 880) (σ.gpr .r15) ∧
    s.gpr .rbx = σ.gpr .rdx ∧ s.gpr .r14 = σ.gpr .rdi ∧ s.gpr .r12 = σ.gpr .rsi ∧ s.gpr .r13 = σ.gpr .rdx ∧
    s.gpr .r15 = 1)
    (by xrun [w0, w1, w2, w3, w4, w5]) (by decide)) fun s ⟨⟨hm, hbx, h14, h12, h13, h15⟩, K⟩ => ?_
  have hf : Frame [⟨σ.gpr .rdx, scrLen p⟩] σ.mem s.mem := by
    rw [hm]
    exact ((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 840 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 848 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 856 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 864 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 872 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 880 (by omega_using [hb]))
  refine ⟨⟨K.2.1, K.2.2, K.gpr (by decide), hbx, h14, h12, h13, fun j hj => ?_, K.gpr (by decide), ?_⟩, ?_, h15⟩
  · simp only [pa, hbx, hm]
    exact stores_read σ.mem (σ.gpr .rdx) (fun j => σ.gpr (savedReg j)) j hj
  · exact hf.readW (Region.contains_self _ _) (by simpa using hv.r3) (by decide)
  · rw [pa, h14, show σ.gpr .rdi + BitVec.ofNat 64 0 = σ.gpr .rdi from BitVec.add_zero _]
    exact Proof.MlKem.bytesAt_frame hf (by simpa using hv.d2) (by have := hv.n1; omega_using [this])

theorem copyKey_ok {σ s : State} (hv : PPre p k σ) (h : Pro0 p k σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (.r12, 0) (.r14, 0) (k.len p)) s fun s' => TP p k σ s' ∧ s'.gpr .r15 = flag True := by
  have hc := keyChk_all p hp k (mem_kinds k)
  simp only [keyChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  have L := h.q.lay hp hv
  have hd : Region.Disjoint ⟨pa s (.r14, 0), k.len p⟩ ⟨pa s (.r12, 0), k.len p⟩ := by
    have : k.len p + 8 ≤ keyB p k := MatrixKey.len_le p (k.len p)
    simp only [pa, h.q.r14, h.q.r12, BitVec.add_zero]
    exact hv.d1.sub_right (by
      have := Offset.sub_base (σ.gpr .rsi) (d := 0) (n := k.len p) (k := keyB p k) (by omega_using [this])
      rwa [BitVec.add_zero] at this)
  refine WP.mono (Sign.copy_ok (.r12, 0) (.r14, 0) (k.len p) c0 c1 (by decide) (by decide) (by decide) s (L.inR c2) (L.inW c3)
    hd) fun s₁ ⟨hcp, hfr, K⟩ => ?_
  have hP₁ : PPostB s s₁ [((.r12, 0), k.len p)] := postB_of_keep K (by decide) (by simpa using hfr)
  refine ⟨⟨h.q.step hp hv hP₁ c4, ?_⟩, (K.gpr (by decide)).trans h.r15⟩
  rw [hP₁.pa (show Reg.r12 ∈ bases by decide), hcp]
  exact h.key

theorem epi_ok {σ s : State} (hv : PPre p k σ) (h : TP p k σ s) :
    WP isa (.block epi) s fun s' => s'.mem = s.mem ∧ gprPreserved σ s' := by
  have L := h.lay hp hv
  have e : ∀ j < 6, s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * j)) 64 = σ.gpr (savedReg j) :=
    fun j hj => h.saved j hj
  have hin : ∀ j < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * j))) 8 := by
    have hk := savedIn_all p hp k (mem_kinds k)
    exact fun j hj => L.inR (hk j hj)
  have i : ∀ j < 6, InRegions (s.rd ++ s.wr) (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * j)) 8 := hin
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have i0 := i 0 (by decide); have i1 := i 1 (by decide); have i2 := i 2 (by decide)
  have i3 := i 3 (by decide); have i4 := i 4 (by decide); have i5 := i 5 (by decide)
  rw [show savedReg 0 = .rbx from rfl] at e0; rw [show savedReg 1 = .r14 from rfl] at e1
  rw [show savedReg 2 = .r12 from rfl] at e2; rw [show savedReg 3 = .r13 from rfl] at e3
  rw [show savedReg 4 = .rbp from rfl] at e4; rw [show savedReg 5 = .r15 from rfl] at e5
  simp only [Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 i0 i1 i2 i3 i4 i5
  rw [epi_eq]
  refine WP.mono (WP.keep [.rax, .r15, .r13, .r12, .r14, .rbx] (Q := fun s' =>
    s'.gpr .r15 = σ.gpr .r15 ∧
    s'.gpr .r13 = σ.gpr .r13 ∧ s'.gpr .r12 = σ.gpr .r12 ∧ s'.gpr .r14 = σ.gpr .r14 ∧
    s'.gpr .rbx = σ.gpr .rbx ∧ s'.mem = s.mem) (by xrun [i0, i1, i2, i3, i5, e0, e1, e2, e3, e5]) (by decide))
    fun s' ⟨⟨h15, h13, h12, h14, hbx, hm⟩, K⟩ => ⟨hm, fun r hr => ?_, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hbx, by rw [K.gpr (by decide), h.bp], by rw [K.gpr (by decide), h.rsp], h12, h13, h14, h15]
  · rw [hm]; exact h.ret

end

/-! ## Copies that overlap -/

theorem upSub_ok (s : State) : WP isa (.block [.alu .sub .rdi (.imm 64)]) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .rdi = s.gpr .rdi - 64) ∧ Keep [.rdi] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun
  exact congrArg (s.gpr .rdi - ·) (by decide)

theorem upEnd_ok (s : State) : WP isa (.block [.alu .sub .rcx (.imm 1)]) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧ Keep [.rcx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun

theorem upPair_ok {δ i : Nat} (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (16 * i)) 16)
    (h1 : InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 (δ + 16 * i)) 16) :
    WP isa (.block [.movdquLoad .xmm0 (at_ .rdi (16 * i)), .movdquStore (at_ .rdi (δ + 16 * i)) .xmm0]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 (δ + 16 * i)) (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (16 * i)) 128) ∧
      Keep [] s s' := by
  refine WP.keep _ ?_ (by rfl)
  vrunm [h0, h1]

/-- The first `m` registers of the 64 bytes at `64 i`, of a copy of `n` bytes from `S` to `δ` on, after
the bytes that follow them. -/
theorem upPairs_ok {S : Addr} {δ n i : Nat} (hδ : 64 ≤ δ) (hi : 64 * i + 64 ≤ n) (hn : δ + n < 2 ^ 31) {s₀ s : State}
    (hrd : InRegions (s₀.rd ++ s₀.wr) S n) (hwr : InRegions s₀.wr (S + BitVec.ofNat 64 δ) n)
    (hdi : s.gpr .rdi = S + BitVec.ofNat 64 (64 * i)) (kk : Keep [.rcx, .rdi] s₀ s)
    (hf : Frame [⟨S + BitVec.ofNat 64 δ + BitVec.ofNat 64 (64 * i), n - 64 * i⟩] s₀.mem s.mem)
    (hc : ∀ j < n, 64 * i + 64 ≤ j → s.mem (S + BitVec.ofNat 64 δ + BitVec.ofNat 64 j) = s₀.mem (S + BitVec.ofNat 64 j)) :
    ∀ m ≤ 4, WP isa (.block ((List.range m).flatMap fun i => [.movdquLoad .xmm0 (at_ .rdi (16 * i)),
      .movdquStore (at_ .rdi (δ + 16 * i)) .xmm0])) s fun s' =>
      Frame [⟨S + BitVec.ofNat 64 δ + BitVec.ofNat 64 (64 * i), n - 64 * i⟩] s₀.mem s'.mem ∧
        (∀ j < n, 64 * i + 64 ≤ j ∨ (64 * i ≤ j ∧ j < 64 * i + 16 * m) →
          s'.mem (S + BitVec.ofNat 64 δ + BitVec.ofNat 64 j) = s₀.mem (S + BitVec.ofNat 64 j)) ∧ Keep [] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    exact WP.block_nil ⟨hf, fun j hj h => hc j hj (by omega_using [h]), Keep.refl _ _⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (upPairs_ok hδ hi hn hrd hwr hdi kk hf hc m (by omega_using [hm])) fun s1 ⟨hf1, hc1, k1⟩ => ?_
    have ed : s1.gpr .rdi + BitVec.ofNat 64 (δ + 16 * m) = S + BitVec.ofNat 64 δ + BitVec.ofNat 64 (16 * (4 * i + m)) := by
      rw [k1.gpr (by simp), hdi, off_add, off_add, show 64 * i + (δ + 16 * m) = δ + 16 * (4 * i + m) by omega_using []]
    have es : s1.gpr .rdi + BitVec.ofNat 64 (16 * m) = S + BitVec.ofNat 64 (16 * (4 * i + m)) := by
      rw [k1.gpr (by simp), hdi, off_add, show 64 * i + 16 * m = 16 * (4 * i + m) by omega_using []]
    have hb : 16 * (4 * i + m) + 16 ≤ n := by omega_using [hi, hm]
    refine WP.mono (upPair_ok s1
      (by rw [k1.2.1, k1.2.2, kk.2.1, kk.2.2, es]; exact Arith.inRegions_off hrd hb (by omega_using [hn]))
      (by rw [k1.2.2, kk.2.2, ed]; exact Arith.inRegions_off hwr hb (by omega_using [hn]))) fun s2 ⟨hm2, k2⟩ =>
        ⟨?_, fun j hj h => ?_, k1.trans k2⟩
    · rw [hm2, ed]
      exact hf1.writeW (List.mem_singleton_self _) _
        (Offset.contains _ (by omega_using []) (by omega_using [hi, hm]) (by omega_using [hn, hi]))
    · rw [hm2, ed, es, Arith.copy_byte _ _ _ _ (by omega_using [hn, hj]) (by omega_using [hn, hb])]
      split
      · rename_i h'
        refine hf1.bytes (R := ⟨S, 64 * i + 64⟩) (fun r hr => ?_) (show 64 * i + 64 ≤ 2 ^ 64 by omega_using [hi, hn])
          (show j < 64 * i + 64 by omega_using [h', hm])
        rw [List.mem_singleton.mp hr, off_add]
        exact Offset.base_disjoint _ (by omega_using [hδ]) (by omega_using [hn, hi])
      · rename_i h'
        exact hc1 j hj (by omega_using [h, h'])

/-- A copy of `n` bytes from `S` to `δ` on. -/
theorem upLoop_ok {S : Addr} {δ n N : Nat} (hδ : 64 ≤ δ) (N0 : 0 < N) (eN : 64 * N = n) (hn : δ + n < 2 ^ 31) {s : State}
    (hdi : s.gpr .rdi = S + BitVec.ofNat 64 n) (hcx : s.gpr .rcx = BitVec.ofNat 64 N)
    (hrd : InRegions (s.rd ++ s.wr) S n) (hwr : InRegions s.wr (S + BitVec.ofNat 64 δ) n) :
    WP isa (.loop (.block (upBody δ)) .ne) s fun s' =>
      (∀ j < n, s'.mem (S + BitVec.ofNat 64 δ + BitVec.ofNat 64 j) = s.mem (S + BitVec.ofNat 64 j)) ∧
        Frame [⟨S + BitVec.ofNat 64 δ, n⟩] s.mem s'.mem ∧ Keep [.rcx, .rdi] s s' := by
  refine WP.mono (wp_countdown (cnt := .rcx) (N := N) (by omega_using [hn, eN]) N0 (fun k s' =>
      s'.gpr .rdi = S + BitVec.ofNat 64 (64 * (N - k)) ∧
      Frame [⟨S + BitVec.ofNat 64 δ + BitVec.ofNat 64 (64 * (N - k)), n - 64 * (N - k)⟩] s.mem s'.mem ∧
      (∀ j < n, 64 * (N - k) ≤ j → s'.mem (S + BitVec.ofNat 64 δ + BitVec.ofNat 64 j) = s.mem (S + BitVec.ofNat 64 j)) ∧
      Keep [.rcx, .rdi] s s')
    (fun k hk s' ⟨hdi, hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [Nat.sub_zero, eN]; exact hdi, Frame.refl _ _, fun j hj h => absurd h (by omega_using [hj, eN]), Keep.refl _ _⟩ hcx)
    fun s' ⟨_, hf, hc, kk⟩ => ⟨fun j hj => hc j hj (by omega_using []), ?_, kk⟩
  · obtain ⟨i, hi⟩ : ∃ i, N - k = i + 1 := ⟨N - k - 1, by omega_using [hk]⟩
    rw [hi] at hdi hf hc
    rw [show N - (k + 1) = i by omega_using [hi]]
    have hb : 64 * i + 64 ≤ n := by omega_using [hi, eN]
    rw [upBody, List.cons_append, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (upSub_ok s') fun s1 ⟨⟨hm1, hdi1⟩, k1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (upPairs_ok (s₀ := s) hδ hb hn hrd hwr
      (by rw [hdi1, hdi, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _)
      ((kk.trans k1).mono (by decide)) (by
        rw [hm1]
        refine hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
        rw [List.mem_singleton.mp hr]
        exact Offset.sub _ (by omega_using []) (by omega_using [hb]))
      (fun j hj h => by rw [hm1]; exact hc j hj (by omega_using [h])) 4 (Nat.le_refl _)) fun s2 ⟨hf2, hc2, k2⟩ =>
      WP.mono (upEnd_ok s2) fun s3 ⟨⟨hm3, hcx3, hz3⟩, k3⟩ => ?_
    have g : ∀ r, r ≠ .rdi → s2.gpr r = s'.gpr r := fun r hr => by rw [k2.gpr (by simp), k1.gpr (by simpa using hr)]
    refine ⟨⟨?_, by rw [hm3]; exact hf2, fun j hj h => by rw [hm3]; exact hc2 j hj (by omega_using [h]),
      (((kk.trans k1).trans k2).trans k3).mono (by decide)⟩, by rw [hcx3, g _ (by decide)], by rw [hz3, g _ (by decide)]⟩
    rw [k3.gpr (by decide), k2.gpr (by simp), hdi1, hdi, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  · rw [Nat.sub_self, Nat.mul_zero, Nat.sub_zero] at hf
    rwa [show S + BitVec.ofNat 64 δ + BitVec.ofNat 64 0 = S + BitVec.ofNat 64 δ from BitVec.add_zero _] at hf

/-- What `copyUp` needs of the layout. -/
def upChk (bs wbs : List (Reg × Nat)) (src : Ptr) (δ n : Nat) : Bool :=
  inB bs src n && inB wbs (src.1, src.2 + δ) n && decide (64 ≤ δ ∧ 0 < n ∧ n % 64 = 0 ∧ src.2 + δ + n < 2 ^ 31)

theorem copyUp_ok {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {src : Ptr} {δ n : Nat}
    (hc : upChk (rbs ++ wbs) wbs src δ n = true) :
    WP isa (copyUp src δ n) s fun s' => PPostB s s' [((src.1, src.2 + δ), n)] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      bytesAt s'.mem (pa s (src.1, src.2 + δ)) n = bytesAt s.mem (pa s src) n := by
  simp only [upChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, h64, h0, hm, hl⟩ := hc
  have ed : pa s (src.1, src.2 + δ) = pa s src + BitVec.ofNat 64 δ := (off_add _ _ _).symm
  have hw := L.inW c2
  rw [ed] at hw ⊢
  have eN : 64 * (n / 64) = n := by omega_using [hm]
  unfold copyUp Impl.MlDsa.X86_64.Sign.lea
  refine WP.seq (WP.mono (WP.keep [.rdi, .rcx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = s.gpr src.1 + BitVec.ofNat 64 (src.2 + n) ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / 64))
    (by xrun [sx_ofNat (show src.2 + n < 2 ^ 31 by omega_using [hl]), List.cons_append, List.nil_append,
      sw_ofNat (show n / 64 < 2 ^ 32 by omega_using [hl])])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hcx1⟩, k1⟩ => ?_)
  refine WP.mono (upLoop_ok (S := pa s src) h64 (by omega_using [h0, hm]) eN (by omega_using [hl])
    (by rw [hdi1]; exact (off_add _ _ _).symm) hcx1 (by rw [k1.2.1, k1.2.2]; exact L.inR c1) (by rw [k1.2.2]; exact hw))
    fun s' ⟨hc, hf, kk⟩ => ?_
  have K : Keep [.rdi, .rcx] s s' := (k1.trans kk).mono (by decide)
  refine ⟨postB_of_keep K (by decide) ?_, K.gpr (by decide), ?_⟩
  · simp only [List.map_cons, List.map_nil, toR, ed]
    rw [← hm1]; exact hf
  · simp only [bytesAt]
    exact List.map_congr_left fun i hi => by rw [hc i (List.mem_range.mp hi), hm1]

/-! ## `Â` -/

theorem res_full (m : Mem) (a : Addr) :
    (Rej8.rej8Res m a = 1 ∧ ∀ j < 8, Full (seed4 m a j)) ∨ (Rej8.rej8Res m a = 0 ∧ ∃ j < 8, ¬ Full (seed4 m a j)) := by
  unfold Rej8.rej8Res
  by_cases h : ((List.range 8).all fun j => (rnFold [] (G (seed4 m a j) 1008)).length == 256) = true
  · refine .inl ⟨ite_eq_left h, fun j hj => ?_⟩
    have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    exact beq_iff_eq.mp this
  · refine .inr ⟨ite_eq_right h, ?_⟩
    by_contra hn
    exact h (List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr (Decidable.byContradiction fun hj' =>
      hn ⟨j, List.mem_range.mp hj, hj'⟩))

/-- While `ρ` is copied to the seeds. -/
structure RhoP (p : Params) (k : KeyKind) (j : Nat) (σ s : State) : Prop where
  t : TP p k σ s
  rho : ∀ i < j, bytesAt s.mem (pa s (sc (oSB8 + 34 * i))) 32 = vRho (Prepare.key p k σ)
  r15 : s.gpr .r15 = flag True

/-- After the first `e` entries of `Â`. -/
structure SP (p : Params) (k : KeyKind) (e : Nat) (σ s : State) : Prop where
  t : TP p k σ s
  rho : ∀ i < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * i))) 32 = vRho (Prepare.key p k σ)
  r15 : s.gpr .r15 = flag (AllF p (Prepare.key p k σ) e)
  val : AllF p (Prepare.key p k σ) e → ∀ e' < e, PolyIs s.mem (pa s (eP p k e')) (ent (eSeed p (Prepare.key p k σ) e'))

/-- After the first `d` entries, and the bytes of the first `j` seeds, for the entries from `e`. -/
structure GP (p : Params) (k : KeyKind) (e d j : Nat) (σ s : State) : Prop where
  sp : SP p k d σ s
  done : ∀ i < j, bytesAt s.mem (pa s (sc (oSB8 + 34 * i))) 34 = eSeed p (Prepare.key p k σ) (e + i)

/-- What copying `ρ` to seed `j` needs. -/
def rhoChk (p : Params) (k : KeyKind) (j : Nat) : Bool :=
  sepB (pB p k) (.r12, 0) 32 (sc (oSB8 + 34 * j)) 32 && inB (pW p k) (sc (oSB8 + 34 * j)) 32 &&
    tsChk p k [(sc (oSB8 + 34 * j), 32)] && decide (32 ≤ k.len p) &&
    (List.range j).all (fun i => keepB (pB p k) [(sc (oSB8 + 34 * j), 32)] (sc (oSB8 + 34 * i)) 32)

theorem rhoChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 8, rhoChk p k j = true := by decide +kernel

/-- What the writes `ws` keep of `SP`, for the first `e` entries. -/
def spChk (p : Params) (k : KeyKind) (e : Nat) (ws : List (Ptr × Nat)) : Bool :=
  tsChk p k ws && (List.range 8).all (fun i => keepB (pB p k) ws (sc (oSB8 + 34 * i)) 32) &&
    (List.range e).all (fun e' => keepB (pB p k) ws (eP p k e') 1024)

/-- What setting the bytes of seed `j` needs. -/
def slotPChk (p : Params) (k : KeyKind) (j : Nat) : Bool :=
  inB (pW p k) (sc (oSB8 + 34 * j + 32)) 1 && inB (pW p k) (sc (oSB8 + 34 * j + 33)) 1 &&
    spChk p k (p.k * p.ℓ) (wsS j) &&
    (List.range j).all (fun i => keepB (pB p k) (wsS j) (sc (oSB8 + 34 * i)) 34)

theorem slotPChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 8, slotPChk p k j = true := by decide +kernel

/-- After the sampler of the eight entries from `e`, of which those from `e + m` on are in their places. -/
structure SM (p : Params) (k : KeyKind) (e m : Nat) (σ s : State) : Prop where
  t : TP p k σ s
  rho : ∀ i < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * i))) 32 = vRho (Prepare.key p k σ)
  r15 : s.gpr .r15 = flag (AllF p (Prepare.key p k σ) (e + 8))
  val : AllF p (Prepare.key p k σ) (e + 8) → ∀ e' < e, PolyIs s.mem (pa s (eP p k e')) (ent (eSeed p (Prepare.key p k σ) e'))
  new : AllF p (Prepare.key p k σ) (e + 8) → ∀ j < 8,
    PolyIs s.mem (pa s (if m ≤ j then eP p k (e + j) else nP p k e j)) (ent (eSeed p (Prepare.key p k σ) (e + j)))

/-- What sampling the eight entries from `e` writes. -/
abbrev wsG (p : Params) (k : KeyKind) (e : Nat) : List (Ptr × Nat) := [(eP p k e, 8192), (sc oSS, 9216)]

/-- Where the run of entries that `moveRun p k e s` moves ends. -/
abbrev runB (p : Params) (e s : Nat) : Nat := min 8 (runA p e s)

/-- What `moveRun p k e s` writes. -/
abbrev wsM (p : Params) (k : KeyKind) (e s : Nat) : List (Ptr × Nat) :=
  [((.r12, (nP p k e (runA p e s)).2 + 1024 * s), 1024 * (runB p e (s + 1) - runA p e s))]

/-- What `moveRun p k e s` needs. -/
def moveChk (p : Params) (k : KeyKind) (e s : Nat) : Bool :=
  (taint.check (X86_64.Taint.ofRegs [.r12]) (moveRun p k e s)
      (VG.Taint.hintOf taint (X86_64.Taint.ofRegs [.r12]) (moveRun p k e s))).isSome &&
    (decide (8 ≤ runA p e s) ||
      upChk (pB p k) (pW p k) (nP p k e (runA p e s)) (1024 * s) (1024 * (runB p e (s + 1) - runA p e s)) &&
        spChk p k e (wsM p k e s) &&
        (List.range 8).all fun j =>
          if runA p e s ≤ j ∧ j < runB p e (s + 1) then
            decide ((eP p k (e + j)).2 = (nP p k e (runA p e s)).2 + 1024 * s + 1024 * (j - runA p e s))
          else keepB (pB p k) (wsM p k e s) (if runB p e (s + 1) ≤ j then eP p k (e + j) else nP p k e j) 1024)

/-- What the eight entries from `e` need. -/
def grpChk (p : Params) (k : KeyKind) (e : Nat) : Bool :=
  rej8Chk (pB p k) (pW p k) (eP p k e) (sc oSS) && inB (pB p k) (eP p k e) 8192 &&
    inB (pW p k) (eP p k e) 8192 && spChk p k e (wsG p k e) && decide (e + 8 ≤ p.k * p.ℓ) &&
    moveChk p k e 2 && moveChk p k e 1 && decide (8 ≤ runA p e 3) &&
    (List.range 8).all fun j => decide (runB p e 1 ≤ j) || decide ((eP p k (e + j)).2 = (nP p k e j).2)

theorem grpChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ g < p.k * p.ℓ / 8, grpChk p k (8 * g) = true := by decide +kernel
theorem grpTail_all : ∀ p ∈ params, ∀ k ∈ kinds, grpChk p k (p.k * p.ℓ - 8) = true := by decide +kernel

theorem spChk_spec {p : Params} {k : KeyKind} {e : Nat} {ws : List (Ptr × Nat)} (h : spChk p k e ws = true) :
    tsChk p k ws = true ∧ (∀ i < 8, keepB (pB p k) ws (sc (oSB8 + 34 * i)) 32 = true) ∧
      ∀ e' < e, keepB (pB p k) ws (eP p k e') 1024 = true := by
  simp only [spChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ)
include hp hv

theorem rho_ok {j : Nat} (hj : j < 8) {s : State} (h : RhoP p k j σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r12, 0) 32) s (RhoP p k (j + 1) σ) := by
  have hc := rhoChk_all p hp k (mem_kinds k) j hj
  simp only [rhoChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have L := h.t.lay hp hv
  refine WP.mono (Sign.copy_ok (sc (oSB8 + 34 * j)) (.r12, 0) 32 (by decide) (by decide)
    (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) s (L.inR (sepB_spec c1).1)
    (L.inW c2) (L.disj c1)) fun s₁ ⟨hcp, hfr, K⟩ => ?_
  have hP₁ : PPostB s s₁ [(sc (oSB8 + 34 * j), 32)] := postB_of_keep K (by decide) (by simpa using hfr)
  refine ⟨h.t.stepS hp hv hP₁ c3, fun i hi => ?_, by rw [K.gpr (by decide), h.r15]⟩
  rcases (by omega_using [hi] : i < j ∨ i = j) with hi | rfl
  · rw [L.keepBytes hP₁ (c5 i hi), h.rho i hi]
  · rw [hP₁.pa (show Reg.rbx ∈ bases by decide), hcp, h.t.keySlice c4, List.drop_zero]
    rfl

theorem rhos_ok {s : State} (h : TP p k σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa PreparedKey.rhos s (SP p k 0 σ) :=
  WP.mono (seqR_ok (I := fun j s => RhoP p k j σ s) 8 0 (fun j _ hj _ r => rho_ok hp hv (by omega_using [hj]) r) s
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), h15⟩) fun _ r =>
    ⟨r.t, r.rho, r.r15.trans (flag_congr ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem SP.keep {e : Nat} {s s' : State} (h : SP p k e σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : spChk p k e ws = true) : SP p k e σ s' := by
  obtain ⟨c1, c2, c3⟩ := spChk_spec hc
  have L := h.t.lay hp hv
  exact ⟨h.t.stepS hp hv hP c1, fun i hi => by rw [L.keepBytes hP (c2 i hi), h.rho i hi], h15.trans h.r15,
    fun hA e' he' => L.keepPoly hP (c3 e' he') (h.val hA e' he')⟩

omit hp hv in
theorem spChk_mono {e d : Nat} {ws : List (Ptr × Nat)} (hd : d ≤ e) (h : spChk p k e ws = true) : spChk p k d ws = true := by
  simp only [spChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢
  exact ⟨h.1, fun e' he' => h.2 e' (by omega_using [hd, he'])⟩

theorem slot_ok {e d j : Nat} (hj : j < 8) (he : e + j < p.k * p.ℓ) (hd : d ≤ p.k * p.ℓ) {s : State}
    (h : GP p k e d j σ s) : WP isa (.block (setSR p e j)) s (GP p k e d (j + 1) σ) := by
  have hkl := kl_le p hp
  obtain ⟨hr, hc⟩ := entry_lt hp he
  have hck := slotPChk_all p hp k (mem_kinds k) j hj
  simp only [slotPChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hck
  obtain ⟨⟨⟨h32, h33⟩, h3⟩, hk⟩ := hck
  have L := h.sp.t.lay hp hv
  unfold setSR
  refine WP.mono (setB2At_ok L (oSB8 + 34 * j) h32 h33 ((e + j) % p.ℓ) ((e + j) / p.ℓ) (by omega_using [hc, hkl])
    (by omega_using [hr, hkl]))
    fun s₁ ⟨hP₁, h15₁, hm₁⟩ => ⟨h.sp.keep hp hv hP₁ h15₁ (spChk_mono hd h3), fun i hi => ?_⟩
  rcases (by omega_using [hi] : i < j ∨ i = j) with hi | rfl
  · rw [L.keepBytes hP₁ (hk i hi), h.done i hi]
  · rw [hP₁.pa (show Reg.rbx ∈ bases by decide), hm₁, seed_bytes, h.sp.rho i hj, eSeed, aSeed, integerToBytes_one,
      integerToBytes_one]

omit hp hv in
theorem GP.seed {e d : Nat} {s : State} (g : GP p k e d 8 σ s) {i : Nat} (hi : i < 8) :
    seed4 s.mem (pa s (sc oSB8)) i = eSeed p (Prepare.key p k σ) (e + i) := by
  unfold seed4
  rw [show pa s (sc oSB8) + BitVec.ofNat 64 (34 * i) = pa s (sc (oSB8 + 34 * i)) by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact g.done i hi

end

/-- `rej8At_ok`, with the result as a function of the seeds. -/
theorem rej8AtV_ok {P : Prims} (C : PrimsOk P) {rbs wbs : List (Reg × Nat)}
    {s : State} (L : Lay rbs wbs s) {a w : Ptr} (hc : rej8Chk (rbs ++ wbs) wbs a w = true) :
    WP isa (rej8At P a w) s fun s' => PPostB s s' [(a, 8192), (w, 9216)] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (res s' = 1 → ∀ j < 8, Reduced s'.mem (poly4 (pa s a) j)) ∧
      ((res s' = 1 ∧ ∀ j < 8, Full (seed4 s.mem (pa s (sc oSB8)) j) ∧
          polyAt s'.mem (poly4 (pa s a) j) = ent (seed4 s.mem (pa s (sc oSB8)) j)) ∨
        (res s' = 0 ∧ ∃ j < 8, ¬ Full (seed4 s.mem (pa s (sc oSB8)) j))) := by
  refine WP.mono (callAt_ok (k := rej8K) C.rej8Val C.rej8.nosp C.rej8.depth (rej8_args L.ok hc)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => rej8_pre L hc h1) (rej8_cov L hc).1 (rej8_cov L hc).2)
    fun s' ⟨hP, s1, h1, s₂, hm, hg, hq, hx⟩ => ⟨hP.b, hP.cs .r15 (by decide), ?_⟩
  simp only [rej8Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, _⟩, _⟩, _⟩, _⟩ := hc
  sig_post [rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs] at hq
  rw [h1.r0, h1.r1, hm, h1.rsp, h1.1.2, hg _ (by decide)] at hq
  simp only [Arg.val] at hq
  obtain ⟨hr, ho⟩ := hq
  have hx' : res s' = Rej8.rej8Res s.mem (pa s (sc oSB8)) := by
    rw [res, ← hg .rax (by decide), hx, State.withRegions_gpr, State.withRegions_mem,
      State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), h1.r0, State.callEntry_mem, h1.rsp, h1.1.2]
    exact Rej8.rej8Res_congr (L.wbytesAt c4 _)
  refine ⟨hr, ?_⟩
  rcases res_full s.mem (pa s (sc oSB8)) with ⟨h1', hF⟩ | ⟨h0, hF⟩
  · refine .inl ⟨hx'.trans h1', fun j hj => ⟨hF j hj, ?_⟩⟩
    rcases ho with ⟨_, hb⟩ | ⟨h0, _⟩
    · obtain ⟨b, hb⟩ := hb j hj
      rw [L.wseed4 c4 _ hj] at hb
      exact (hF j hj).eq hb
    · exact absurd ((hx'.trans h1').symm.trans h0) (by decide)
  · exact .inr ⟨hx'.trans h0, hF⟩

section
variable {P : Prims} (C : PrimsOk P) {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ)
include C hp hv

omit C in
/-- The entries `s` rows on, to their places. -/
theorem moveRun_ok {e r : Nat} (hck : moveChk p k e r = true) {s : State} (h : SM p k e (runB p e (r + 1)) σ s) :
    WP isa (moveRun p k e r) s (SM p k e (runB p e r) σ) := by
  simp only [moveChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hck
  have hAB : runA p e r ≤ runA p e (r + 1) :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
  unfold moveRun
  split
  · next ha =>
    obtain ⟨⟨cu, cs⟩, ck⟩ := hck.2.resolve_left (Nat.not_le_of_lt ha)
    have L := h.t.lay hp hv
    refine WP.mono (copyUp_ok L cu) fun s' ⟨hP, h15, hb⟩ => ?_
    obtain ⟨c1, c2, c3⟩ := spChk_spec cs
    refine ⟨h.t.stepS hp hv hP c1, fun i hi => by rw [L.keepBytes hP (c2 i hi), h.rho i hi], h15.trans h.r15,
      fun hA e' he' => L.keepPoly hP (c3 e' he') (h.val hA e' he'), fun hA j hj => ?_⟩
    have hj' := h.new hA j hj
    have cj := ck j hj
    rw [show runB p e r = runA p e r from Nat.min_eq_right (Nat.le_of_lt ha)]
    by_cases hin : runA p e r ≤ j ∧ j < runB p e (r + 1)
    · rw [ite_eq_left hin, decide_eq_true_eq] at cj
      rw [ite_eq_right (Nat.not_le_of_lt hin.2)] at hj'
      rw [ite_eq_left hin.1, hP.pa (show Reg.r12 ∈ bases by decide)]
      have := polyIs_copy hb (o := 1024 * (j - runA p e r)) (f := ent (eSeed p (Prepare.key p k σ) (e + j)))
        (by have h2 : j < min 8 (runA p e (r + 1)) := hin.2
            omega_using [hin.1, h2]) (by
          rw [show pa s (nP p k e (runA p e r)) + BitVec.ofNat 64 (1024 * (j - runA p e r)) = pa s (nP p k e j) by
            simp only [pa]
            rw [off_add, show (eP p k e).2 + 1024 * runA p e r + 1024 * (j - runA p e r) = (eP p k e).2 + 1024 * j by
              omega_using [hin]]]
          exact hj')
      rwa [show pa s ((nP p k e (runA p e r)).1, (nP p k e (runA p e r)).2 + 1024 * r) +
          BitVec.ofNat 64 (1024 * (j - runA p e r)) = pa s (eP p k (e + j)) by
        simp only [pa]; rw [off_add]; exact congrArg (fun o => s.gpr .r12 + BitVec.ofNat 64 o) cj.symm] at this
    · rw [ite_eq_right hin] at cj
      have hiff : (runB p e (r + 1) ≤ j) ↔ (runA p e r ≤ j) := by
        simp only [runB] at hin ⊢; omega_using [hin, hAB, hj]
      simp only [hiff] at cj hj'
      exact L.keepPoly hP cj hj'
  · next ha =>
    have e1 : runB p e r = 8 := Nat.min_eq_left (Nat.le_of_not_lt ha)
    have e2 : runB p e (r + 1) = 8 := Nat.min_eq_left (Nat.le_trans (Nat.le_of_not_lt ha) hAB)
    rw [e2] at h
    rw [e1]
    exact WP.block_nil h

/-- The eight entries from `e`, after the first `d`, at `eP p k e` and on. -/
theorem samp_ok {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : grpChk p k e = true) {s₄ : State}
    (g : GP p k e d 8 σ s₄) :
    WP isa (sampled8 (rej8At P (eP p k e) (sc oSS) direct) (eP p k e)) s₄ (SM p k e (runB p e (2 + 1)) σ) := by
  simp only [grpChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrej, hin⟩, hwa⟩, hG⟩, _⟩, _⟩, _⟩, m3⟩, _⟩ := hck
  obtain ⟨c1, c2, c3⟩ := spChk_spec hG
  have L₄ := g.sp.t.lay hp hv
  refine WP.mono (sampled8_ok L₄ hin hwa g.sp.r15 (List.mem_cons_self ..)
    (F := fun j _ => if Full (eSeed p (Prepare.key p k σ) (e + j)) then some (ent (eSeed p (Prepare.key p k σ) (e + j))) else none)
    (WP.mono (rej8AtV_ok C L₄ hrej) fun s' ⟨hP, h15', hred, ho⟩ => ⟨hP, h15', hred, ?_⟩))
    fun s₅ ⟨hP₅, hred₅, rr, hrr, h15₅, hs1, hs0⟩ => ?_
  · rcases ho with ⟨h1, hb⟩ | ⟨h0, j, hj, hn⟩
    · refine .inl ⟨h1, fun j hj => ⟨minBounds, ?_⟩⟩
      obtain ⟨hF, he⟩ := hb j hj
      rw [g.seed hj] at hF he
      rw [ite_eq_left hF, he]
    · refine .inr ⟨h0, j, hj, ?_⟩
      rw [g.seed hj] at hn
      exact ite_eq_right hn
  have e₅ : ∀ j, poly4 (pa s₄ (eP p k e)) j = pa s₅ (nP p k e j) := fun j => by
    rw [hP₅.pa (show Reg.r12 ∈ bases by decide)]
    simp only [poly4, pa]
    rw [off_add]
  have h8 : rr = 1 ↔ ∀ j < 8, Full (eSeed p (Prepare.key p k σ) (e + j)) := by
    constructor
    · intro h1 j hj
      obtain ⟨_, hb⟩ := hs1 h1 j hj
      by_contra hn
      rw [ite_eq_right hn] at hb; cases hb
    · intro hF
      rcases hrr with h1 | h0
      · exact h1
      · obtain ⟨j, hj, hn⟩ := hs0 h0
        rw [ite_eq_left (hF j hj)] at hn; cases hn
  have hall : (AllF p (Prepare.key p k σ) d ∧ rr = 1) ↔ AllF p (Prepare.key p k σ) (e + 8) := by
    rw [h8]
    constructor
    · intro ⟨h1, h2⟩ e' he'
      rcases (by omega_using [] : e' < e ∨ e ≤ e') with hlt | hge
      · exact h1 e' (by omega_using [hlt, hed])
      · have := h2 (e' - e) (by omega_using [he', hge])
        rwa [show e + (e' - e) = e' by omega_using [hge]] at this
    · exact fun h => ⟨fun e' he' => h e' (by omega_using [he', hde]), fun j hj => h (e + j) (by omega_using [hj])⟩
  refine ⟨g.sp.t.stepS hp hv hP₅ c1, fun i hi => by rw [L₄.keepBytes hP₅ (c2 i hi), g.sp.rho i hi],
    by rw [h15₅]; exact flag_congr hall, fun hA e' he' => ?_, fun hA j hj => ?_⟩
  · exact L₄.keepPoly hP₅ (c3 e' he') (g.sp.val (hall.mpr hA).1 e' (by omega_using [he', hed]))
  · rw [show runB p e (2 + 1) = 8 from Nat.min_eq_left m3, ite_eq_right (Nat.not_le_of_lt hj)]
    have hr := hred₅ j hj
    obtain ⟨_, hb⟩ := hs1 (hall.mpr hA).2 j hj
    rw [e₅] at hr hb
    rw [ite_eq_left (hA (e + j) (by omega_using [hj]))] at hb
    exact ⟨hr, (Option.some.inj hb).symm⟩

omit C hp hv in
/-- With every entry in its place. -/
theorem SM.done {e : Nat} (hck : grpChk p k e = true) {s₇ : State} (h₇ : SM p k e (runB p e 1) σ s₇) :
    SP p k (e + 8) σ s₇ := by
  simp only [grpChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hck
  have mE := hck.2
  refine ⟨h₇.t, h₇.rho, h₇.r15, fun hA e' he' => ?_⟩
  rcases (by omega_using [] : e' < e ∨ e ≤ e') with hlt | hge
  · exact h₇.val hA e' hlt
  · obtain ⟨j, rfl⟩ : ∃ j, e' = e + j := ⟨e' - e, by omega_using [hge]⟩
    have hj : j < 8 := by omega_using [he']
    have := h₇.new hA j hj
    rcases Nat.lt_or_ge j (runB p e 1) with hlt | hge'
    · rw [ite_eq_right (Nat.not_le_of_lt hlt)] at this
      have ej := (mE j hj).resolve_left (Nat.not_le_of_lt hlt)
      rwa [show nP p k e j = eP p k (e + j) from Prod.ext rfl ej.symm] at this
    · rwa [ite_eq_left hge'] at this

/-- The eight entries from `e`, after the first `d`, from `e` to `e + 8`. -/
theorem oct_ok {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : grpChk p k e = true) {s : State}
    (h : SP p k d σ s) : WP isa (PreparedKey.aOct P p k direct e) s (SP p k (e + 8) σ) := by
  have hck' := hck
  simp only [grpChk, Bool.and_eq_true, decide_eq_true_eq] at hck'
  obtain ⟨⟨⟨⟨⟨_, hl⟩, m2⟩, m1⟩, _⟩, _⟩ := hck'
  unfold PreparedKey.aOct
  refine WP.seq (WP.mono (seqR_ok (I := fun j s => GP p k e d j σ s) 8 0
    (fun j _ hj s hs => slot_ok hp hv (by omega_using [hj]) (by omega_using [hj, hl]) (by omega_using [hde, hl]) hs) s
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₄ g => ?_)
  exact WP.seq (WP.mono (samp_ok C hp hv hed hde hck g) fun s₅ h₅ => WP.seq (WP.mono (moveRun_ok hp hv m2 h₅) fun s₆ h₆ =>
    WP.mono (moveRun_ok hp hv m1 h₆) fun s₇ h₇ => h₇.done hck))

theorem matrix_ok {s : State} (h : TP p k σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa (PreparedKey.matrix P p k direct) s (SP p k (p.k * p.ℓ) σ) := by
  unfold PreparedKey.matrix
  refine WP.seq (WP.mono (rhos_ok hp hv h h15) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (seqR_ok (I := fun g => SP p k (8 * g) σ) (p.k * p.ℓ / 8) 0
    (fun g _ hg st hst => oct_ok C hp hv (Nat.le_refl _) (by omega_using [])
      (grpChk_all p hp k (mem_kinds k) g (by omega_using [hg])) hst) s₁ h₁) fun s₂ h₂ => ?_)
  rw [Nat.zero_add] at h₂
  have h4 := kl_ge p hp
  have hm := Nat.div_add_mod (p.k * p.ℓ) 8
  have hlt := Nat.mod_lt (p.k * p.ℓ) (show 8 > 0 by decide)
  rcases (by omega_using [] : p.k * p.ℓ % 8 = 0 ∨ (p.k * p.ℓ % 8 + 7) / 8 = 1) with h0 | h1
  · rw [show (p.k * p.ℓ % 8 + 7) / 8 = 0 by omega_using [h0], seqR]
    exact WP.block_nil (by rw [show p.k * p.ℓ = 8 * (p.k * p.ℓ / 8) by omega_using [hm, h0]]; exact h₂)
  · rw [h1, seqR, seqR]
    refine WP.seq (WP.mono (oct_ok C hp hv (by omega_using [hm, h4, hlt]) (by omega_using [hm, h4, hlt])
      (grpTail_all p hp k (mem_kinds k)) h₂) fun s' hs' => WP.block_nil ?_)
    rwa [show p.k * p.ℓ - 8 + 8 = p.k * p.ℓ by omega_using [h4]] at hs'

end

/-! ## The canonical coefficients -/

/-- What `canonBody` makes of a coefficient. -/
def canon (x : BitVec 32) : BitVec 32 :=
  Arith.csubL (((x + 92184587#32) <<< 9) >>> 9 - (x + 92184587#32) >>> 23 + ((x + 92184587#32) >>> 23) <<< 13)

theorem canon_toNat {x : BitVec 32} (h : -(11 * (q : Int)) < x.toInt ∧ x.toInt < 11 * q) :
    (canon x).toNat < q ∧ ((canon x).toNat : Int) = x.toInt % q := by
  have hq : (q : Int) = 8380417 := by decide
  rw [hq] at h ⊢
  obtain ⟨y, hy, hyx⟩ : ∃ y : Nat, (x + 92184587#32).toNat = y ∧ (y : Int) = x.toInt + 92184587 := by
    refine ⟨_, rfl, ?_⟩
    have hx := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    split at h <;> rename_i hs
    · rw [ite_eq_left hs]; omega_using [h, hs, hx]
    · rw [ite_eq_right hs]; omega_using [h, hs, hx]
  unfold canon
  generalize x + 92184587#32 = z at hy
  have hr : (z <<< 9 >>> 9 - z >>> 23 + z >>> 23 <<< 13).toNat = y % 8388608 + 8191 * (y / 8388608) := by
    have h1 : (z <<< 9 >>> 9).toNat = y % 8388608 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hy, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega_using []
    have h2 : (z >>> 23).toNat = y / 8388608 := by
      rw [BitVec.toNat_ushiftRight, hy, Nat.shiftRight_eq_div_pow]
    have h3 : (z >>> 23 <<< 13).toNat = 8192 * (y / 8388608) := by
      rw [BitVec.toNat_shiftLeft, h2, Nat.shiftLeft_eq]
      omega_using [hyx, h]
    rw [BitVec.toNat_add, BitVec.toNat_sub, h1, h2, h3]
    omega_using [hyx, h]
  have hq' : q = 8380417 := rfl
  rw [Arith.csubL_toNat (by rw [hr, hq']; omega_using [hyx, h]), hr, Arith.condSub, hq']
  split <;> rename_i hs <;> exact ⟨by omega_using [hyx, h, hs], by omega_using [hyx, h, hs]⟩

/-- `11 q` in each doubleword. -/
def boundV : BitVec 128 := 0x057EA00B057EA00B057EA00B057EA00B#128

theorem dword_boundV {i : Nat} (hi : i < 4) : dword boundV i = 92184587#32 := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> decide

/-- `xmm2` and `xmm3` hold `canonBody`'s constants. -/
def CanonK (s : State) : Prop := s.xmm .xmm2 = Arith.qV ∧ s.xmm .xmm3 = boundV

theorem canonPre_ok (s : State) :
    WP isa (.block canonPre) s fun s' => (s'.mem = s.mem ∧ CanonK s' ∧ s'.gpr .rcx = 64) ∧ Keep [.rcx] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  unfold canonPre CanonK
  vrunm

theorem canonBody_ok (s : State) (hK : CanonK s) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 16)
    (h1 : InRegions s.wr (s.gpr .rdi) 16) :
    WP isa (.block canonBody) s fun s' =>
      ((∃ v, s'.mem = s.mem.writeW (s.gpr .rdi) v ∧
          ∀ j < 4, dword v j = canon (dword (s.mem.readW (s.gpr .rdi) 128) j)) ∧
        s'.gpr .rdi = s.gpr .rdi + 16 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ CanonK s' ∧
        s'.zf = some (s.gpr .rcx - 1 == 0)) ∧ Keep [.rdi, .rcx] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  unfold canonBody
  simp only [xb, xmov]
  vrunm [h0, h1, Arith.eval_movdqa]
  rw [hK.1, hK.2]
  refine ⟨⟨_, rfl, fun j hj => ?_⟩, hK.1, hK.2⟩
  refine (Arith.dword_csubV _ hj).trans (congrArg Arith.csubL ?_)
  rw [dword_paddd _ _ hj, Arith.dword_psubd _ _ hj, dword_pslld _ _ (by decide) hj, dword_psrld _ _ (by decide) hj,
    dword_psrld _ _ (by decide) hj, dword_pslld _ _ (by decide) hj, dword_paddd _ _ hj, dword_boundV hj]
  rfl

/-- `vg_mldsa_canonical`: each coefficient reduced. -/
theorem canonFn_ok {s : State} {a : Addr} (hdi : s.gpr .rdi = a) (hrd : InRegions (s.rd ++ s.wr) a 1024)
    (hwr : InRegions s.wr a 1024) :
    WP isa canonFn s fun s' => (Frame [⟨a, 1024⟩] s.mem s'.mem ∧
      ∀ i < n, coeffAt s'.mem a i = canon (coeffAt s.mem a i)) ∧ Keep [.rdi, .rcx] s s' := by
  unfold canonFn
  refine WP.seq (WP.mono (canonPre_ok s) fun s1 ⟨⟨hm1, hx1, e2⟩, k₀⟩ => ?_)
  have e1 : s1.gpr .rdi = a := (k₀.gpr (by decide)).trans hdi
  refine WP.mono (wp_countdown (cnt := .rcx) (N := 64) (by decide) (by decide) (fun k s' =>
      s'.gpr .rdi = a + BitVec.ofNat 64 (16 * k) ∧ CanonK s' ∧
      Frame [⟨a, 1024⟩] s.mem s'.mem ∧
      (∀ i < 256, coeffAt s'.mem a i = if i < 4 * k then canon (coeffAt s.mem a i) else coeffAt s.mem a i) ∧
      Keep [.rdi, .rcx] s s')
    (fun k hk s' ⟨hdi, hK, hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [e1]; simp, hx1, by rw [hm1]; exact Frame.refl _ _, fun i _ => by rw [hm1, ifn (Nat.not_lt_zero _)],
      k₀.mono (by simp)⟩ e2)
    fun s' ⟨_, _, hf, hc, kk⟩ => ⟨⟨hf, fun i hi => by rw [hc i hi, ifp hi]⟩, kk⟩
  refine WP.mono (canonBody_ok s' hK (by rw [kk.2.1, kk.2.2, hdi]; exact inRegions_sub hrd (by omega_using [hk]) (by decide))
      (by rw [kk.2.2, hdi]; exact inRegions_sub hwr (by omega_using [hk]) (by decide)))
    fun s'' ⟨⟨⟨v, hm, hv⟩, hdi', hcx, hK', hz⟩, k'⟩ => ⟨⟨?_, hK', ?_, fun i hi => ?_,
      (kk.trans k').mono (by simp)⟩, hcx, hz⟩
  · rw [hdi', hdi, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * k + 16 = 16 * (k + 1) by omega_using []]
  · rw [hm, hdi]
    exact hf.writeW (List.mem_singleton_self _) _ (contains_offset' (by omega_using [hk]) (by decide))
  · rw [hm, hdi, coeffAt_writeW16 _ _ (N := 256) (by decide) hi (by omega_using [hk])]
    split
    · rename_i h
      rw [hv _ (by omega_using [h]), hdi, dword_readW _ _ (by omega_using [h]), VG.Offset.add_add,
        show 16 * k + 4 * (i - 4 * k) = 4 * i by omega_using [h]]
      refine (congrArg canon ((coeffAt_def _ _ _).trans (hc i hi))).trans ?_
      rw [ifn (by omega_using [h]), ifp (by omega_using [h])]
    · rename_i h
      rw [hc i hi]
      by_cases h' : i < 4 * k
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

/-- A call of `vg_mldsa_canonical`, on a polynomial apart from the stack it uses. -/
theorem canonCall_ok {s : State} {a : Addr} (hdi : s.gpr .rdi = a) (hrd : InRegions (s.rd ++ s.wr) a 1024)
    (hwr : InRegions s.wr a 1024) (hdj : (below (s.gpr .rsp) 32).Disjoint ⟨a, 1024⟩) :
    WP isa (.call "vg_mldsa_canonical" canonFn) s fun s' => (Frame ([⟨a, 1024⟩] ++ [below (s.gpr .rsp) 32]) s.mem s'.mem ∧
      ∀ i < n, coeffAt s'.mem a i = canon (coeffAt s.mem a i)) ∧ Keep [.rdi, .rcx] s s' := by
  have hd8 : Region.Disjoint ⟨s.gpr .rsp - 8, 8⟩ ⟨a, 1024⟩ := by
    simpa only [retR, State.callEntry_rsp] using ret_disj s hdj
  have hc : ∀ i < n, coeffAt s.callEntry.mem a i = coeffAt s.mem a i := fun i hi => by
    rw [State.callEntry_mem]
    exact Arith.coeffAt_frame (Frame.writeW (Frame.refl [⟨s.gpr .rsp - 8, 8⟩] _) (List.mem_singleton_self _) _
      (Region.contains_self _ _)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd8.symm) hi
  refine WP.callBody (WP.mono (canonFn_ok ((s.callEntry_gpr (by decide)).trans hdi) hrd hwr) fun u ⟨⟨hf, hu⟩, k⟩ => ?_)
  refine ⟨(k.gpr (by decide)).trans s.callEntry_rsp, ?_, ⟨?_, fun i hi => ?_⟩, ?_, k.2.1, k.2.2⟩
  · rw [hf.readW (r := ⟨s.gpr .rsp - 8, 8⟩) (Region.contains_self _ _)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd8) (by decide), State.callEntry_mem,
      Mem.readW_writeW_self64]
  · rw [RegUpd.mem_setReg]
    refine Frame.trans ?_ (hf.mono fun r hr => List.mem_append_left _ hr)
    rw [State.callEntry_mem]
    exact Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
      (below_call _ (by decide) (by decide))
  · rw [RegUpd.mem_setReg, hu i hi, hc i hi]
  · intro r hr
    by_cases h : r = .rsp
    · subst h; exact RegUpd.gpr_setReg_self _ _ _
    · rw [RegUpd.gpr_setReg_of_ne _ _ h, k.1 r hr, s.callEntry_gpr h]

/-- What a forward transform leaves, reduced. -/
theorem canon_polyIs {mont : Bool} {m m' : Mem} {a : Addr} {f : Poly} (h : (Arith.Representation.hat mont).Is m a f)
    (hc : ∀ i < n, coeffAt m' a i = canon (coeffAt m a i)) : PolyIs m' a f := by
  have hs : (Arith.Representation.Form.signed 11).Is m a f := by
    cases mont
    · exact Arith.Representation.Form.of_polyIs _ (fun b hb => by cases hb; decide) h
    · exact h
  have hv : ∀ i < n, (coeffAt m' a i).toNat < q ∧ ((coeffAt m' a i).toNat : Int) = (coeffAt m a i).toInt % q :=
    fun i hi => by rw [hc i hi]; exact canon_toNat (hs.1 i hi)
  refine ⟨fun i hi => (hv i hi).1, ?_⟩
  rw [← hs.2]
  apply Arith.ext_getElem!
  intro i hi
  simp only [Arith.Representation.Form.val]
  rw [Arith.polyAt_get _ _ hi, Arith.Representation.signedPolyAt_get _ _ hi, ofInt, ← (hv i hi).2, Int.toNat_natCast]

theorem canonGlue_wp {a : Ptr} (hok : (Arg.ptr a).Ok) (s : State) :
    WP isa (.block (glue [(.rdi, .ptr a)])) s fun s' =>
      (s'.gpr .rdi = pa s a ∧ s'.mem = s.mem) ∧ Keep [.rdi] s s' := by
  have hok' : ∀ x ∈ ([(.rdi, .ptr a)] : List (Reg × Arg)), x.2.Ok ∧ x.1 ∈ argRegs := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hok, by decide⟩
  exact WP.mono (glue_ok _ hok' (by simp only [List.map_cons, List.map_nil]; decide) s) fun s1 ⟨⟨hv, hm⟩, k⟩ =>
    ⟨⟨by rw [hv _ (List.mem_cons_self ..)]; simp only [Arg.val, pa], hm⟩, k.mono (by simp)⟩

theorem canonAt_ok {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {a : Ptr}
    (hi : inB (rbs ++ wbs) a 1024 = true) (hw : inB wbs a 1024 = true) :
    WP isa (canonAt a) s fun s' => PPostB s s' [(a, 1024)] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      ∀ i < n, coeffAt s'.mem (pa s a) i = canon (coeffAt s.mem (pa s a) i) := by
  unfold canonAt
  refine WP.seq (WP.mono (canonGlue_wp (ptr_ok L.ok hi) s) fun s1 ⟨⟨e1, hm1⟩, k1⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by simp)
  refine WP.mono (canonCall_ok e1 (by rw [k1.2.1, k1.2.2]; exact L.inR hi) (by rw [k1.2.2]; exact L.inW hw)
    (by rw [hsp]; exact L.stkD hi)) fun s' ⟨⟨hf, hc⟩, k2⟩ => ?_
  have kk : Keep [.rdi, .rcx] s s' := (k1.trans k2).mono (by simp)
  rw [hm1, hsp] at hf
  refine ⟨⟨kk.2.1, kk.2.2, fun r hr => kk.gpr ?_, kk.gpr (by decide), kk.gpr (by decide), by simpa using hf⟩, kk.gpr (by decide),
    fun i hi => by rw [hc i hi, hm1]⟩
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem canonAt_tr {a : Ptr} (hok : (Arg.ptr a).Ok) (hb : a.1 ∈ bases) {P : State → State → Prop}
    (hP : ∀ x y, P x y → SameB x y) : RelCT isa P (canonAt a) fun _ _ => True := by
  unfold canonAt
  refine RelCT.seq (R := fun x y : State => x.gpr .rdi = y.gpr .rdi ∧ x.gpr .rsp = y.gpr .rsp)
    (RelCT.postDep (block_nomem_tr (glue_nomem _)) (fun x y _ => ⟨canonGlue_wp hok x, canonGlue_wp hok y⟩)
      fun x y x' y' hp hx hy => ⟨by rw [hx.1.1, hy.1.1]; exact (hP x y hp).arg hb,
        by rw [hx.2.gpr (by decide), hy.2.gpr (by decide)]; exact (hP x y hp).2⟩)
    (RelCT.callBody (R := fun x y : State => ∀ r ∈ [Reg.rdi], x.gpr r = y.gpr r)
      (taintRel [.rdi] (fun _ _ h => h) (by taint_decide))
      (fun x y h r hr => by
        rw [List.mem_singleton.mp hr, x.callEntry_gpr (by decide), y.callEntry_gpr (by decide), h.1])
      fun _ _ h => h.2)

/-! ## The rows -/

/-- After `Â` and the polynomials of the key of `r` rows. -/
structure RP (p : Params) (k : KeyKind) (r : Nat) (σ s : State) : Prop where
  t : TP p k σ s
  r15 : s.gpr .r15 = flag (AllF p (key p k σ) (p.k * p.ℓ))
  rows : ∀ r' < r, PolyIs s.mem (pa s (pE p k r' 0)) (keyPoly p k (key p k σ) r')
  mat : AllF p (key p k σ) (p.k * p.ℓ) → ∀ r' < p.k, ∀ c < p.ℓ,
    PolyIs s.mem (pa s (pE p k r' (c + 1))) (ent (aSeed (key p k σ) r' c))

/-- What the writes `ws` keep of `RP p k r`. -/
def rowKeep (p : Params) (k : KeyKind) (r : Nat) (ws : List (Ptr × Nat)) : Bool :=
  (List.range r).all (fun r' => keepB (pB p k) ws (pE p k r' 0) 1024) &&
    (List.range p.k).all (fun r' => (List.range p.ℓ).all fun c => keepB (pB p k) ws (pE p k r' (c + 1)) 1024)

abbrev ws1 (p : Params) (k : KeyKind) (r : Nat) : List (Ptr × Nat) := [(pE p k r 0, 1024)]
abbrev ws2 (p : Params) (k : KeyKind) (r : Nat) : List (Ptr × Nat) := [(pE p k r 0, 1024), (sc oSS, 1024)]

/-- What decoding the key's polynomial needs. -/
def unpChk (p : Params) (k : KeyKind) (r : Nat) : Bool :=
  match k with
  | .verifying => t1Chk (pB p k) (pW p k) (.r12, 32 + 320 * r) (pE p k r 0) && decide (32 + 320 * r + 320 ≤ k.len p)
  | .signing => buChk (pB p k) (pW p k) (.r12, oT0 p r) 416 (pE p k r 0) && decide (oT0 p r + 416 ≤ k.len p)

/-- What row `r` needs. -/
def rowChk (p : Params) (k : KeyKind) (r : Nat) : Bool :=
  unpChk p k r && ipChk (pB p k) (pW p k) (pE p k r 0) && tsChk p k (ws1 p k r) && rowKeep p k r (ws1 p k r) &&
    tsChk p k (ws2 p k r) && rowKeep p k r (ws2 p k r)

theorem rowChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ r < p.k, rowChk p k r = true := by decide +kernel

theorem rowKeep_spec {p : Params} {k : KeyKind} {r : Nat} {ws : List (Ptr × Nat)} (h : rowKeep p k r ws = true) :
    (∀ r' < r, keepB (pB p k) ws (pE p k r' 0) 1024 = true) ∧
      ∀ r' < p.k, ∀ c < p.ℓ, keepB (pB p k) ws (pE p k r' (c + 1)) 1024 = true := by
  simp only [rowKeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h

/-- In row `r`, with the polynomial `f` in the place of the key's. -/
structure RT (p : Params) (k : KeyKind) (r : Nat) (f : Poly) (σ s : State) : Prop where
  rp : RP p k r σ s
  poly : PolyIs s.mem (pa s (pE p k r 0)) f

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ) {r : Nat}
include hp hv

theorem RP.keep {s s' : State} (h : RP p k r σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (ht : TP p k σ s')
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : rowKeep p k r ws = true) : RP p k r σ s' := by
  obtain ⟨c1, c2⟩ := rowKeep_spec hc
  have L := h.t.lay hp hv
  exact ⟨ht, h15.trans h.r15, fun r' hr' => L.keepPoly hP (c1 r' hr') (h.rows r' hr'),
    fun hA r' hr' c hc => L.keepPoly hP (c2 r' hr' c hc) (h.mat hA r' hr' c hc)⟩

variable {P : Prims} (C : PrimsOk P) (hr : r < p.k)
include hr

include C in
theorem unpack_ok {s : State} (h : RP p k r σ s) :
    WP isa (unpack P p k direct r) s (RT p k r (keyPoly0 p k (key p k σ) r) σ) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨cu, _⟩, c1⟩, k1⟩, _⟩, _⟩ := hc
  have L := h.t.lay hp hv
  have fin : ∀ s', PPostB s s' [(pE p k r 0, 1024)] → s'.gpr .r15 = s.gpr .r15 →
      PolyIs s'.mem (pa s (pE p k r 0)) (keyPoly0 p k (key p k σ) r) → RT p k r (keyPoly0 p k (key p k σ) r) σ s' :=
    fun s' hP h15 hq => ⟨h.keep hp hv hP (h.t.stepS hp hv hP c1) h15 k1, by
      rw [hP.pa (show Reg.r12 ∈ bases by decide)]; exact hq⟩
  cases k
  · simp only [unpChk, Bool.and_eq_true, decide_eq_true_eq] at cu
    refine WP.mono (unpackT1At_ok C.unpackT1 L cu.1) fun s' ⟨hP, h15, hq⟩ => fin s' hP h15 ?_
    rw [h.t.keySlice cu.2] at hq
    exact hq
  · simp only [unpChk, Bool.and_eq_true, decide_eq_true_eq] at cu
    refine WP.mono (bitUnpackAt_ok C.bitUnpack L (by decide) (by decide) cu.1) fun s' ⟨hP, h15, hq⟩ => fin s' hP h15 ?_
    rw [h.t.keySlice cu.2] at hq
    exact hq

include C in
theorem ntt_ok {s : State} (h : RT p k r (keyPoly0 p k (key p k σ) r) σ s) :
    WP isa (nttAt P (pE p k r 0)) s fun s' => RP p k r σ s' ∧
      (Arith.Representation.hat P.montgomery).Is s'.mem (pa s' (pE p k r 0)) (keyPoly p k (key p k σ) r) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, ci⟩, _⟩, _⟩, c2⟩, k2⟩ := hc
  refine WP.mono (ipAt_ok C.ntt (h.rp.t.lay hp hv) ci h.poly.1) fun s' ⟨hP, h15, hq⟩ =>
    ⟨h.rp.keep hp hv hP (h.rp.t.stepS hp hv hP c2) h15 k2, ?_⟩
  rw [show Arith.Representation.Form.canonical.val s.mem (pa s (pE p k r 0)) = _ from h.poly.2, keyPoly_eq] at hq
  rw [hP.pa (show Reg.r12 ∈ bases by decide)]
  exact hq

theorem canonRow_ok {mont : Bool} {s : State} (h : RP p k r σ s ∧
      (Arith.Representation.hat mont).Is s.mem (pa s (pE p k r 0)) (keyPoly p k (key p k σ) r)) :
    WP isa (canonAt (pE p k r 0)) s (RP p k (r + 1) σ) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, ci⟩, c1⟩, k1⟩, _⟩, _⟩ := hc
  simp only [ipChk, Bool.and_eq_true] at ci
  refine WP.mono (canonAt_ok (h.1.t.lay hp hv) ci.1.1.1.2 ci.1.2) fun s' ⟨hP, h15, hq⟩ =>
    have h' := h.1.keep hp hv hP (h.1.t.stepS hp hv hP c1) h15 k1
    ⟨h'.t, h'.r15, fun r' hr' => ?_, h'.mat⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
  · exact h'.rows r' hr'
  · rw [hP.pa (show Reg.r12 ∈ bases by decide)]
    exact canon_polyIs h.2 hq

include C in
theorem row_ok {s : State} (h : RP p k r σ s) : WP isa (PreparedKey.row P p k direct r) s (RP p k (r + 1) σ) :=
  WP.seq (WP.mono (unpack_ok hp hv C hr h) fun _ h₁ =>
    WP.seq (WP.mono (ntt_ok hp hv C hr h₁) fun _ h₂ => canonRow_ok hp hv hr h₂))

end

/-! ## The flag -/

/-- What the end needs. -/
def endChk (p : Params) (k : KeyKind) : Bool :=
  inB (pW p k) (.r12, k.len p) 8 && tsChk p k [((.r12, k.len p), 8)] && rowKeep p k p.k [((.r12, k.len p), 8)]

theorem endChk_all : ∀ p ∈ params, ∀ k ∈ kinds, endChk p k = true := by decide +kernel

/-- At the end. -/
structure FP (p : Params) (k : KeyKind) (σ s : State) : Prop where
  rp : RP p k p.k σ s
  flag : s.mem.readW (pa s (.r12, k.len p)) 64 = Verify.flag (AllF p (key p k σ) (p.k * p.ℓ))

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ)
include hp hv

theorem setFlag_ok {s : State} (h : RP p k p.k σ s) : WP isa (.block (setFlag p k)) s (FP p k σ) := by
  have hc := endChk_all p hp k (mem_kinds k)
  simp only [endChk, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hin := (h.t.lay hp hv).inW c1
  simp only [pa] at hin
  unfold setFlag
  refine WP.mono (WP.keep [] (Q := fun s' => s'.mem = s.mem.writeW (s.gpr .r12 + BitVec.ofNat 64 (k.len p)) (s.gpr .r15))
    (by xrun [hin]) (by rfl)) fun s₁ ⟨hm, K⟩ => ?_
  have hP₁ : PPostB s s₁ [((.r12, k.len p), 8)] := postB_of_keep K (by decide) (by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
  refine ⟨h.keep hp hv hP₁ (h.t.stepS hp hv hP₁ c2) (K.gpr (by decide)) c3, ?_⟩
  rw [hP₁.pa (show Reg.r12 ∈ bases by decide), hm, ← h.r15]
  exact Mem.readW_writeW_self64 _ _ _

variable {P : Prims} (C : PrimsOk P)
include C

omit C hp hv in
theorem rows_start {s : State} (h : SP p k (p.k * p.ℓ) σ s) : RP p k 0 σ s := by
  refine ⟨h.t, h.r15, fun _ h => absurd h (Nat.not_lt_zero _), fun hA r hr c hc => ?_⟩
  obtain ⟨er, ec⟩ := rc_eq hc (Eq.refl (p.ℓ * r + c))
  have := h.val hA (p.ℓ * r + c) (done_all hr hc)
  rwa [eSeed, eP, ← er, ← ec] at this

/-- Correctness. -/
theorem prepare_ok : WP isa (prepare P p k) σ fun s => ∃ s₀, FP p k σ s₀ ∧ s.mem = s₀.mem ∧ gprPreserved σ s := by
  unfold prepare
  refine WP.seq (WP.mono (pro_ok hp hv) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (copyKey_ok hp hv h₁) fun s₂ ⟨h₂, f₂⟩ => ?_)
  refine WP.seq (WP.mono (matrix_ok C hp hv h₂ f₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (seqR_ok (I := fun r => RP p k r σ) p.k 0 (fun r _ hr _ h => row_ok hp hv C (by omega_using [hr]) h) s₃
    (rows_start h₃)) fun s₄ h₄ => ?_)
  rw [Nat.zero_add] at h₄
  refine WP.seq (WP.mono (setFlag_ok hp hv h₄) fun s₅ h₅ => ?_)
  exact WP.mono (epi_ok hp hv h₅.rp.t) fun s₆ ⟨hm, hg⟩ => ⟨s₅, h₅, hm, hg⟩

end

/-! ## Constant time -/

/-- Two runs with the same pointers and `ρ`, each satisfying `I` from its own initial state. -/
abbrev RVP (p : Params) (k : KeyKind) (I : State → State → Prop) : State → State → Prop := Rel2 (PPre p k) (PPub p k) I

theorem layOkP {p : Params} (hp : p ∈ params) (k : KeyKind) : LayOk (pR p k ++ pW p k) := by
  have : ∀ p ∈ params, ∀ k ∈ kinds, ∀ b ∈ pR p k ++ pW p k, b.2 < 2 ^ 31 ∧ b.1 ∈ bases := by decide
  exact this p hp k (mem_kinds k)

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem RVP.lrel {I : State → State → Prop} (hI : ∀ σ s, I σ s → TQ σ s) {x y : State} (h : RVP p k I x y) :
    Lay (pR p k) (pW p k) x ∧ Lay (pR p k) (pW p k) y ∧ SameB x y := by
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, i₁, i₂⟩ := h
  have t₁ := hI _ _ i₁
  have t₂ := hI _ _ i₂
  refine ⟨t₁.lay hp v₁, t₂.lay hp v₂, fun r hr => ?_, by rw [t₁.rsp, t₂.rsp, pub.2.2.2.1]⟩
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [t₁.rbx, t₂.rbx, pub.2.2.1]
  · rw [t₁.r14, t₂.r14, pub.1]
  · rw [t₁.r12, t₂.r12, pub.2.1]
  · rw [t₁.r13, t₂.r13, pub.2.2.1]

omit hp in
theorem pro_tr : RelCT isa (RVP p k fun σ s => s = σ) (.block PreparedKey.pro) fun _ _ => True :=
  taintRel [.rdx, .rdi, .rsi] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    subst h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [pub.2.2.1, pub.1, pub.2.1]) (by taint_decide)

omit hp in
theorem epi_tr {I : State → State → Prop} (hI : ∀ σ s, I σ s → TQ σ s) :
    RelCT isa (RVP p k I) (.block epi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [(hI _ _ h₁).rbx, (hI _ _ h₂).rbx, pub.2.2.1]) (by taint_decide)

theorem rho_tr {j : Nat} (hj : j < 8) :
    RelCT isa (RVP p k (RhoP p k j)) (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r12, 0) 32) (RVP p k (RhoP p k (j + 1))) :=
  relInv (fun _ _ hv h => rho_ok hp hv hj h)
    (Sign.copy_tr (by decide) (by decide) (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) fun _ _ h =>
      have L := (RVP.lrel hp (fun _ _ h => h.t.toTQ) h).2.2
      ⟨L.1 .rbx (by decide), L.1 .r12 (by decide)⟩)

theorem slot_tr {e d j : Nat} (hj : j < 8) (he : e + j < p.k * p.ℓ) (hd : d ≤ p.k * p.ℓ) :
    RelCT isa (RVP p k (GP p k e d j)) (.block (setSR p e j)) (RVP p k (GP p k e d (j + 1))) :=
  relInv (fun _ _ hv h => slot_ok hp hv hj he hd h)
    (slotBlock_tr fun _ _ h => (RVP.lrel hp (fun _ _ g => g.sp.t.toTQ) h).2.2.1 .rbx (by decide))

theorem moveRun_tr {e r : Nat} (hck : moveChk p k e r = true) :
    RelCT isa (RVP p k (SM p k e (runB p e (r + 1)))) (moveRun p k e r) (RVP p k (SM p k e (runB p e r))) := by
  refine relInv (fun _ _ hv h => moveRun_ok hp hv hck h) (taintRel [.r12] (fun _ _ h r hr => ?_) (Bool.and_eq_true_iff.mp hck).1)
  simp only [List.mem_singleton] at hr; subst hr
  exact (RVP.lrel hp (fun _ _ g => g.t.toTQ) h).2.2.1 .r12 (by decide)

variable {P : Prims} (C : PrimsOk P)
include C

theorem oct_tr {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : grpChk p k e = true) :
    RelCT isa (RVP p k (SP p k d)) (PreparedKey.aOct P p k direct e) (RVP p k (SP p k (e + 8))) := by
  have hck' := hck
  simp only [grpChk, Bool.and_eq_true, decide_eq_true_eq] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrej, hin⟩, _⟩, _⟩, hl⟩, m2⟩, m1⟩, _⟩, _⟩ := hck'
  unfold PreparedKey.aOct
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RVP p k (GP p k e d j)) 8 0 fun j _ hj =>
    slot_tr hp (by omega_using [hj]) (by omega_using [hj, hl]) (by omega_using [hde, hl]))
    (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, s₁, s₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
      ⟨s₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨s₂, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h) (RelCT.seq (relInv (fun σ s hv h => samp_ok C hp hv hed hde hck h) ?_)
    (RelCT.seq (moveRun_tr hp m2) (RelCT.mono (moveRun_tr hp m1) (fun _ _ h => h)
      fun x y ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.done hck, h₂.done hck⟩)))
  unfold sampled8
  refine RelCT.seq (RelCT.sameBAnd (rej8At_tr C.rej8 C.rej8Ret (layOkP hp k) hrej fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (RVP.lrel hp (fun _ _ g => g.sp.t.toTQ) h).2.2))
    (sampledTail8_tr (ptr_ok (layOkP hp k) hin) (show Reg.r12 ∈ bases by decide) (by decide))
  · have L := RVP.lrel hp (fun _ _ g => g.sp.t.toTQ) h
    obtain ⟨σ₁, σ₂, _, _, pub, gx, gy⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, bytes272 fun i hi => by
      rw [gx.seed hi, gy.seed hi]; unfold eSeed aSeed; rw [pub.2.2.2.2]⟩
  · have L := RVP.lrel hp (fun _ _ g => g.sp.t.toTQ) h
    exact ⟨WP.mono (rej8At_ok C.rej8 L.1 hrej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej8At_ok C.rej8 L.2.1 hrej) fun _ h' => ⟨_, h'.1⟩⟩

theorem matrix_tr :
    RelCT isa (RVP p k fun σ s => TP p k σ s ∧ s.gpr .r15 = flag True) (PreparedKey.matrix P p k direct) (RVP p k (SP p k (p.k * p.ℓ))) := by
  unfold PreparedKey.matrix
  refine RelCT.seq (R := RVP p k (SP p k 0)) (relInv (fun σ s hv h => rhos_ok hp hv h.1 h.2) ?_)
    (RelCT.seq (R := RVP p k (SP p k (8 * (p.k * p.ℓ / 8)))) ?_ ?_)
  · unfold PreparedKey.rhos
    exact RelCT.mono (seqR_tr (R := fun j => RVP p k (RhoP p k j)) 8 0 fun j _ hj => rho_tr hp (by omega_using [hj]))
      (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
        ⟨h₁.1, fun _ h => absurd h (Nat.not_lt_zero _), h₁.2⟩, ⟨h₂.1, fun _ h => absurd h (Nat.not_lt_zero _), h₂.2⟩⟩)
      fun _ _ _ => trivial
  · have := seqR_tr (R := fun g => RVP p k (SP p k (8 * g))) (f := fun g => PreparedKey.aOct P p k direct (8 * g)) (p.k * p.ℓ / 8) 0 fun g _ hg =>
      oct_tr hp C (Nat.le_refl _) (by omega_using []) (grpChk_all p hp k (mem_kinds k) g (by omega_using [hg]))
    rwa [Nat.zero_add] at this
  · have h4 := kl_ge p hp
    have hm := Nat.div_add_mod (p.k * p.ℓ) 8
    have hlt := Nat.mod_lt (p.k * p.ℓ) (show 8 > 0 by decide)
    rcases (by omega_using [] : p.k * p.ℓ % 8 = 0 ∨ (p.k * p.ℓ % 8 + 7) / 8 = 1) with h0 | h1
    · rw [show (p.k * p.ℓ % 8 + 7) / 8 = 0 by omega_using [h0], seqR, show 8 * (p.k * p.ℓ / 8) = p.k * p.ℓ by omega_using [h0, hm]]
      exact nil_tr
    · rw [h1, seqR, seqR]
      have := oct_tr (k := k) hp C (e := p.k * p.ℓ - 8) (d := 8 * (p.k * p.ℓ / 8)) (by omega_using [hm, h4, hlt])
        (by omega_using [hm, h4, hlt]) (grpTail_all p hp k (mem_kinds k))
      rw [show p.k * p.ℓ - 8 + 8 = p.k * p.ℓ by omega_using [h4]] at this
      exact RelCT.seq this nil_tr

theorem row_tr {r : Nat} (hr : r < p.k) :
    RelCT isa (RVP p k (RP p k r)) (PreparedKey.row P p k direct r) (RVP p k (RP p k (r + 1))) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨cu, ci⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hS := layOkP hp k
  have ci' : inB (pR p k ++ pW p k) (pE p k r 0) 1024 = true := by
    simp only [ipChk, Bool.and_eq_true] at ci; exact ci.1.1.1.2
  refine RelCT.seq (R := RVP p k fun σ s => RT p k r (keyPoly0 p k (key p k σ) r) σ s)
    (relInv (fun σ s hv h => unpack_ok hp hv C hr h) ?_)
    (RelCT.seq (R := RVP p k fun σ s => RP p k r σ s ∧
        (Arith.Representation.hat P.montgomery).Is s.mem (pa s (pE p k r 0)) (keyPoly p k (key p k σ) r))
      (relInv (fun σ s hv h => ntt_ok hp hv C hr h) (ipAt_tr C.ntt hS ci fun x y h => ?_))
      (relInv (fun σ s hv h => canonRow_ok hp hv hr h) (canonAt_tr (ptr_ok hS ci') (show Reg.r12 ∈ bases by decide)
        fun x y h => (RVP.lrel hp (fun _ _ h => h.1.t.toTQ) h).2.2)))
  · cases k
    · simp only [unpChk, Bool.and_eq_true] at cu
      exact unpackT1At_tr C.unpackT1 hS cu.1 fun _ _ h => RVP.lrel hp (fun _ _ h => h.t.toTQ) h
    · simp only [unpChk, Bool.and_eq_true] at cu
      exact bitUnpackAt_tr C.bitUnpack hS (by decide) (by decide) cu.1 fun _ _ h => RVP.lrel hp (fun _ _ h => h.t.toTQ) h
  · have L := RVP.lrel hp (fun _ _ h => h.rp.t.toTQ) h
    obtain ⟨_, _, _, _, _, hx, hy⟩ := h
    exact ⟨L.1, L.2.1, hx.poly.1, hy.poly.1, L.2.2⟩

/-- The code leaks the pointers and `ρ`. -/
theorem prepare_ct : ConstantTime isa (PPre p k) (PPub p k) (prepare P p k) := by
  have hc := keyChk_all p hp k (mem_kinds k)
  simp only [keyChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨c0, c1⟩, _⟩, _⟩, _⟩ := hc
  refine relStart (Q := fun _ _ => True) ?_
  unfold prepare
  refine RelCT.seq (relInv (fun σ s hv h => by subst h; exact pro_ok hp hv) pro_tr)
    (RelCT.seq (relInv (fun σ s hv h => copyKey_ok hp hv h)
      (Sign.copy_tr c0 c1 (by decide) (by decide) (by decide) fun x y h =>
        have L := (RVP.lrel hp (fun _ _ h => h.q) h).2.2
        ⟨L.1 .r12 (by decide), L.1 .r14 (by decide)⟩))
    (RelCT.seq (matrix_tr hp C) ?_))
  refine RelCT.seq (R := RVP p k (RP p k p.k)) ?_
    (RelCT.seq (R := RVP p k (FP p k)) ?_ (epi_tr fun _ _ h => h.rp.t.toTQ))
  · have := seqR_tr (R := fun r => RVP p k (RP p k r)) (f := PreparedKey.row P p k direct) p.k 0 fun r _ hr =>
      row_tr hp C (by omega_using [hr])
    rw [Nat.zero_add] at this
    exact RelCT.mono this (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, rows_start h₁, rows_start h₂⟩)
      fun _ _ h => h
  · exact relInv (fun σ s hv h => setFlag_ok hp hv h) (Sign.block_tr (rs := [.r12]) rfl fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (RVP.lrel hp (fun _ _ h => h.t.toTQ) h).2.2.1 .r12 (by decide))

end

/-! ## Properties of every instruction -/

section
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) (k : KeyKind)

/-- The function that decodes the key's polynomials. -/
def unpackCode (P : Prims) : KeyKind → Prog isa
  | .verifying => P.unpackT1
  | .signing => P.bitUnpack

theorem prepare_q {q : Instr → Bool} (hn : P.ntt.allInstrs q = true) (h8 : P.rej8.allInstrs q = true)
    (hu : (unpackCode P k).allInstrs q = true) : SameQ q (prepare P p k) (prepare P0 p k) := by
  have oct : ∀ e, SameQ q (PreparedKey.aOct P p k direct e) (PreparedKey.aOct P0 p k direct e) := fun e =>
    SameQ.seq rfl ((SameQ.sampled8 (SameQ.call h8 _) _).seq rfl)
  have un : ∀ r, SameQ q (unpack P p k direct r) (unpack P0 p k direct r) := fun r => by
    cases k <;> exact SameQ.call hu _
  exact SameQ.seq rfl (SameQ.seq rfl ((SameQ.seq rfl ((SameQ.seqR (fun g => oct (8 * g)) _ _).seq (SameQ.seqR (fun _ => oct _) _ _))).seq
    ((SameQ.seqR (fun r => (un r).seq ((SameQ.call hn _).seq rfl)) _ _).seq rfl)))

theorem prepare_c (hn : ctlOk P.ntt = true) (h8 : ctlOk P.rej8 = true) (hu : ctlOk (unpackCode P k) = true) :
    SameC (prepare P p k) (prepare P0 p k) := by
  have oct : ∀ e, SameC (PreparedKey.aOct P p k direct e) (PreparedKey.aOct P0 p k direct e) := fun e =>
    SameC.seq rfl ((SameC.sampled8 (SameC.call h8 _) _).seq rfl)
  have un : ∀ r, SameC (unpack P p k direct r) (unpack P0 p k direct r) := fun r => by
    cases k <;> exact SameC.call hu _
  exact SameC.seq rfl (SameC.seq rfl ((SameC.seq rfl ((SameC.seqR (fun g => oct (8 * g)) _ _).seq (SameC.seqR (fun _ => oct _) _ _))).seq
    ((SameC.seqR (fun r => (un r).seq ((SameC.call hn _).seq rfl)) _ _).seq rfl)))

theorem prepare0_sp : ∀ p ∈ params, ∀ k ∈ kinds, (prepare P0 p k).allInstrs (fun i => !isa.writesSp i) = true := by
  decide +kernel
theorem prepare0_ctlC : ∀ p ∈ params, ∀ k ∈ kinds, ctlC (prepare P0 p k) = true := by decide +kernel

include C hp

theorem prepare_spSafe : (prepare P p k).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs ((prepare_q k (Code.allInstrs_of_all C.ntt.spSafe) (Code.allInstrs_of_all C.rej8.spSafe)
    (by cases k
        · exact Code.allInstrs_of_all C.unpackT1.spSafe
        · exact Code.allInstrs_of_all C.bitUnpack.spSafe)).trans (prepare0_sp p hp k (mem_kinds k)))

theorem prepare_ctl : ctlOk (prepare P p k) = true :=
  ctlOk_of_ctlC ((prepare_c k C.ntt.ctl C.rej8.ctl
    (by cases k
        · exact C.unpackT1.ctl
        · exact C.bitUnpack.ctl)).trans (prepare0_ctlC p hp k (mem_kinds k)))

end

/-! ## The matrix key -/

theorem FP.prepared {p : Params} {k : KeyKind} {σ s : State} (h : FP p k σ s) :
    Prepared p k (key p k σ) s.mem (σ.gpr .rsi) := by
  have h12 := h.rp.t.r12
  refine Prepared.of ?_ ?_ (fun r hr => ?_) fun hA r hr c hc => ?_
  · have e := h.rp.t.key
    rwa [show pa s (.r12, 0) = σ.gpr .rsi by simp only [pa, h12, BitVec.add_zero]] at e
  · have e := h.flag
    rw [pa, h12] at e
    exact e
  · have e := h.rp.rows r hr
    rw [pa, h12] at e
    exact e
  · have e := h.rp.mat hA r hr c hc
    rw [pa, h12] at e
    exact e

/-! ## The contracts -/

/-- The contract the proof is written against. -/
def prepK (p : Params) (k : KeyKind) : Contract isa where
  pre := PPre p k
  post σ s := Prepared p k (key p k σ) s.mem (σ.gpr .rsi)
  pub := PPub p k

theorem prepare_correct {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) (k : KeyKind) (σ : State)
    (hpre : (prepK p k).pre σ) :
    ∃ t s', Exec isa (prepare P p k) σ t s' ∧ abiPreserved σ s' ∧ (prepK p k).post σ s' := by
  obtain ⟨t, s', he, s₀, h₀, hm, hg⟩ := prepare_ok hp hpre C
  refine ⟨t, s', he, abiPreserved_of_ctl (prepare_ctl C hp k) he hg, ?_⟩
  show Prepared p k _ s'.mem _
  rw [hm]
  exact h₀.prepared

/-- A state satisfying the preconditions of the contracts. -/
def prepSat (p : Params) (k : KeyKind) : State where
  gpr r := match r with
    | .rdi => 0x10000 | .rsi => 0x100000 | .rdx => 0x200000 | .rsp => 0x800000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x10000, k.len p⟩]
  wr := [⟨0x100000, keyB p k⟩, ⟨0x200000, scrLen p⟩]

theorem public_sat : ∀ p ∈ params, ∃ s, (publicContract p X86_64.abi 232).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa44 .verifying
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa65 .verifying
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa87 .verifying

theorem secret_sat : ∀ p ∈ params, ∃ s, (secretContract p X86_64.abi 232).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa44 .signing
  · sig_implies_sat [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa65 .signing
  · sig_implies_sat [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa87 .signing

theorem public_implies {p : Params} (hp : p ∈ params) :
    (prepK p .verifying).Implies (publicContract p X86_64.abi 32) where
  pre s h := by
    sig_pre [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  post s s' _ h := by
    sig_post [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx⟩ := h
    exact ⟨hdi, hsi, hdx, hsp, congrArg vRho (Proof.MlDsa.KeyGen.leakBytes_inj hb)⟩
  sat := (public_sat p hp).imp fun _ =>
    Sig.contract_pre_stackR (sig := preparePublicKeyMatrixSig p) (by show 3 ≤ 6; decide) rfl (by decide)

theorem secret_implies {p : Params} (hp : p ∈ params) :
    (prepK p .signing).Implies (secretContract p X86_64.abi 32) where
  pre s h := by
    sig_pre [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  post s s' _ h := by
    sig_post [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [secretContract, prepareSecretKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx⟩ := h
    exact ⟨hdi, hsi, hdx, hsp, Proof.MlDsa.KeyGen.leakBytes_inj hb⟩
  sat := (secret_sat p hp).imp fun _ =>
    Sig.contract_pre_stackR (sig := prepareSecretKeyMatrixSig p) (by show 3 ≤ 6; decide) rfl (by decide)

theorem public_verified {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    Verified X86_64.target (prepare P p .verifying) (publicContract p X86_64.abi 32) :=
  Verified.of_correct (prepare_correct C hp .verifying) (prepare_ct hp C) (public_implies hp)

theorem secret_verified {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    Verified X86_64.target (prepare P p .signing) (secretContract p X86_64.abi 32) :=
  Verified.of_correct (prepare_correct C hp .signing) (prepare_ct hp C) (secret_implies hp)

end VG.Proof.MlDsa.X86_64.Verify.Prepare
