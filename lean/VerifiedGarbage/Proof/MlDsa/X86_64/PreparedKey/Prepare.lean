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
`maxBounds` (`SP`). Each row is made in `scratch`, its transform reduced
(`canonAt_ok`), and copied (`RI`).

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
abbrev scrLen (p : Params) : Nat := scratchWords p * 8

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
structure TP (p : Params) (k : KeyKind) (σ s : State) : Prop where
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
  key : bytesAt s.mem (pa s (.r14, 0)) (k.len p) = Prepare.key p k σ

theorem small_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ b ∈ pB p k, b.2 < 2 ^ 31 := by decide

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem TP.lay {σ s : State} (hv : PPre p k σ) (h : TP p k σ s) : Lay (pR p k) (pW p k) s := by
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
/-- A piece that writes `ws` keeps `TP`, if it keeps the key. -/
def tpChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 6).all (fun j => keepB (pB p k) ws (sc (oSV + 8 * j)) 8) && ws.all (fun w => inB (pB p k) w.1 w.2)

omit hp in
/-- A piece that writes `ws`, in `scratch`, keeps `TP`. -/
def tsChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  tpChk p k ws && keepB (pB p k) ws (.r14, 0) (k.len p)

theorem TP.step {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hc : tpChk p k ws = true)
    (hk : bytesAt s'.mem (pa s' (.r14, 0)) (k.len p) = bytesAt s.mem (pa s (.r14, 0)) (k.len p)) : TP p k σ s' := by
  have L := h.lay hp hv
  simp only [tpChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hsv, hin⟩ := hc
  refine ⟨hP.rd.trans h.rd, hP.wr.trans h.wr, hP.rsp.trans h.rsp, (hP.bs .rbx (by decide)).trans h.rbx,
    (hP.bs .r14 (by decide)).trans h.r14, (hP.bs .r12 (by decide)).trans h.r12, (hP.bs .r13 (by decide)).trans h.r13,
    fun j hj => by rw [L.keepW hP (hsv j hj)]; exact h.saved j hj, hP.bp.trans h.bp, ?_, hk.trans h.key⟩
  have := L.keepRet hP hin
  rw [h.rsp] at this
  rw [this, h.ret]

theorem TP.stepS {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (hc : tsChk p k ws = true) : TP p k σ s' := by
  simp only [tsChk, Bool.and_eq_true] at hc
  exact h.step hp hv hP hc.1 ((h.lay hp hv).keepBytes hP hc.2)

/-- The key is apart from `prepared`. -/
theorem TP.keyD {σ s : State} (hv : PPre p k σ) (h : TP p k σ s) {o n : Nat} (hn : o + n ≤ keyB p k) :
    Region.Disjoint ⟨pa s (.r14, 0), k.len p⟩ ⟨pa s (.r12, o), n⟩ := by
  have hs := small_all p hp k (mem_kinds k) (.r12, keyB p k) (by simp)
  simp only at hs
  simp only [pa, h.r14, h.r12, BitVec.add_zero]
  exact hv.d1.sub_right (sub_offset' hn (by omega_using [hs]))

/-- A piece that writes in `prepared` keeps `TP`. -/
theorem TP.stepP {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s) {o n : Nat} (hn : o + n ≤ keyB p k)
    (hP : PPostB s s' [((.r12, o), n)]) (hc : tpChk p k [((.r12, o), n)] = true) : TP p k σ s' := by
  refine h.step hp hv hP hc ?_
  have L := h.lay hp hv
  rw [hP.pa (by decide)]
  refine Proof.MlKem.bytesAt_frame hP.frame (fun r hr => ?_)
    (by have := small_all p hp k (mem_kinds k) (.r14, k.len p) (by simp); simp only at this; omega_using [this])
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.keyD hp hv hn
  · have := L.stk (.r14, k.len p) (by simp)
    simp only [pa, BitVec.add_zero]
    exact this.symm

omit hp in
theorem TP.keySlice {σ s : State} (h : TP p k σ s) {off len : Nat} (hl : off + len ≤ k.len p) :
    bytesAt s.mem (pa s (.r14, off)) len = ((Prepare.key p k σ).drop off).take len := by
  rw [← h.key, pa, pa, BitVec.add_zero, Proof.MlKem.bytesAt_slice _ _ hl]

end

/-! ## The prologue and the epilogue -/

theorem scr_big {p : Params} (hp : p ∈ params) : 896 ≤ scrLen p := by revert p; decide

theorem savedIn_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 6, inB (pB p k) (sc (oSV + 8 * j)) 8 = true := by decide +kernel

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem pro_ok {σ : State} (hv : PPre p k σ) :
    WP isa (.block PreparedKey.pro) σ fun s => TP p k σ s ∧ s.gpr .r15 = flag True := by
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
    (by xrun [w0, w1, w2, w3, w4, w5]) (by decide)) fun s ⟨⟨hm, hbx, h14, h12, h13, h15⟩, K⟩ => ⟨?_, h15⟩
  have hf : Frame [⟨σ.gpr .rdx, scrLen p⟩] σ.mem s.mem := by
    rw [hm]
    exact ((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 840 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 848 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 856 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 864 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 872 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 880 (by omega_using [hb]))
  refine ⟨K.2.1, K.2.2, K.gpr (by decide), hbx, h14, h12, h13, fun j hj => ?_, K.gpr (by decide), ?_, ?_⟩
  · simp only [pa, hbx, hm]
    exact stores_read σ.mem (σ.gpr .rdx) (fun j => σ.gpr (savedReg j)) j hj
  · exact hf.readW (Region.contains_self _ _) (by simpa using hv.r3) (by decide)
  · rw [pa, h14, show σ.gpr .rdi + BitVec.ofNat 64 0 = σ.gpr .rdi from BitVec.add_zero _]
    exact Proof.MlKem.bytesAt_frame hf (by simpa using hv.d2) (by have := hv.n1; omega_using [this])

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
  val : AllF p (Prepare.key p k σ) e → ∀ e' < e, PolyIs s.mem (pa s (pS (20 + e'))) (ent (eSeed p (Prepare.key p k σ) e'))

/-- After the first `d` entries, and the bytes of the first `j` seeds, for the entries from `e`. -/
structure GP (p : Params) (k : KeyKind) (e d j : Nat) (σ s : State) : Prop where
  sp : SP p k d σ s
  done : ∀ i < j, bytesAt s.mem (pa s (sc (oSB8 + 34 * i))) 34 = eSeed p (Prepare.key p k σ) (e + i)

/-- What copying `ρ` to seed `j` needs. -/
def rhoChk (p : Params) (k : KeyKind) (j : Nat) : Bool :=
  sepB (pB p k) (.r14, 0) 32 (sc (oSB8 + 34 * j)) 32 && inB (pW p k) (sc (oSB8 + 34 * j)) 32 &&
    tsChk p k [(sc (oSB8 + 34 * j), 32)] && decide (32 ≤ k.len p) &&
    (List.range j).all (fun i => keepB (pB p k) [(sc (oSB8 + 34 * j), 32)] (sc (oSB8 + 34 * i)) 32)

theorem rhoChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 8, rhoChk p k j = true := by decide +kernel

/-- What the writes `ws` keep of `SP`, for the first `e` entries. -/
def spChk (p : Params) (k : KeyKind) (e : Nat) (ws : List (Ptr × Nat)) : Bool :=
  tsChk p k ws && (List.range 8).all (fun i => keepB (pB p k) ws (sc (oSB8 + 34 * i)) 32) &&
    (List.range e).all (fun e' => keepB (pB p k) ws (pS (20 + e')) 1024)

/-- What setting the bytes of seed `j` needs. -/
def slotPChk (p : Params) (k : KeyKind) (j : Nat) : Bool :=
  inB (pW p k) (sc (oSB8 + 34 * j + 32)) 1 && inB (pW p k) (sc (oSB8 + 34 * j + 33)) 1 &&
    spChk p k (p.k * p.ℓ) (wsS j) &&
    (List.range j).all (fun i => keepB (pB p k) (wsS j) (sc (oSB8 + 34 * i)) 34)

theorem slotPChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 8, slotPChk p k j = true := by decide +kernel

/-- What sampling the eight entries from `e` writes. -/
abbrev wsG (p : Params) (e : Nat) : List (Ptr × Nat) := [(pS (20 + e), 8192), (sc (oR8 p), 9216)]

/-- What the eight entries from `e` need. -/
def grpChk (p : Params) (k : KeyKind) (e : Nat) : Bool :=
  rej8Chk (pB p k) (pW p k) (pS (20 + e)) (sc (oR8 p)) && inB (pB p k) (pS (20 + e)) 8192 &&
    inB (pW p k) (pS (20 + e)) 8192 && spChk p k e (wsG p e) && decide (e + 8 ≤ p.k * p.ℓ)

theorem grpChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ g < p.k * p.ℓ / 8, grpChk p k (8 * g) = true := by decide +kernel
theorem grpTail_all : ∀ p ∈ params, ∀ k ∈ kinds, grpChk p k (p.k * p.ℓ - 8) = true := by decide +kernel

theorem spChk_spec {p : Params} {k : KeyKind} {e : Nat} {ws : List (Ptr × Nat)} (h : spChk p k e ws = true) :
    tsChk p k ws = true ∧ (∀ i < 8, keepB (pB p k) ws (sc (oSB8 + 34 * i)) 32 = true) ∧
      ∀ e' < e, keepB (pB p k) ws (pS (20 + e')) 1024 = true := by
  simp only [spChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ)
include hp hv

theorem rho_ok {j : Nat} (hj : j < 8) {s : State} (h : RhoP p k j σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) s (RhoP p k (j + 1) σ) := by
  have hc := rhoChk_all p hp k (mem_kinds k) j hj
  simp only [rhoChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have L := h.t.lay hp hv
  refine WP.mono (Sign.copy_ok (sc (oSB8 + 34 * j)) (.r14, 0) 32 (by decide) (by decide)
    (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) s (L.inR (sepB_spec c1).1)
    (L.inW c2) (L.disj c1)) fun s₁ ⟨hcp, hfr, K⟩ => ?_
  have hP₁ : PPostB s s₁ [(sc (oSB8 + 34 * j), 32)] := postB_of_keep K (by decide) (by simpa using hfr)
  refine ⟨h.t.stepS hp hv hP₁ c3, fun i hi => ?_, by rw [K.gpr (by decide), h.r15]⟩
  rcases (by omega_using [hi] : i < j ∨ i = j) with hi | rfl
  · rw [L.keepBytes hP₁ (c5 i hi), h.rho i hi]
  · rw [hP₁.pa (show Reg.rbx ∈ bases by decide), hcp, h.t.keySlice c4, List.drop_zero]
    rfl

theorem rhos_ok {s : State} (h : TP p k σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa rhos s (SP p k 0 σ) :=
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

/-- The eight entries from `e`, after the first `d`, from `e` to `e + 8`. -/
theorem oct_ok {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : grpChk p k e = true) {s : State}
    (h : SP p k d σ s) : WP isa (aOct P p e) s (SP p k (e + 8) σ) := by
  simp only [grpChk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨hrej, hin⟩, hwa⟩, hG⟩, hl⟩ := hck
  obtain ⟨c1, c2, c3⟩ := spChk_spec hG
  unfold aOct
  refine WP.seq (WP.mono (seqR_ok (I := fun j s => GP p k e d j σ s) 8 0
    (fun j _ hj s hs => slot_ok hp hv (by omega_using [hj]) (by omega_using [hj, hl]) (by omega_using [hde, hl]) hs) s
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₄ g => ?_)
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
  have e₅ : ∀ j, poly4 (pa s₄ (pS (20 + e))) j = pa s₅ (pS (20 + (e + j))) := fun j => by
    rw [pa_poly4, hP₅.pa (show Reg.rbx ∈ bases by decide)]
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
    by rw [h15₅]; exact flag_congr hall, fun hA e' he' => ?_⟩
  obtain ⟨hd, h1⟩ := hall.mpr hA
  rcases (by omega_using [] : e' < e ∨ e ≤ e') with hlt | hge
  · exact L₄.keepPoly hP₅ (c3 e' hlt) (g.sp.val hd e' (by omega_using [hlt, hed]))
  · have hj : e' - e < 8 := by omega_using [he', hge]
    have hr := hred₅ (e' - e) hj
    obtain ⟨_, hb⟩ := hs1 h1 (e' - e) hj
    rw [e₅, show e + (e' - e) = e' by omega_using [hge]] at hr hb
    rw [ite_eq_left (hA e' he')] at hb
    exact ⟨hr, (Option.some.inj hb).symm⟩

theorem matrix_ok {s : State} (h : TP p k σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa (Verify.matrix P p) s (SP p k (p.k * p.ℓ) σ) := by
  unfold Verify.matrix
  refine WP.seq (WP.mono (rhos_ok hp hv h h15) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (seqR_ok (I := fun g => SP p k (8 * g) σ) (p.k * p.ℓ / 8) 0
    (fun g _ hg st hst => oct_ok C hp hv (Nat.le_refl _) (by omega_using [])
      (grpChk_all p hp k (mem_kinds k) g (by omega_using [hg])) hst) s₁ h₁) fun s₂ h₂ => ?_)
  rw [Nat.zero_add] at h₂
  have h4 := kl_ge p hp
  have hm := Nat.div_add_mod (p.k * p.ℓ) 8
  have hlt := Nat.mod_lt (p.k * p.ℓ) (show 8 > 0 by decide)
  unfold aTail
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

/-- Polynomial `i` of row `r` of the matrix key. -/
abbrev pE (p : Params) (k : KeyKind) (r i : Nat) : Ptr := (.r12, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + i))

/-- After `r` rows. -/
structure RP (p : Params) (k : KeyKind) (r : Nat) (σ s : State) : Prop where
  t : TP p k σ s
  r15 : s.gpr .r15 = flag (AllF p (key p k σ) (p.k * p.ℓ))
  val : AllF p (key p k σ) (p.k * p.ℓ) → ∀ e < p.k * p.ℓ, p.ℓ * r ≤ e →
    PolyIs s.mem (pa s (pS (20 + e))) (ent (eSeed p (key p k σ) e))
  rows : ∀ r' < r, PolyIs s.mem (pa s (pE p k r' 0)) (keyPoly p k (key p k σ) r') ∧
    (AllF p (key p k σ) (p.k * p.ℓ) → ∀ c < p.ℓ,
      PolyIs s.mem (pa s (pE p k r' (c + 1))) (ent (aSeed (key p k σ) r' c)))

/-- What the writes `ws`, in `scratch` or in row `r`, keep in row `r`. -/
def rowKeep (p : Params) (k : KeyKind) (r : Nat) (ws : List (Ptr × Nat)) : Bool :=
  (List.range (p.k * p.ℓ)).all (fun e => decide (e < p.ℓ * r) || keepB (pB p k) ws (pS (20 + e)) 1024) &&
    (List.range r).all (fun r' => (List.range (p.ℓ + 1)).all fun i => keepB (pB p k) ws (pE p k r' i) 1024)

abbrev ws1 (p : Params) (r : Nat) : List (Ptr × Nat) := [(pT p.ℓ r, 1024)]
abbrev ws2 (p : Params) (r : Nat) : List (Ptr × Nat) := [(pT p.ℓ r, 1024), (sc oSS, 1024)]
abbrev ws3 (p : Params) (k : KeyKind) (r : Nat) : List (Ptr × Nat) := [(pRow p k r, 1024 * (p.ℓ + 1))]

/-- What decoding the key's polynomial needs. -/
def unpChk (p : Params) (k : KeyKind) (r : Nat) : Bool :=
  match k with
  | .verifying => t1Chk (pB p k) (pW p k) (.r14, 32 + 320 * r) (pT p.ℓ r) && decide (32 + 320 * r + 320 ≤ k.len p)
  | .signing => buChk (pB p k) (pW p k) (.r14, oT0 p r) 416 (pT p.ℓ r) && decide (oT0 p r + 416 ≤ k.len p)

/-- What row `r` needs. -/
def rowChk (p : Params) (k : KeyKind) (r : Nat) : Bool :=
  unpChk p k r && ipChk (pB p k) (pW p k) (pT p.ℓ r) && tsChk p k (ws1 p r) && rowKeep p k r (ws1 p r) &&
    tsChk p k (ws2 p r) && rowKeep p k r (ws2 p r) && tpChk p k (ws3 p k r) && rowKeep p k r (ws3 p k r) &&
    sepB (pB p k) (pT p.ℓ r) (1024 * (p.ℓ + 1)) (pRow p k r) (1024 * (p.ℓ + 1)) &&
    inB (pW p k) (pRow p k r) (1024 * (p.ℓ + 1)) && decide ((pRow p k r).2 < 2 ^ 31) && decide (oP (19 + p.ℓ * r) < 2 ^ 31)

theorem rowChk_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ r < p.k, rowChk p k r = true := by decide +kernel

theorem rowKeep_spec {p : Params} {k : KeyKind} {r : Nat} {ws : List (Ptr × Nat)} (h : rowKeep p k r ws = true) :
    (∀ e < p.k * p.ℓ, p.ℓ * r ≤ e → keepB (pB p k) ws (pS (20 + e)) 1024 = true) ∧
      ∀ r' < r, ∀ i < p.ℓ + 1, keepB (pB p k) ws (pE p k r' i) 1024 = true := by
  simp only [rowKeep, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨fun e he hr => (h.1 e he).resolve_left (by omega_using [hr]), h.2⟩

/-- In row `r`, with the polynomial `f` just before row `r` of `Â`. -/
structure RT (p : Params) (k : KeyKind) (r : Nat) (f : Poly) (σ s : State) : Prop where
  rp : RP p k r σ s
  poly : PolyIs s.mem (pa s (pT p.ℓ r)) f

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ) {r : Nat}
include hp hv

theorem RP.keep {s s' : State} (h : RP p k r σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (ht : TP p k σ s')
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : rowKeep p k r ws = true) : RP p k r σ s' := by
  obtain ⟨c1, c2⟩ := rowKeep_spec hc
  have L := h.t.lay hp hv
  exact ⟨ht, h15.trans h.r15, fun hA e he hr => L.keepPoly hP (c1 e he hr) (h.val hA e he hr), fun r' hr' =>
    ⟨L.keepPoly hP (c2 r' hr' 0 (Nat.succ_pos _)) (h.rows r' hr').1,
      fun hA c hc => L.keepPoly hP (c2 r' hr' (c + 1) (Nat.succ_lt_succ hc)) ((h.rows r' hr').2 hA c hc)⟩⟩

variable {P : Prims} (C : PrimsOk P) (hr : r < p.k)
include hr

include C in
theorem unpack_ok {s : State} (h : RP p k r σ s) :
    WP isa (unpack P p k direct r) s (RT p k r (keyPoly0 p k (key p k σ) r) σ) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cu, _⟩, c1⟩, k1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have L := h.t.lay hp hv
  have fin : ∀ s', PPostB s s' [(pT p.ℓ r, 1024)] → s'.gpr .r15 = s.gpr .r15 →
      PolyIs s'.mem (pa s (pT p.ℓ r)) (keyPoly0 p k (key p k σ) r) → RT p k r (keyPoly0 p k (key p k σ) r) σ s' :=
    fun s' hP h15 hq => ⟨h.keep hp hv hP (h.t.stepS hp hv hP c1) h15 k1, by
      rw [hP.pa (show Reg.rbx ∈ bases by decide)]; exact hq⟩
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
    WP isa (nttAt P (pT p.ℓ r)) s fun s' => RP p k r σ s' ∧
      (Arith.Representation.hat P.montgomery).Is s'.mem (pa s' (pT p.ℓ r)) (keyPoly p k (key p k σ) r) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ci⟩, _⟩, _⟩, c2⟩, k2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  refine WP.mono (ipAt_ok C.ntt (h.rp.t.lay hp hv) ci h.poly.1) fun s' ⟨hP, h15, hq⟩ =>
    ⟨h.rp.keep hp hv hP (h.rp.t.stepS hp hv hP c2) h15 k2, ?_⟩
  rw [show Arith.Representation.Form.canonical.val s.mem (pa s (pT p.ℓ r)) = _ from h.poly.2, keyPoly_eq] at hq
  rw [hP.pa (show Reg.rbx ∈ bases by decide)]
  exact hq

theorem canonRow_ok {mont : Bool} {s : State} (h : RP p k r σ s ∧
      (Arith.Representation.hat mont).Is s.mem (pa s (pT p.ℓ r)) (keyPoly p k (key p k σ) r)) :
    WP isa (canonAt (pT p.ℓ r)) s (RT p k r (keyPoly p k (key p k σ) r) σ) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ci⟩, c1⟩, k1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  simp only [ipChk, Bool.and_eq_true] at ci
  refine WP.mono (canonAt_ok (h.1.t.lay hp hv) ci.1.1.1.2 ci.1.2) fun s' ⟨hP, h15, hq⟩ =>
    ⟨h.1.keep hp hv hP (h.1.t.stepS hp hv hP c1) h15 k1, ?_⟩
  rw [hP.pa (show Reg.rbx ∈ bases by decide)]
  exact canon_polyIs h.2 hq

theorem copyRow_ok {s : State} (h : RT p k r (keyPoly p k (key p k σ) r) σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (pRow p k r) (pT p.ℓ r) (1024 * (p.ℓ + 1))) s (RP p k (r + 1) σ) := by
  have hc := rowChk_all p hp k (mem_kinds k) r hr
  simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, c3⟩, k3⟩, cs⟩, cw⟩, co⟩, co'⟩ := hc
  have hl := kl_le p hp
  have L := h.rp.t.lay hp hv
  refine WP.mono (Sign.copy_ok (pRow p k r) (pT p.ℓ r) (1024 * (p.ℓ + 1)) (by omega_using []) (by omega_using [hl]) co co'
    (show Reg.rbx ≠ .rdi by decide) s (L.inR (sepB_spec cs).1) (L.inW cw) (L.disj cs)) fun s₁ ⟨hcp, hfr, K⟩ => ?_
  have hP₁ : PPostB s s₁ [(pRow p k r, 1024 * (p.ℓ + 1))] := postB_of_keep K (by decide) (by simpa using hfr)
  have hin : (pRow p k r).2 + 1024 * (p.ℓ + 1) ≤ keyB p k := by
    have := MatrixKey.poly_le p (k.len p) hr (Nat.lt_succ_self p.ℓ)
    show matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r) + 1024 * (p.ℓ + 1) ≤ matrixKeyBytes p (k.len p)
    revert this
    generalize matrixKeyBytes p (k.len p) = X
    generalize matrixKeyRows (k.len p) = Y
    generalize (p.ℓ + 1) * r = Z
    intro this
    omega_using [this]
  have h₁ := h.rp.keep hp hv hP₁ (h.rp.t.stepP hp hv hin hP₁ c3) (K.gpr (by decide)) k3
  have e₁ : ∀ i, pa s₁ (pE p k r i) = pa s (pRow p k r) + BitVec.ofNat 64 (1024 * i) := fun i => by
    rw [hP₁.pa (show Reg.r12 ∈ bases by decide)]
    simp only [pa, pRow]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
  have e₂ : ∀ i, pa s (pT p.ℓ r) + BitVec.ofNat 64 (1024 * i) = pa s (pS (19 + p.ℓ * r + i)) := fun i => by
    simp only [pa]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show oP (19 + p.ℓ * r) + 1024 * i = oP (19 + p.ℓ * r + i) by
      simp only [oP]; omega_using []]
  refine ⟨h₁.t, h₁.r15, fun hA e he hr' => h₁.val hA e he
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ r)) hr'), fun r' hr' => ?_⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
  · exact h₁.rows r' hr'
  · refine ⟨?_, fun hA c hc => ?_⟩
    · rw [e₁]
      refine polyIs_copy hcp (by omega_using []) ?_
      rw [e₂]
      exact h.poly
    · rw [e₁]
      refine polyIs_copy hcp (by omega_using [hc]) ?_
      rw [e₂, show 19 + p.ℓ * r' + (c + 1) = 20 + (p.ℓ * r' + c) by omega_using []]
      obtain ⟨er, ec⟩ := rc_eq hc (Eq.refl (p.ℓ * r' + c))
      have := h.rp.val hA (p.ℓ * r' + c) (done_all hr hc) (Nat.le_add_right _ _)
      rwa [eSeed, ← er, ← ec] at this

include C in
theorem row_ok {s : State} (h : RP p k r σ s) : WP isa (PreparedKey.row P p k direct r) s (RP p k (r + 1) σ) :=
  WP.seq (WP.mono (WP.seq (WP.mono (unpack_ok hp hv C hr h) fun _ h₁ =>
      WP.seq (WP.mono (ntt_ok hp hv C hr h₁) fun _ h₂ => canonRow_ok hp hv hr h₂)))
    fun _ h₂ => copyRow_ok hp hv hr h₂)

end

/-! ## The encoded key and the flag -/

/-- What the end needs. -/
def endChk (p : Params) (k : KeyKind) : Bool :=
  decide (0 < k.len p ∧ k.len p % 16 = 0) && decide (k.len p < 2 ^ 31) && inB (pB p k) (.r14, 0) (k.len p) &&
    inB (pW p k) (.r12, 0) (k.len p) && tpChk p k [((.r12, 0), k.len p)] && rowKeep p k p.k [((.r12, 0), k.len p)] &&
    inB (pW p k) (.r12, k.len p) 8 && tpChk p k [((.r12, k.len p), 8)] && rowKeep p k p.k [((.r12, k.len p), 8)] &&
    keepB (pB p k) [((.r12, k.len p), 8)] (.r12, 0) (k.len p)

theorem endChk_all : ∀ p ∈ params, ∀ k ∈ kinds, endChk p k = true := by decide +kernel

/-- After the encoded key is copied. -/
structure EP (p : Params) (k : KeyKind) (σ s : State) : Prop where
  rp : RP p k p.k σ s
  enc : bytesAt s.mem (pa s (.r12, 0)) (k.len p) = key p k σ

/-- At the end. -/
structure FP (p : Params) (k : KeyKind) (σ s : State) : Prop where
  ep : EP p k σ s
  flag : s.mem.readW (pa s (.r12, k.len p)) 64 = Verify.flag (AllF p (key p k σ) (p.k * p.ℓ))

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params) {σ : State} (hv : PPre p k σ)
include hp hv

theorem copyKey_ok {s : State} (h : RP p k p.k σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (.r12, 0) (.r14, 0) (k.len p)) s (EP p k σ) := by
  have hc := endChk_all p hp k (mem_kinds k)
  simp only [endChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have L := h.t.lay hp hv
  have hin : 0 + k.len p ≤ keyB p k := by
    have : k.len p + 8 ≤ keyB p k := MatrixKey.len_le p (k.len p)
    omega_using [this]
  refine WP.mono (Sign.copy_ok (.r12, 0) (.r14, 0) (k.len p) c0 c1 (by decide) (by decide) (by decide) s (L.inR c2) (L.inW c3)
    (h.t.keyD hp hv hin)) fun s₁ ⟨hcp, hfr, K⟩ => ?_
  have hP₁ : PPostB s s₁ [((.r12, 0), k.len p)] := postB_of_keep K (by decide) (by simpa using hfr)
  refine ⟨h.keep hp hv hP₁ (h.t.stepP hp hv hin hP₁ c4) (K.gpr (by decide)) c5, ?_⟩
  rw [hP₁.pa (show Reg.r12 ∈ bases by decide), hcp]
  exact h.t.key

theorem setFlag_ok {s : State} (h : EP p k σ s) : WP isa (.block (setFlag p k)) s (FP p k σ) := by
  have hc := endChk_all p hp k (mem_kinds k)
  simp only [endChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  have L := h.rp.t.lay hp hv
  have hin := L.inW c1
  have hle : k.len p + 8 ≤ keyB p k := MatrixKey.len_le p (k.len p)
  simp only [pa] at hin
  unfold setFlag
  refine WP.mono (WP.keep [] (Q := fun s' => s'.mem = s.mem.writeW (s.gpr .r12 + BitVec.ofNat 64 (k.len p)) (s.gpr .r15))
    (by xrun [hin]) (by rfl)) fun s₁ ⟨hm, K⟩ => ?_
  have hP₁ : PPostB s s₁ [((.r12, k.len p), 8)] := postB_of_keep K (by decide) (by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
  refine ⟨⟨h.rp.keep hp hv hP₁ (h.rp.t.stepP hp hv hle hP₁ c2) (K.gpr (by decide)) c3,
    by rw [L.keepBytes hP₁ c4]; exact h.enc⟩, ?_⟩
  rw [hP₁.pa (show Reg.r12 ∈ bases by decide), hm, ← h.rp.r15]
  exact Mem.readW_writeW_self64 _ _ _

variable {P : Prims} (C : PrimsOk P)
include C

/-- Correctness. -/
theorem prepare_ok : WP isa (prepare P p k) σ fun s => ∃ s₀, FP p k σ s₀ ∧ s.mem = s₀.mem ∧ gprPreserved σ s := by
  unfold prepare
  refine WP.seq (WP.mono (pro_ok hp hv) fun s₁ ⟨h₁, f₁⟩ => ?_)
  refine WP.seq (WP.mono (matrix_ok C hp hv h₁ f₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (seqR_ok (I := fun r => RP p k r σ) p.k 0 (fun r _ hr _ h => row_ok hp hv C (by omega_using [hr]) h) s₂
    ⟨h₂.t, h₂.r15, fun hA e he _ => h₂.val hA e he, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₃ h₃ => ?_)
  rw [Nat.zero_add] at h₃
  refine WP.seq (WP.mono (copyKey_ok hp hv h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (setFlag_ok hp hv h₄) fun s₅ h₅ => ?_)
  exact WP.mono (epi_ok hp hv h₅.ep.rp.t) fun s₆ ⟨hm, hg⟩ => ⟨s₅, h₅, hm, hg⟩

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

theorem RVP.lrel {I : State → State → Prop} (hI : ∀ σ s, I σ s → TP p k σ s) {x y : State} (h : RVP p k I x y) :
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
theorem epi_tr {I : State → State → Prop} (hI : ∀ σ s, I σ s → TP p k σ s) :
    RelCT isa (RVP p k I) (.block epi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [(hI _ _ h₁).rbx, (hI _ _ h₂).rbx, pub.2.2.1]) (by taint_decide)

theorem rho_tr {j : Nat} (hj : j < 8) :
    RelCT isa (RVP p k (RhoP p k j)) (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) (RVP p k (RhoP p k (j + 1))) :=
  relInv (fun _ _ hv h => rho_ok hp hv hj h)
    (Sign.copy_tr (by decide) (by decide) (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) fun _ _ h =>
      have L := (RVP.lrel hp (fun _ _ h => h.t) h).2.2
      ⟨L.1 .rbx (by decide), L.1 .r14 (by decide)⟩)

theorem slot_tr {e d j : Nat} (hj : j < 8) (he : e + j < p.k * p.ℓ) (hd : d ≤ p.k * p.ℓ) :
    RelCT isa (RVP p k (GP p k e d j)) (.block (setSR p e j)) (RVP p k (GP p k e d (j + 1))) :=
  relInv (fun _ _ hv h => slot_ok hp hv hj he hd h)
    (slotBlock_tr fun _ _ h => (RVP.lrel hp (fun _ _ g => g.sp.t) h).2.2.1 .rbx (by decide))

variable {P : Prims} (C : PrimsOk P)
include C

theorem oct_tr {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : grpChk p k e = true) :
    RelCT isa (RVP p k (SP p k d)) (aOct P p e) (RVP p k (SP p k (e + 8))) := by
  have hck' := hck
  simp only [grpChk, Bool.and_eq_true, decide_eq_true_eq] at hck'
  obtain ⟨⟨⟨⟨hrej, hin⟩, _⟩, _⟩, hl⟩ := hck'
  refine relInv (fun σ s hv h => oct_ok C hp hv hed hde hck h) ?_
  unfold aOct
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RVP p k (GP p k e d j)) 8 0 fun j _ hj =>
    slot_tr hp (by omega_using [hj]) (by omega_using [hj, hl]) (by omega_using [hde, hl]))
    (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, s₁, s₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
      ⟨s₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨s₂, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h) ?_
  unfold sampled8
  refine RelCT.seq (RelCT.sameBAnd (rej8At_tr C.rej8 C.rej8Ret (layOkP hp k) hrej fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (RVP.lrel hp (fun _ _ g => g.sp.t) h).2.2))
    (sampledTail8_tr (ptr_ok (layOkP hp k) hin) (show Reg.rbx ∈ bases by decide) (by decide))
  · have L := RVP.lrel hp (fun _ _ g => g.sp.t) h
    obtain ⟨σ₁, σ₂, _, _, pub, gx, gy⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, bytes272 fun i hi => by
      rw [gx.seed hi, gy.seed hi]; unfold eSeed aSeed; rw [pub.2.2.2.2]⟩
  · have L := RVP.lrel hp (fun _ _ g => g.sp.t) h
    exact ⟨WP.mono (rej8At_ok C.rej8 L.1 hrej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej8At_ok C.rej8 L.2.1 hrej) fun _ h' => ⟨_, h'.1⟩⟩

theorem matrix_tr :
    RelCT isa (RVP p k fun σ s => TP p k σ s ∧ s.gpr .r15 = flag True) (Verify.matrix P p) (RVP p k (SP p k (p.k * p.ℓ))) := by
  unfold Verify.matrix
  refine RelCT.seq (R := RVP p k (SP p k 0)) (relInv (fun σ s hv h => rhos_ok hp hv h.1 h.2) ?_)
    (RelCT.seq (R := RVP p k (SP p k (8 * (p.k * p.ℓ / 8)))) ?_ ?_)
  · unfold rhos
    exact RelCT.mono (seqR_tr (R := fun j => RVP p k (RhoP p k j)) 8 0 fun j _ hj => rho_tr hp (by omega_using [hj]))
      (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
        ⟨h₁.1, fun _ h => absurd h (Nat.not_lt_zero _), h₁.2⟩, ⟨h₂.1, fun _ h => absurd h (Nat.not_lt_zero _), h₂.2⟩⟩)
      fun _ _ _ => trivial
  · have := seqR_tr (R := fun g => RVP p k (SP p k (8 * g))) (f := aGrp P p) (p.k * p.ℓ / 8) 0 fun g _ hg =>
      oct_tr hp C (Nat.le_refl _) (by omega_using []) (grpChk_all p hp k (mem_kinds k) g (by omega_using [hg]))
    rwa [Nat.zero_add] at this
  · have h4 := kl_ge p hp
    have hm := Nat.div_add_mod (p.k * p.ℓ) 8
    have hlt := Nat.mod_lt (p.k * p.ℓ) (show 8 > 0 by decide)
    unfold aTail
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
  simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cu, ci⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, co⟩, co'⟩ := hc
  have hl := kl_le p hp
  have hS := layOkP hp k
  have ci' : inB (pR p k ++ pW p k) (pT p.ℓ r) 1024 = true := by
    simp only [ipChk, Bool.and_eq_true] at ci; exact ci.1.1.1.2
  refine RelCT.seq (R := RVP p k fun σ s => RT p k r (keyPoly p k (key p k σ) r) σ s)
    (RelCT.seq (R := RVP p k fun σ s => RT p k r (keyPoly0 p k (key p k σ) r) σ s)
    (relInv (fun σ s hv h => unpack_ok hp hv C hr h) ?_)
    (RelCT.seq (R := RVP p k fun σ s => RP p k r σ s ∧
        (Arith.Representation.hat P.montgomery).Is s.mem (pa s (pT p.ℓ r)) (keyPoly p k (key p k σ) r))
      (relInv (fun σ s hv h => ntt_ok hp hv C hr h) (ipAt_tr C.ntt hS ci fun x y h => ?_))
      (relInv (fun σ s hv h => canonRow_ok hp hv hr h) (canonAt_tr (ptr_ok hS ci') (show Reg.rbx ∈ bases by decide)
        fun x y h => (RVP.lrel hp (fun _ _ h => h.1.t) h).2.2))))
    (relInv (fun σ s hv h => copyRow_ok hp hv hr h)
      (Sign.copy_tr (by omega_using []) (by omega_using [hl]) co co' (show Reg.rbx ≠ .rdi by decide) fun x y h => ?_))
  · cases k
    · simp only [unpChk, Bool.and_eq_true] at cu
      exact unpackT1At_tr C.unpackT1 hS cu.1 fun _ _ h => RVP.lrel hp (fun _ _ h => h.t) h
    · simp only [unpChk, Bool.and_eq_true] at cu
      exact bitUnpackAt_tr C.bitUnpack hS (by decide) (by decide) cu.1 fun _ _ h => RVP.lrel hp (fun _ _ h => h.t) h
  · have L := RVP.lrel hp (fun _ _ h => h.rp.t) h
    obtain ⟨_, _, _, _, _, hx, hy⟩ := h
    exact ⟨L.1, L.2.1, hx.poly.1, hy.poly.1, L.2.2⟩
  · have L := (RVP.lrel hp (fun _ _ h => h.rp.t) h).2.2
    exact ⟨L.1 .r12 (by decide), L.1 .rbx (by decide)⟩

/-- The code leaks the pointers and `ρ`. -/
theorem prepare_ct : ConstantTime isa (PPre p k) (PPub p k) (prepare P p k) := by
  have hc := endChk_all p hp k (mem_kinds k)
  simp only [endChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  refine relStart (Q := fun _ _ => True) ?_
  unfold prepare
  refine RelCT.seq (relInv (fun σ s hv h => by subst h; exact pro_ok hp hv) pro_tr) (RelCT.seq (matrix_tr hp C) ?_)
  refine RelCT.seq (R := RVP p k (RP p k p.k)) ?_ (RelCT.seq (R := RVP p k (EP p k)) ?_
    (RelCT.seq (R := RVP p k (FP p k)) ?_ (epi_tr fun _ _ h => h.ep.rp.t)))
  · have := seqR_tr (R := fun r => RVP p k (RP p k r)) (f := PreparedKey.row P p k direct) p.k 0 fun r _ hr =>
      row_tr hp C (by omega_using [hr])
    rw [Nat.zero_add] at this
    exact RelCT.mono this (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
      ⟨h₁.t, h₁.r15, fun hA e he _ => h₁.val hA e he, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨h₂.t, h₂.r15, fun hA e he _ => h₂.val hA e he, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) fun _ _ h => h
  · exact relInv (fun σ s hv h => copyKey_ok hp hv h) (Sign.copy_tr c0 c1 (by decide) (by decide) (by decide) fun x y h =>
      have L := (RVP.lrel hp (fun _ _ h => h.t) h).2.2
      ⟨L.1 .r12 (by decide), L.1 .r14 (by decide)⟩)
  · exact relInv (fun σ s hv h => setFlag_ok hp hv h) (Sign.block_tr (rs := [.r12]) rfl fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (RVP.lrel hp (fun _ _ h => h.rp.t) h).2.2.1 .r12 (by decide))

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
  have oct : ∀ e, SameQ q (aOct P p e) (aOct P0 p e) := fun e => SameQ.seq rfl (SameQ.sampled8 (SameQ.call h8 _) _)
  have un : ∀ r, SameQ q (unpack P p k direct r) (unpack P0 p k direct r) := fun r => by
    cases k <;> exact SameQ.call hu _
  exact SameQ.seq rfl ((SameQ.seq rfl ((SameQ.seqR (fun g => oct (8 * g)) _ _).seq (SameQ.seqR (fun _ => oct _) _ _))).seq
    ((SameQ.seqR (fun r => ((un r).seq ((SameQ.call hn _).seq rfl)).seq rfl) _ _).seq rfl))

theorem prepare_c (hn : ctlOk P.ntt = true) (h8 : ctlOk P.rej8 = true) (hu : ctlOk (unpackCode P k) = true) :
    SameC (prepare P p k) (prepare P0 p k) := by
  have oct : ∀ e, SameC (aOct P p e) (aOct P0 p e) := fun e => SameC.seq rfl (SameC.sampled8 (SameC.call h8 _) _)
  have un : ∀ r, SameC (unpack P p k direct r) (unpack P0 p k direct r) := fun r => by
    cases k <;> exact SameC.call hu _
  exact SameC.seq rfl ((SameC.seq rfl ((SameC.seqR (fun g => oct (8 * g)) _ _).seq (SameC.seqR (fun _ => oct _) _ _))).seq
    ((SameC.seqR (fun r => ((un r).seq ((SameC.call hn _).seq rfl)).seq rfl) _ _).seq rfl))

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
  have h12 := h.ep.rp.t.r12
  refine Prepared.of ?_ ?_ (fun r hr => ?_) fun hA r hr c hc => ?_
  · have e := h.ep.enc
    rwa [show pa s (.r12, 0) = σ.gpr .rsi by simp only [pa, h12, BitVec.add_zero]] at e
  · have e := h.flag
    rw [pa, h12] at e
    exact e
  · have e := (h.ep.rp.rows r hr).1
    rw [pa, h12] at e
    exact e
  · have e := (h.ep.rp.rows r hr).2 hA c hc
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

theorem public_sat : ∀ p ∈ params, ∃ s, (publicContract p X86_64.abi 80).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa44 .verifying
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa65 .verifying
  · sig_implies_sat [publicContract, preparePublicKeyMatrixSig, X86_64.abi, VG.X86_64.argRegs] [prepSat] using
      prepSat mlDsa87 .verifying

theorem secret_sat : ∀ p ∈ params, ∃ s, (secretContract p X86_64.abi 80).pre s := by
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
