module

public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Flag
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-!
# ML-DSA verification on x86-64: the contract, the layout and the invariant

The precondition of the shared contract `verifyContract p X86_64.abi 32`,
spelled out (`VPre`); the layout of the function's buffers (`pk`, `mu`, `sig`
read in `r14`, `r12`, `r13`; `scratch` written, in `rbx`: `vR p`, `vW p mk`);
what holds throughout (`T`: the permissions and stack pointer of entry, the
pointers, the caller's callee-saved registers saved in `scratch`, the return
address and the inputs); the prologue and the epilogue.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Impl.MlKem.X86_64 (at_)
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

variable {mk : Bool}

/-- The parameter sets. -/
def params : List Params := [mlDsa44, mlDsa65, mlDsa87]

/-- The size of `scratch` in bytes. -/
abbrev scrLen (p : Params) : Nat := verifyScratchWords p * 8

/-- What verification uses of `scratch` besides the entries of `Â` that it samples, which come after it,
with their samplers' working space. -/
abbrev wsLen : Nat := 1024 * 27

/-- What verification uses of `scratch`, with (`mk`) or without the rows of a matrix key. -/
abbrev scL (p : Params) (mk : Bool) : Nat := if mk then wsLen else scrLen p

/-- The bytes of `scratch` that the caller of an entry for a key of the form `k` gives. -/
abbrev scrE (p : Params) (k : Impl.MlDsa.KeyForm) : Nat := VG.Impl.MlDsa.verifyWords p k * 8

/-- What the function uses of `scratch`, with the flag `f`, is what its caller gives. -/
theorem scL_le {p : Params} {k : Impl.MlDsa.KeyForm} {f : BitVec 64} (hz : k = .matrix → f ≠ 0) :
    scL p (f != 0) ≤ scrE p k := by
  cases k
  · show (if (f != 0) = true then wsLen else scrLen p) ≤ scrLen p
    split
    · simp only [wsLen, scrLen, verifyScratchWords]; omega_using []
    · exact Nat.le_refl _
  · rw [scL, ite_eq_left (by simpa using hz rfl)]
    simp only [wsLen, scrE]; omega_using [verifyWords_ge p]

/-- The length of the key at `rdi`: the encoded key, or, if the flag `r8` is
set, a matrix key (`MatrixPublicKey`), which begins with it. -/
abbrev pkL (p : Params) (σ : State) : Nat := if σ.gpr .r8 = 0 then p.pkLen else matrixPublicKeyBytes p

theorem pkLen_le_pkL (p : Params) (σ : State) : p.pkLen ≤ pkL p σ := by
  unfold pkL matrixPublicKeyBytes matrixKeyBytes matrixKeyWords matrixKeyRows; split <;> omega_using []

/-- The precondition of `vg_mldsa*_verify_with_cache(pk = rdi, mu = rsi, sig = rdx,
scratch = rcx, matrix = r8)`: that of `verifyContract p X86_64.abi 32`, with a
matrix key at `pk`, which has its rows, if `matrix ≠ 0` (`mk`); `scratch` then need not have room for the
entries of `Â` (`scL`). -/
structure VPre (p : Params) (mk : Bool) (σ : State) : Prop where
  fl : σ.gpr .r8 = 0 ↔ mk = false
  sp : 32 ≤ (σ.gpr .rsp).toNat
  rd : σ.rd = [⟨σ.gpr .rdi, pkL p σ⟩, ⟨σ.gpr .rsi, 64⟩, ⟨σ.gpr .rdx, p.sigLen⟩]
  wr : σ.wr = [⟨σ.gpr .rcx, scL p mk⟩]
  d1 : Region.Disjoint ⟨σ.gpr .rdi, pkL p σ⟩ ⟨σ.gpr .rcx, scL p mk⟩
  d2 : Region.Disjoint ⟨σ.gpr .rsi, 64⟩ ⟨σ.gpr .rcx, scL p mk⟩
  d3 : Region.Disjoint ⟨σ.gpr .rdx, p.sigLen⟩ ⟨σ.gpr .rcx, scL p mk⟩
  r1 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdi, pkL p σ⟩
  r2 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rsi, 64⟩
  r3 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdx, p.sigLen⟩
  r4 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rcx, scL p mk⟩
  k1 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rdi, pkL p σ⟩
  k2 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rsi, 64⟩
  k3 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rdx, p.sigLen⟩
  k4 : (below (σ.gpr .rsp) 32).Disjoint ⟨σ.gpr .rcx, scL p mk⟩
  n1 : (σ.gpr .rdi).toNat + pkL p σ ≤ 2 ^ 64
  n2 : (σ.gpr .rsi).toNat + 64 ≤ 2 ^ 64
  n3 : (σ.gpr .rdx).toNat + p.sigLen ≤ 2 ^ 64
  n4 : (σ.gpr .rcx).toNat + scL p mk ≤ 2 ^ 64
  rows : σ.gpr .r8 ≠ 0 → MatrixRows p (pkDecode p (bytesAt σ.mem (σ.gpr .rdi) p.pkLen)).1
    (preparedPublicPolys p (bytesAt σ.mem (σ.gpr .rdi) p.pkLen)) σ.mem
    (σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.pkLen))

/-- The inputs of a run from `σ`. -/
abbrev vPk (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) p.pkLen
abbrev vMu (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rsi) 64
abbrev vSig (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdx) p.sigLen

/-- The contract the proof is written against. -/
def verifyK (p : Params) : Contract isa where
  pre σ := VPre p (σ.gpr .r8 != 0) σ
  post σ s := let v := fun b => verifyMu p b (vPk p σ) (vMu σ) (vSig p σ)
    (res s = 1 ∧ ∃ b, v b = some true) ∨ (res s = 0 ∧ v minBounds ≠ some true)
  pub σ₁ σ₂ := σ₁.gpr .rdi = σ₂.gpr .rdi ∧ σ₁.gpr .rsi = σ₂.gpr .rsi ∧ σ₁.gpr .rdx = σ₂.gpr .rdx ∧
    σ₁.gpr .rcx = σ₂.gpr .rcx ∧ σ₁.gpr .rsp = σ₂.gpr .rsp ∧ vPk p σ₁ = vPk p σ₂ ∧ vMu σ₁ = vMu σ₂ ∧
    vSig p σ₁ = vSig p σ₂ ∧ σ₁.gpr .r8 = σ₂.gpr .r8

theorem VPre.mk0 {p : Params} {σ : State} (h : VPre p mk σ) (h8 : σ.gpr .r8 = 0) : mk = false := h.fl.mp h8

/-! ## The layout -/

/-- `pk`, `mu` and `sig`. -/
abbrev vR (p : Params) : List (Reg × Nat) := [(.r14, p.pkLen), (.r12, 64), (.r13, p.sigLen)]
/-- `scratch`. -/
abbrev vW (p : Params) (mk : Bool) : List (Reg × Nat) := [(.rbx, scL p mk)]
abbrev vB (p : Params) (mk : Bool) : List (Reg × Nat) := vR p ++ vW p mk

/-- The register saved at `scratch + 840 + 8k`. -/
abbrev savedReg (k : Nat) : Reg := savedRegs.getD k .rbx

/-- What holds throughout a run from `σ`. -/
structure T (p : Params) (σ s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbx : s.gpr .rbx = σ.gpr .rcx
  r14 : s.gpr .r14 = σ.gpr .rdi
  r12 : s.gpr .r12 = σ.gpr .rsi
  r13 : s.gpr .r13 = σ.gpr .rdx
  saved : ∀ k < 6, s.mem.readW (pa s (sc (oSV + 8 * k))) 64 = σ.gpr (savedReg k)
  /-- `rbp` is never written. -/
  bp : s.gpr .rbp = σ.gpr .rbp
  ret : s.mem.readW (σ.gpr .rsp) 64 = σ.mem.readW (σ.gpr .rsp) 64
  pk : bytesAt s.mem (pa s (.r14, 0)) p.pkLen = vPk p σ
  mu : bytesAt s.mem (pa s (.r12, 0)) 64 = vMu σ
  sig : bytesAt s.mem (pa s (.r13, 0)) p.sigLen = vSig p σ
  /-- The flag `r8` of entry, at `FL`. -/
  flag : s.mem.readW (pa s (sc oFL)) 64 = σ.gpr .r8
  /-- Memory changed only where the function may write: `scratch` and its stack. -/
  fr : Frame (σ.wr ++ [below (σ.gpr .rsp) 32]) σ.mem s.mem

theorem vB_small {p : Params} (hp : p ∈ params) : ∀ b ∈ vB p mk, b.2 < 2 ^ 31 := by
  revert p mk; decide

/-- The layout with the first `L` bytes of the key at `r14`. -/
theorem T.layL {p : Params} {L : Nat} {σ s : State} (hL : L ≤ pkL p σ)
    (hsm : ∀ b ∈ [(Reg.r14, L), (.r12, 64), (.r13, p.sigLen)] ++ vW p mk, b.2 < 2 ^ 31) (hv : VPre p mk σ) (h : T p σ s) :
    Lay [(.r14, L), (.r12, 64), (.r13, p.sigLen)] (vW p mk) s := by
  have hsub : Region.Sub ⟨σ.gpr .rdi, L⟩ ⟨σ.gpr .rdi, pkL p σ⟩ := Region.sub_prefix hL
  have hd1 := hv.d1.sub_left hsub
  have hk1 := hv.k1.sub_right hsub
  have hr1 := hv.r1.sub_right hsub
  have hn1 : (σ.gpr .rdi).toNat + L ≤ 2 ^ 64 := by have := hv.n1; omega_using [hL, this]
  have mem : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr =>
    ⟨r, by rw [h.rd, h.wr]; exact hr, Region.contains_self _ _⟩
  refine ⟨hsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h.rsp]; exact hv.sp⟩
  · intro b hb b' hb' hne hw
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      simp only [wRegs, List.mem_singleton, ne_eq, not_true_eq_false, reduceCtorEq, or_self] at hne hw <;> simp only [h.rbx, h.r14, h.r12, h.r13]
    all_goals first | exact hd1 | exact hv.d2 | exact hv.d3 | exact hd1.symm | exact hv.d2.symm |
      exact hv.d3.symm
  · intro b hb
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.r13, h.rsp]
    exacts [hk1, hv.k2, hv.k3, hv.k4]
  · intro b hb
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.r13]
    exacts [hn1, hv.n2, hv.n3, hv.n4]
  · intro b hb
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.r13]
    · exact ⟨⟨σ.gpr .rdi, pkL p σ⟩, by rw [h.rd, h.wr, hv.rd]; simp, by
        simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact hL⟩
    · exact mem ⟨σ.gpr .rsi, 64⟩ (by rw [hv.rd]; simp)
    · exact mem ⟨σ.gpr .rdx, p.sigLen⟩ (by rw [hv.rd]; simp)
    · exact mem ⟨σ.gpr .rcx, scL p mk⟩ (by rw [hv.wr]; simp)
  · intro b hb
    simp only [vW, List.mem_singleton] at hb
    subst hb
    exact ⟨_, by rw [h.wr, hv.wr, h.rbx]; simp, Region.contains_self _ _⟩
  · intro b hb
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [h.rbx, h.r14, h.r12, h.r13, h.rsp]
    exacts [hr1, hv.r2, hv.r3, hv.r4]
  · intro b hb
    simp only [vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [bases, List.mem_cons, true_or, or_true]

theorem T.lay {p : Params} (hp : p ∈ params) {σ s : State} (hv : VPre p mk σ) (h : T p σ s) : Lay (vR p) (vW p mk) s :=
  T.layL (pkLen_le_pkL p σ) (vB_small hp) hv h

/-- A piece that writes `ws` keeps `T`: the saved registers, the inputs, and
the regions written within the layout. -/
def tChk (p : Params) (mk : Bool) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 6).all (fun k => keepB (vB p mk) ws (sc (oSV + 8 * k)) 8) && ws.all (fun w => inB (vB p mk) w.1 w.2) &&
    keepB (vB p mk) ws (.r14, 0) p.pkLen && keepB (vB p mk) ws (.r12, 0) 64 && keepB (vB p mk) ws (.r13, 0) p.sigLen &&
    keepB (vB p mk) ws (sc oFL) 8 && ws.all (fun w => inB (vW p mk) w.1 w.2)

theorem tChk_nil : ∀ p ∈ params, ∀ mk : Bool, tChk p mk [] = true := by decide

theorem T.step {p : Params} (hp : p ∈ params) {σ s s' : State} (hv : VPre p mk σ) (h : T p σ s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hc : tChk p mk ws = true) : T p σ s' := by
  have L := h.lay hp hv
  simp only [tChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨hsv, hin⟩, hpk⟩, hmu⟩, hsig⟩, hfl⟩, hww⟩ := hc
  refine ⟨hP.rd.trans h.rd, hP.wr.trans h.wr, hP.rsp.trans h.rsp, (hP.bs .rbx (by decide)).trans h.rbx,
    (hP.bs .r14 (by decide)).trans h.r14, (hP.bs .r12 (by decide)).trans h.r12, (hP.bs .r13 (by decide)).trans h.r13,
    fun k hk => ?_, hP.bp.trans h.bp, ?_, by rw [L.keepBytes hP hpk]; exact h.pk, by rw [L.keepBytes hP hmu]; exact h.mu,
    by rw [L.keepBytes hP hsig]; exact h.sig, by rw [L.keepW hP hfl]; exact h.flag,
    h.fr.trans (Frame.sub hP.frame fun r hr => ?_)⟩
  · rw [L.keepW hP (hsv k hk)]; exact h.saved k hk
  · have := L.keepRet hP hin
    rw [h.rsp] at this
    rw [this, h.ret]
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
      have hi := hww w hw'
      obtain ⟨r', hr', hc⟩ := L.inW hi
      obtain ⟨n, hn, hl⟩ := inB_spec hi
      have := L.small _ (List.mem_append_right _ hn)
      refine ⟨r', List.mem_append_left _ (h.wr ▸ hr'), fun x hx => ?_⟩
      have hx' : (x - pa s w.1).toNat + 1 ≤ w.2 := hx
      have e : x = pa s w.1 + BitVec.ofNat 64 (x - pa s w.1).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact VG.CallLay.contains_trans hc hx' (by omega)
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by rw [h.rsp]; exact fun _ h => h⟩


/-! ## Entry and exit -/

theorem readW_writeW_slot (m : Mem) (a : Addr) {x y : Nat} (v : BitVec 64) (hxy : x + 8 ≤ y ∨ y + 8 ≤ x)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (m.writeW (a + BitVec.ofNat 64 y) v).readW (a + BitVec.ofNat 64 x) 64 = m.readW (a + BitVec.ofNat 64 x) 64 := by
  refine Mem.readW_writeW_sep ?_ (by decide)
  rcases hxy with h | h
  · exact (off_disj (p := a) h (by omega_using [hy])).sep (Region.contains_self _ _) (Region.contains_self _ _)
  · exact (off_disj (p := a) h (by omega_using [hx])).symm.sep (Region.contains_self _ _) (Region.contains_self _ _)

/-- The six stores of `pro`: each slot holds its register. -/
theorem stores_read (m : Mem) (a : Addr) (v : Nat → BitVec 64) : ∀ k < 6,
    ((((((m.writeW (a + BitVec.ofNat 64 840) (v 0)).writeW (a + BitVec.ofNat 64 848) (v 1)).writeW
      (a + BitVec.ofNat 64 856) (v 2)).writeW (a + BitVec.ofNat 64 864) (v 3)).writeW (a + BitVec.ofNat 64 872)
      (v 4)).writeW (a + BitVec.ofNat 64 880) (v 5)).readW (a + BitVec.ofNat 64 (oSV + 8 * k)) 64 = v k := by
  intro k hk
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := omega_using []) only [oSV, Nat.reduceMul, Nat.reduceAdd, readW_writeW_slot, Mem.readW_writeW_self64]

theorem pro_eq : proF = [.store (at_ .rcx 840) .rbx, .store (at_ .rcx 848) .r14, .store (at_ .rcx 856) .r12,
    .store (at_ .rcx 864) .r13, .store (at_ .rcx 872) .rbp, .store (at_ .rcx 880) .r15, .mov .rbx (.reg .rcx),
    .mov .r14 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx), .mov32 .r15 (.imm 1),
    .store (at_ .rcx 888) .r8] := rfl

theorem scr_big {p : Params} (hp : p ∈ params) : 896 ≤ scL p mk := by revert p mk; decide

theorem pro_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) :
    WP isa (.block proF) σ fun s => T p σ s ∧ s.gpr .r15 = flag True := by
  have hb := scr_big (mk := mk) hp
  have hS : ⟨σ.gpr .rcx, scL p mk⟩ ∈ σ.wr := by rw [hv.wr]; simp
  have hsl : scL p mk < 2 ^ 64 := by exact Nat.lt_trans (vB_small (mk := mk) hp (.rbx, scL p mk) (by simp)) (by decide)
  have c : ∀ o, o + 8 ≤ scL p mk → (⟨σ.gpr .rcx, scL p mk⟩ : Region).Contains (σ.gpr .rcx + BitVec.ofNat 64 o) 8 :=
    fun o ho => contains_offset' ho hsl
  have w : ∀ o, o + 8 ≤ scL p mk → InRegions σ.wr (σ.gpr .rcx + BitVec.ofNat 64 o) 8 := fun o ho => ⟨_, hS, c o ho⟩
  have w0 := w 840 (by omega_using [hb]); have w1 := w 848 (by omega_using [hb]); have w2 := w 856 (by omega_using [hb])
  have w3 := w 864 (by omega_using [hb]); have w4 := w 872 (by omega_using [hb]); have w5 := w 880 (by omega_using [hb])
  have w6 := w 888 (by omega_using [hb])
  rw [pro_eq]
  refine WP.mono (WP.keep [.rbx, .r14, .r12, .r13, .r15] (Q := fun s =>
    s.mem = ((((((σ.mem.writeW (σ.gpr .rcx + BitVec.ofNat 64 840) (σ.gpr .rbx)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 848) (σ.gpr .r14)).writeW (σ.gpr .rcx + BitVec.ofNat 64 856) (σ.gpr .r12)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 864) (σ.gpr .r13)).writeW (σ.gpr .rcx + BitVec.ofNat 64 872) (σ.gpr .rbp)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 880) (σ.gpr .r15)).writeW (σ.gpr .rcx + BitVec.ofNat 64 888) (σ.gpr .r8) ∧
    s.gpr .rbx = σ.gpr .rcx ∧ s.gpr .r14 = σ.gpr .rdi ∧ s.gpr .r12 = σ.gpr .rsi ∧ s.gpr .r13 = σ.gpr .rdx ∧
    s.gpr .r15 = 1)
    (by xrun [w0, w1, w2, w3, w4, w5, w6]) (by decide)) fun s ⟨⟨hm, hbx, h14, h12, h13, h15⟩, k⟩ => ⟨?_, h15⟩
  have hf : Frame [⟨σ.gpr .rcx, scL p mk⟩] σ.mem s.mem := by
    rw [hm]
    exact ((((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 840 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 848 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 856 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 864 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 872 (by omega_using [hb]))).writeW
      (List.mem_singleton_self _) _ (c 880 (by omega_using [hb]))).writeW (List.mem_singleton_self _) _ (c 888 (by omega_using [hb])))
  have hsp : s.gpr .rsp = σ.gpr .rsp := k.gpr (by decide)
  have z : ∀ x : Addr, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  refine ⟨k.2.1, k.2.2, hsp, hbx, h14, h12, h13, fun j hj => ?_, k.gpr (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pa, hbx, hm]
    rw [readW_writeW_slot _ _ _ (by unfold oSV; omega_using [hj]) (by unfold oSV; omega_using [hj]) (by omega_using [])]
    exact stores_read σ.mem (σ.gpr .rcx) (fun j => σ.gpr (savedReg j)) j hj
  · exact hf.readW (Region.contains_self _ _) (by simpa using hv.r4) (by decide)
  · rw [pa, h14, z]
    have hk := pkLen_le_pkL p σ
    exact Proof.MlKem.bytesAt_frame hf (by simpa using hv.d1.sub_left (Region.sub_prefix hk))
      (by have := hv.n1; omega_using [hk, this])
  · rw [pa, h12, z]
    exact Proof.MlKem.bytesAt_frame hf (by simpa using hv.d2) (by decide)
  · rw [pa, h13, z]
    exact Proof.MlKem.bytesAt_frame hf (by simpa using hv.d3) (by have := hv.n3; omega_using [this])
  · simp only [pa, hbx, hm, oFL]
    exact Mem.readW_writeW_self64 _ _ _
  · exact Frame.sub hf fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_left _ (by rw [hv.wr]; simp), fun _ h => h⟩

theorem epi_eq : epi = [.mov32 .rax (.reg .r15), .mov .r15 (.mem (at_ .rbx 880)),
    .mov .r13 (.mem (at_ .rbx 864)), .mov .r12 (.mem (at_ .rbx 856)), .mov .r14 (.mem (at_ .rbx 848)),
    .mov .rbx (.mem (at_ .rbx 840))] := rfl

theorem saved_in {p : Params} (hp : p ∈ params) : ∀ k < 6, inB (vB p mk) (sc (oSV + 8 * k)) 8 = true := by
  revert p mk; decide

theorem epi_ok {p : Params} (hp : p ∈ params) {σ s : State} (hv : VPre p mk σ) (h : T p σ s) :
    WP isa (.block epi) s fun s' => res s' = (s.gpr .r15).setWidth 32 ∧ gprPreserved σ s' := by
  have L := h.lay hp hv
  have hin : ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8 := by
    have hk : ∀ k < 6, inB (vB p mk) (sc (oSV + 8 * k)) 8 = true := saved_in hp
    exact fun k hkk => L.inR (hk k hkk)
  have e : ∀ k < 6, s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 64 = σ.gpr (savedReg k) :=
    fun k hk => h.saved k hk
  have i : ∀ k < 6, InRegions (s.rd ++ s.wr) (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 8 := hin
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
    s'.gpr .rax = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32) ∧ s'.gpr .r15 = σ.gpr .r15 ∧
    s'.gpr .r13 = σ.gpr .r13 ∧ s'.gpr .r12 = σ.gpr .r12 ∧ s'.gpr .r14 = σ.gpr .r14 ∧
    s'.gpr .rbx = σ.gpr .rbx ∧ s'.mem = s.mem) (by xrun [i0, i1, i2, i3, i5, e0, e1, e2, e3, e5]) (by decide))
    fun s' ⟨⟨hax, h15, h13, h12, h14, hbx, hm⟩, k⟩ => ⟨?_, ⟨fun r hr => ?_, ?_⟩⟩
  · simp only [res, hax]; apply BitVec.eq_of_toNat_eq; simp
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hbx, by rw [k.gpr (by decide), h.bp], by rw [k.gpr (by decide), h.rsp], h12, h13, h14, h15]
  · rw [hm]; exact h.ret

end VG.Proof.MlDsa.X86_64.Verify
