module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.CallPack
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Pack
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Sample
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Blocks
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Prepare
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
import all Init.Data.Nat.Bitwise.Basic

/-!
# ML-DSA on AArch64: preparing matrix keys

`prepare P p k` (`Impl/MlDsa/AArch64/PreparedKey/Prepare.lean`) writes the
matrix key of the key at `x0`. The layout: `key` (in `x25`) read, `prepared`
(in `x27`) and `scratch` (in `x26`) written. `x24` is 1 exactly if every entry
of `Â` so far is sampled from the first 1008 bytes of its seed's output
(`AllF`), so it is a function of `ρ` (`SP`). Every polynomial is made in `prepared`:
the entries of `Â` (`SM` while those just sampled move to their places), and then the
polynomial of the key before each row (`RP`).

Everything is public but the bytes of the key after `ρ`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.PreparedKey

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.AArch64.KeyGen hiding enter
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg callAt setB and24 seqR setIdx3)
open VG.Impl.MlKem.AArch64 (copy32)
open VG.Proof.MlKem.AArch64 (Keep Only wp_addImm wp_nil wp_strx)
open VG.Proof.MlDsa.AArch64.Verify (flag flag_congr and_flag)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.Verify (vRho aSeed)
open VG.Proof.MlDsa.Prepare

/-- The stack of each call. -/
abbrev stk : Nat := 80

/-- Whether the three seeds at `a` all have their samples (`Full`). -/
def Full3 (m : Mem) (a : Addr) : Prop := ∀ j < 3, Full (seed4 m a j)

instance (m : Mem) (a : Addr) : Decidable (Full3 m a) := by unfold Full3; infer_instance

/-- What the proof needs of the primitives: that they are correct and constant time, and when the
samplers succeed. -/
structure PrepOk (P : Prims) : Prop extends PrimsOk P stk where
  neon : CalleeOk stk Impl.MlDsa.AArch64.Arith.Neon.ntt (nttContract AArch64.abi stk)
  rejVal : ∀ s t s', (rejNTTContract AArch64.abi stk).pre s → Exec isa P.rejNtt s t s' →
    (s'.gpr .x0).setWidth 32 = if Full (bytesAt s.mem (s.gpr .x0) 34) then 1 else 0
  rej3Val : ∀ s t s', (rejNTT3Contract AArch64.abi stk).pre s → Exec isa P.rej3 s t s' →
    (s'.gpr .x0).setWidth 32 = if Full3 s.mem (s.gpr .x0) then 1 else 0

theorem prepOk (keccak : VG.Proof.Sha3.AArch64.Permutation) : PrepOk (primsWith keccak.callee) where
  toPrimsOk := prims_okWith
  neon := (prims_okWith (keccak := keccak)).ntt
  rejVal _ _ _ h e := Sign.rn_ret h e
  rej3Val s t s' h e := by
    obtain ⟨u, r, hx⟩ := Optimized.ResidentRej.three_run h e
    have hs : ∀ j < 3, (Optimized.ResidentRej.prefixRow (VG.AArch64.inner s) j 1008).length = 256 ↔
        Full (seed4 s.mem (s.gpr .x0) j) := fun j hj => by
      rw [Optimized.ResidentRej.prefixRow_spec, VG.AArch64.inner_mem,
        show Optimized.ResidentRej.seedP (VG.AArch64.inner s) = s.gpr .x0 from
          VG.AArch64.inner_gpr (by decide)]
      exact Iff.rfl
    rw [hx, r.status]
    by_cases hall : Full3 s.mem (s.gpr .x0)
    · rw [ite_eq_left hall, ite_eq_left fun j hj => (hs j hj).mpr (hall j hj)]; rfl
    · rw [ite_eq_right hall, ite_eq_right fun h => hall fun j hj => (hs j hj).mp (h j hj)]; rfl

/-! ## The precondition -/

/-- The size of `scratch`, in bytes. -/
abbrev scrLen (_ : Params) : Nat := prepareScratchWords * 8

/-- The parameter sets. -/
def params : List Params := [mlDsa44, mlDsa65, mlDsa87]

/-- The encoded key. -/
abbrev key (p : Params) (k : KeyKind) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .x0) (k.len p)

/-- The precondition. -/
structure PPre (p : Params) (k : KeyKind) (σ : State) : Prop where
  sp : stk ≤ σ.sp.toNat
  rd : σ.rd = [⟨σ.gpr .x0, k.len p⟩]
  wr : σ.wr = [⟨σ.gpr .x1, keyB p k⟩, ⟨σ.gpr .x2, scrLen p⟩]
  d1 : Region.Disjoint ⟨σ.gpr .x0, k.len p⟩ ⟨σ.gpr .x1, keyB p k⟩
  d2 : Region.Disjoint ⟨σ.gpr .x0, k.len p⟩ ⟨σ.gpr .x2, scrLen p⟩
  d3 : Region.Disjoint ⟨σ.gpr .x1, keyB p k⟩ ⟨σ.gpr .x2, scrLen p⟩
  k1 : (below σ.sp stk).Disjoint ⟨σ.gpr .x0, k.len p⟩
  k2 : (below σ.sp stk).Disjoint ⟨σ.gpr .x1, keyB p k⟩
  k3 : (below σ.sp stk).Disjoint ⟨σ.gpr .x2, scrLen p⟩
  n1 : (σ.gpr .x0).toNat + k.len p ≤ 2 ^ 64
  n2 : (σ.gpr .x1).toNat + keyB p k ≤ 2 ^ 64
  n3 : (σ.gpr .x2).toNat + scrLen p ≤ 2 ^ 64

/-- What two runs agree on: the pointers, and `ρ`. -/
def PPub (p : Params) (k : KeyKind) (σ₁ σ₂ : State) : Prop :=
  σ₁.gpr .x0 = σ₂.gpr .x0 ∧ σ₁.gpr .x1 = σ₂.gpr .x1 ∧ σ₁.gpr .x2 = σ₂.gpr .x2 ∧
    σ₁.sp = σ₂.sp ∧ vRho (key p k σ₁) = vRho (key p k σ₂)

/-! ## The layout -/

abbrev pR (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.x25, k.len p)]
abbrev pW (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.x27, keyB p k), (.x26, scrLen p)]

/-- `σ` with the pointers where the prologue takes them. -/
def moved (σ : State) : State :=
  { σ with gpr := fun r => if r = .x3 then σ.gpr .x2 else if r = .x2 then σ.gpr .x1 else σ.gpr r }

/-- What holds throughout a run from `σ`. -/
structure TP (p : Params) (k : KeyKind) (σ s : State) : Prop where
  top : TopA (σ.gpr .x0) (moved σ) s
  key : bytesAt s.mem (pa s (.x25, 0)) (k.len p) = PreparedKey.key p k σ

theorem TP.x26 {p : Params} {k : KeyKind} {σ s : State} (h : TP p k σ s) : s.gpr .x26 = σ.gpr .x2 := h.top.x26
theorem TP.x27 {p : Params} {k : KeyKind} {σ s : State} (h : TP p k σ s) : s.gpr .x27 = σ.gpr .x1 := h.top.x27
theorem TP.x25 {p : Params} {k : KeyKind} {σ s : State} (h : TP p k σ s) : s.gpr .x25 = σ.gpr .x0 := h.top.x25

theorem small_all : ∀ p ∈ params, ∀ k ∈ kinds, ∀ b ∈ pR p k ++ pW p k, b.2 < 2 ^ 32 := by decide

theorem layOkP (p : Params) (k : KeyKind) : LayOk (pR p k ++ pW p k) := by
  intro b hb
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem TP.lay {σ s : State} (hv : PPre p k σ) (h : TP p k σ s) : Lay stk (pR p k) (pW p k) s := by
  have e25 := h.x25; have e26 := h.x26; have e27 := h.x27
  have hsp : s.sp = σ.sp := h.top.sp
  have hrd : s.rd = σ.rd := h.top.rd
  have hwr : s.wr = σ.wr := h.top.wr
  have mrd : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr => by
    rw [hrd, hwr]; exact inR_self hr
  refine ⟨⟨small_all p hp k (mem_kinds k), ?_, ?_, ?_, ?_, ?_⟩, fun b hb => (layOkP p k b hb).2, by rw [hsp]; exact hv.sp⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    have w25 : isW (pW p k) .x25 = false := rfl
    rintro b (rfl | rfl | rfl) b' (rfl | rfl | rfl) hne hw <;> simp only [e25, e26, e27]
    · exact absurd rfl hne
    · exact hv.d1
    · exact hv.d2
    · exact hv.d1.symm
    · exact absurd rfl hne
    · exact hv.d3
    · exact hv.d2.symm
    · exact hv.d3.symm
    · exact absurd rfl hne
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only [e25, e26, e27, hsp]
    exacts [hv.k1, hv.k2, hv.k3]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only [e25, e26, e27]
    exacts [hv.n1, hv.n2, hv.n3]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only [e25, e26, e27]
    · exact mrd ⟨σ.gpr .x0, k.len p⟩ (by rw [hv.rd]; simp)
    · exact mrd ⟨σ.gpr .x1, keyB p k⟩ (by rw [hv.wr]; simp)
    · exact mrd ⟨σ.gpr .x2, scrLen p⟩ (by rw [hv.wr]; simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl) <;> simp only [e26, e27, hwr]
    · exact inR_self (r := ⟨σ.gpr .x1, keyB p k⟩) (by rw [hv.wr]; simp)
    · exact inR_self (r := ⟨σ.gpr .x2, scrLen p⟩) (by rw [hv.wr]; simp)

omit hp in
/-- A piece that writes `ws` keeps `TP`. -/
def tpChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  keepB (pR p k) (pW p k) ws svP 48 && keepB (pR p k) (pW p k) ws (.x25, 0) (k.len p)

theorem TP.step {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s) {ws : List (Ptr × Nat)} (hP : PPostB stk s s' ws)
    (hc : tpChk p k ws = true) : TP p k σ s' := by
  simp only [tpChk, Bool.and_eq_true] at hc
  have L := h.lay hp hv
  exact ⟨h.top.step L hP hc.1, (L.keepBytes hP hc.2).trans h.key⟩

omit hp in
theorem TP.keySlice {σ s : State} (h : TP p k σ s) {off len : Nat} (hl : off + len ≤ k.len p) :
    bytesAt s.mem (pa s (.x25, off)) len = ((PreparedKey.key p k σ).drop off).take len := by
  rw [← h.key, pa, pa, BitVec.add_zero, Proof.MlKem.bytesAt_slice _ _ hl]

/-- Two runs, in the layout, with the same pointers. -/
theorem TP.two {σ₁ σ₂ x y : State} (v₁ : PPre p k σ₁) (v₂ : PPre p k σ₂) (pub : PPub p k σ₁ σ₂) (h₁ : TP p k σ₁ x)
    (h₂ : TP p k σ₂ y) : Lay stk (pR p k) (pW p k) x ∧ Lay stk (pR p k) (pW p k) y ∧ SameB x y := by
  refine ⟨h₁.lay hp v₁, h₂.lay hp v₂, fun r hr => ?_, h₁.top.sp.trans (pub.2.2.2.1.trans h₂.top.sp.symm)⟩
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.x25, h₂.x25, pub.1]
  · rw [h₁.x26, h₂.x26, pub.2.2.1]
  · rw [h₁.x27, h₂.x27, pub.2.1]

end

/-! ## Pieces -/

/-- Two runs with the same pointers and `ρ`, each satisfying `I` from its own initial state. -/
abbrev RVP (p : Params) (k : KeyKind) (I : State → State → Prop) : State → State → Prop := Rel2 (PPre p k) (PPub p k) I

/-- `c` takes each run from `I` to `J`, and leaks the same in two runs related by `I`. -/
structure Pc (p : Params) (k : KeyKind) (I J : State → State → Prop) (c : Prog isa) : Prop where
  ok : ∀ σ s, PPre p k σ → I σ s → WP isa c s (J σ)
  tr : RelCT isa (RVP p k I) c fun _ _ => True

section
variable {p : Params} {k : KeyKind} {I J K : State → State → Prop}

theorem Pc.seq {c₁ c₂ : Prog isa} (h₁ : Pc p k I J c₁) (h₂ : Pc p k J K c₂) : Pc p k I K (.seq c₁ c₂) :=
  ⟨fun σ s hp hs => WP.seq (WP.mono (h₁.ok σ s hp hs) fun s' h => h₂.ok σ s' hp h),
    RelCT.seq (relInv h₁.ok h₁.tr) h₂.tr⟩

theorem Pc.mono {c : Prog isa} {I' J' : State → State → Prop} (h : Pc p k I J c) (hI : ∀ σ s, I' σ s → I σ s)
    (hJ : ∀ σ s, J σ s → J' σ s) : Pc p k I' J' c :=
  ⟨fun σ s hp hs => WP.mono (h.ok σ s hp (hI σ s hs)) fun s' h => hJ σ s' h,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, hI _ _ i₁, hI _ _ i₂⟩)
      fun _ _ h => h⟩

theorem Pc.seqR {f : Nat → Prog isa} {I : Nat → State → State → Prop} (n a : Nat)
    (h : ∀ j, a ≤ j → j < a + n → Pc p k (I j) (I (j + 1)) (f j)) : Pc p k (I a) (I (a + n)) (seqR f a n) :=
  ⟨fun σ s hp hs => seqR_ok (I := fun j => I j σ) n a (fun j h₁ h₂ s hs => (h j h₁ h₂).ok σ s hp hs) s hs,
    RelCT.mono (seqR_tr (Q := fun j => RVP p k (I j)) n a fun j h₁ h₂ => relInv (h j h₁ h₂).ok (h j h₁ h₂).tr)
      (fun _ _ h => h) fun _ _ _ => trivial⟩

/-- A piece's constant time, from a relation implied by the invariants of two runs. -/
theorem prel {c : Prog isa} {Q : State → State → Prop} (hp : p ∈ params) (hI : ∀ σ s, I σ s → TP p k σ s)
    (htr : RelCT isa Q c fun _ _ => True)
    (h : ∀ σ₁ σ₂ x y, I σ₁ x → I σ₂ y → vRho (key p k σ₁) = vRho (key p k σ₂) →
      Lay stk (pR p k) (pW p k) x ∧ Lay stk (pR p k) (pW p k) y ∧ SameB x y → Q x y) :
    RelCT isa (RVP p k I) c fun _ _ => True :=
  RelCT.mono htr (fun _ _ ⟨_, _, v₁, v₂, pub, i₁, i₂⟩ =>
    h _ _ _ _ i₁ i₂ pub.2.2.2.2 (TP.two hp v₁ v₂ pub (hI _ _ i₁) (hI _ _ i₂))) fun _ _ h => h

/-- A piece the taint analysis proves constant time from the layout's registers. -/
theorem ptaint {c : Prog isa} (hp : p ∈ params) (hI : ∀ σ s, I σ s → TP p k σ s) (rs : List Reg)
    (hrs : ∀ r ∈ rs, r ∈ bases) {hc : VG.Taint.Hint AArch64.Taint.T}
    (h : (taint.check (AArch64.Taint.ofRegs rs) c hc).isSome = true) : RelCT isa (RVP p k I) c fun _ _ => True :=
  prel (Q := SameB) hp hI (taintRel rs (fun _ _ h => ⟨h.2, fun r hr => h.1 r (hrs r hr)⟩) h) fun _ _ _ _ _ _ _ h => h.2.2

end

/-! ## The prologue and the epilogue -/

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

omit hp in
theorem sv_all : ∀ p ∈ params, SV + 48 ≤ scrLen p := by decide

theorem enter_pc : Pc p k (fun σ s => s = σ) (fun σ s => TP p k σ s ∧ s.gpr .x24 = 1) (.block enter) := by
  refine ⟨fun σ s hv hs => ?_, taintRel [.x0, .x1, .x2] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => ?_) (by taint_decide)⟩
  · subst hs
    have hsv := sv_all p hp
    have hsm := small_all p hp k (mem_kinds k) (.x26, scrLen p) (by simp)
    simp only at hsm
    unfold enter
    refine wp_addImm (by decide) fun s₁ h₁ e₁ => wp_addImm (by decide) fun s₂ h₂ e₂ => ?_
    have o : Only [.x3, .x2] s s₂ := (h₁.trans h₂).mono
    have x3 : s₂.gpr .x3 = s.gpr .x2 := by rw [h₂.get .x3, e₁, BitVec.add_zero]
    have x2 : s₂.gpr .x2 = s.gpr .x1 := by rw [e₂, h₁.get .x1, BitVec.add_zero]
    have hin : ∀ j < 5, InRegions s₂.wr (s₂.gpr .x3 + BitVec.ofNat 64 (SV + 8 * j)) 8 := fun j hj =>
      ⟨⟨s.gpr .x2, scrLen p⟩, by rw [o.wr, hv.wr]; simp,
        by rw [x3]; exact Offset.contains_base _ (by simp only [SV] at hsv ⊢; omega_using [hsv, hj]) (by simp only [SV]; omega_using [hj])⟩
    refine WP.mono (pro_ok hin) fun s' ⟨ht₂, h24, hf⟩ => ?_
    have m : ∀ r, r ≠ .x3 → r ≠ .x2 → (moved s).gpr r = s.gpr r := fun r h3 h2 => by simp only [moved, h3, h2, ↓reduceIte]
    have ht : TopA (s₂.gpr .x0) (moved s) s' := ht₂.of_entry o.rd o.wr o.sp x2 x3
      (fun r hr => by
        have hr' : r ≠ .x3 ∧ r ≠ .x2 := by revert r; decide
        rw [m r hr'.1 hr'.2, o.get r (by simpa using hr')])
      (fun r hr => o.vcs r hr)
    rw [o.get .x0] at ht
    refine ⟨⟨ht, ?_⟩, h24⟩
    rw [Verify.vpa0, ht.x25]
    rw [x3, o.mem] at hf
    exact Proof.MlKem.bytesAt_frame hf (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hv.d2.sub_right (Offset.sub_base _ hsv)) (by have := hv.n1; omega_using [this])
  · subst h₁ h₂
    refine ⟨pub.2.2.2.1, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [pub.1, pub.2.1, pub.2.2.1]

/-- At the end: the memory is that of a state that satisfies `I`, and the registers are the caller's. -/
def Ret (I : State → State → Prop) (σ s : State) : Prop := ∃ s₀, I σ s₀ ∧ s.mem = s₀.mem ∧ abiPreserved σ s

theorem epi_pc {I : State → State → Prop} (hI : ∀ σ s, I σ s → TP p k σ s) : Pc p k I (Ret I) (.block epi) := by
  refine ⟨fun σ s hv h => ?_, ptaint hp hI [.x26] (by decide) (by taint_decide)⟩
  have t := hI σ s h
  have hin : InRegions (s.rd ++ s.wr) ((moved σ).gpr .x3 + BitVec.ofNat 64 SV) 48 := by
    have := (t.lay hp hv).inR (p := svP) (l := 48) (by
      show decide (SV + 48 ≤ scrLen p) = true
      exact decide_eq_true (sv_all p hp))
    rwa [pa, t.top.x26] at this
  refine WP.mono (epi_ok t.top hin) fun s' ⟨ha, _, hm⟩ => ⟨s, h, hm, fun r hr => ?_, ha.2.1, ha.2.2⟩
  rw [ha.1 r hr]
  have hr' : r ≠ .x3 ∧ r ≠ .x2 := by revert r; decide
  simp only [moved, hr'.1, hr'.2, ↓reduceIte]

end

/-! ## The samplers -/

/-- A result that is 1 or 0 as `Q` holds, ANDed into a flag. -/
theorem flag_and {A Q B : Prop} [Decidable A] [Decidable Q] [Decidable B] {r x : BitVec 64}
    (hx : x = ((flag A).setWidth 32 &&& r.setWidth 32).setWidth 64) (hr : r.setWidth 32 = if Q then 1 else 0)
    (h : (A ∧ Q) ↔ B) : x = flag B := by
  rw [hx, and_flag _ hr]; exact flag_congr h

theorem res01 {Q : Prop} [Decidable Q] {r : BitVec 32} (h : r = if Q then 1 else 0) : r = 0 ∨ r = 1 := by
  rw [h]; split
  · exact .inr rfl
  · exact .inl rfl

section
variable {P : Prims} (hP : PrepOk P)
include hP

/-- `rejNttAt`: whether the seed is `Full`, and then its polynomial. -/
theorem rejVal_ok {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay stk rbs wbs s) {seed a ss : Ptr}
    (hc : rejNttChk rbs wbs seed a ss = true) :
    WP isa (rejNttAt P ss seed a) s fun s' => PPostB stk s s' [(a, 1024), (ss, 2048)] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      (s'.gpr .x0).setWidth 32 = (if Full (bytesAt s.mem (pa s seed) 34) then 1 else 0) ∧
      (Full (bytesAt s.mem (pa s seed) 34) → PolyIs s'.mem (pa s a) (ent (bytesAt s.mem (pa s seed) 34))) := by
  have hc' := hc
  simp only [rejNttChk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, _, _, c4, c5, c6, _, _⟩ := hc'
  refine WP.mono (callAt_ok (by decide) (hP.rejNtt.withPost hP.rejVal) (rejNtt_args L.ok c4 c5 c6)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => rejNtt_pre L hc h1) (rejNtt_cov L hc).1 (rejNtt_cov L hc).2)
    fun s' ⟨hP', s1, h1, hq, hx⟩ => ?_
  sig_post [rejNTTContract, rejNTTSig, AArch64.abi, VG.AArch64.argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.mem h1] at hq
  have hx' : (s'.gpr .x0).setWidth 32 = if Full (bytesAt s.mem (pa s seed) 34) then 1 else 0 := by
    have e0 : (s1.callEntry.withRegions [⟨pa s seed, 34⟩] [⟨pa s a, 1024⟩, ⟨pa s ss, 2048⟩]).gpr .x0 = pa s seed := Args.r0 h1
    have em : (s1.callEntry.withRegions [⟨pa s seed, 34⟩] [⟨pa s a, 1024⟩, ⟨pa s ss, 2048⟩]).mem = s.mem := h1.1.2
    rw [e0, em] at hx
    exact hx
  refine ⟨hP'.b, hP'.cs .x24 (by decide) (by decide), hx', fun hf => ?_⟩
  rw [ite_eq_left hf] at hx'
  obtain ⟨hred, hout⟩ := hq
  rcases hout with ⟨_, b, hb⟩ | ⟨h0, _⟩
  · exact ⟨hred hx', hf.eq hb⟩
  · exact absurd (hx'.symm.trans h0) (by decide)

/-- `rej3At`: whether the three seeds are `Full`, and then their polynomials. -/
theorem rej3Val_ok {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay stk rbs wbs s) {seed a ss : Ptr}
    (hc : rej3Chk rbs wbs seed a ss = true) :
    WP isa (rej3At P ss seed a) s fun s' => PPostB stk s s' [(a, 3072), (ss, 8192)] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      (s'.gpr .x0).setWidth 32 = (if Full3 s.mem (pa s seed) then 1 else 0) ∧
      (Full3 s.mem (pa s seed) → ∀ j < 3, PolyIs s'.mem (poly4 (pa s a) j) (ent (seed4 s.mem (pa s seed) j))) := by
  have hc' := hc
  simp only [rej3Chk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, _, _, c4, c5, c6, _, _⟩ := hc'
  refine WP.mono (callAt_ok (by decide) (hP.rej3.withPost hP.rej3Val) (rej3_args L.ok c4 c5 c6)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => rej3_pre L hc h1) (rej3_cov L hc).1 (rej3_cov L hc).2)
    fun s' ⟨hP', s1, h1, hq, hx⟩ => ?_
  sig_post [rejNTT3Contract, rejNTT3Sig, AArch64.abi, VG.AArch64.argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.mem h1] at hq
  have hx' : (s'.gpr .x0).setWidth 32 = if Full3 s.mem (pa s seed) then 1 else 0 := by
    have e0 : (s1.callEntry.withRegions [⟨pa s seed, 102⟩] [⟨pa s a, 3072⟩, ⟨pa s ss, 8192⟩]).gpr .x0 = pa s seed := Args.r0 h1
    have em : (s1.callEntry.withRegions [⟨pa s seed, 102⟩] [⟨pa s a, 3072⟩, ⟨pa s ss, 8192⟩]).mem = s.mem := h1.1.2
    rw [e0, em] at hx
    exact hx
  refine ⟨hP'.b, hP'.cs .x24 (by decide) (by decide), hx', fun hf j hj => ?_⟩
  rw [ite_eq_left hf] at hx'
  obtain ⟨hred, hout⟩ := hq
  rcases hout with ⟨_, hb⟩ | ⟨h0, _⟩
  · obtain ⟨b, hb⟩ := hb j hj
    exact ⟨hred hx' j hj, (hf j hj).eq hb⟩
  · exact absurd (hx'.symm.trans h0) (by decide)

end

/-- A polynomial kept by a mask whose result is 1. -/
theorem polyIs_mask {m m' : Mem} {a : Addr} {f : Poly} (h : ∀ i < 256, coeffAt m' a i = coeffAt m a i)
    (hf : PolyIs m a f) : PolyIs m' a f := by
  have := Proof.MlDsa.KeyGen.masked_one (m := m) (m' := m') (q := a) (r := 1) rfl fun i hi => by rw [ite_eq_left rfl]; exact h i hi
  exact ⟨this.2 hf.1, this.1.trans hf.2⟩

/-- `n` polynomials at `a`, that a piece keeps as bytes. -/
theorem polys_keep {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay stk rbs wbs s) {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) {r : Reg} {o N : Nat} (hc : keepB rbs wbs ws (r, o) N = true) {j : Nat}
    (hj : j + 1024 ≤ N) {f : Poly} (hf : PolyIs s.mem (pa s (r, o + j)) f) : PolyIs s'.mem (pa s' (r, o + j)) f := by
  have e : ∀ t : State, pa t (r, o + j) = pa t (r, o) + BitVec.ofNat 64 j := fun t => by
    simp only [pa]; rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at hf ⊢
  exact polyIs_copy (L.keepBytes hP hc) hj hf

/-- `n` polynomials at `(r, o)`, one after the other. -/
theorem poly4_pa (s : State) (r : Reg) (o j : Nat) : poly4 (pa s (r, o)) j = pa s (r, o + 1024 * j) := by
  simp only [poly4, pa]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `copy` between the layout's buffers is constant time. -/
theorem copyT {r₁ r₂ : Reg} (h₁ : r₁ ∈ bases) (h₂ : r₂ ∈ bases) (o₁ o₂ N : Nat) :
    (taint.check (AArch64.Taint.ofRegs bases) (copy (r₁, o₁) (r₂, o₂) N) (copyHint N)).isSome = true := by
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
  · dsimp only [copy, copyHint, Impl.MlDsa.AArch64.Call.lea, Impl.MlDsa.AArch64.Call.movV]
    (repeat' split) <;> rfl

/-! ## `Â` -/

/-- How many polynomials of the rows of a matrix key are before entry `e` of `Â`. -/
abbrev slot (p : Params) (e : Nat) : Nat := (p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)

theorem slot_eq (p : Params) (e : Nat) : slot p e = e + e / p.ℓ + 1 := by
  have := Nat.div_add_mod e p.ℓ
  rw [slot, Nat.add_mul, Nat.one_mul]
  omega_using [this]

theorem slot_lt (p : Params) {e e' : Nat} (h : e' < e) : slot p e' + 1 ≤ slot p e := by
  have := Nat.div_le_div_right (c := p.ℓ) (Nat.le_of_lt h)
  rw [slot_eq, slot_eq]
  omega_using [this, h]

/-- After the first `e` entries: `ρ` is in the seed, `x24` says whether they are all sampled, and if
they are, they are there. -/
structure SP (p : Params) (k : KeyKind) (e : Nat) (σ s : State) : Prop where
  tp : TP p k σ s
  sa : bytesAt s.mem (pa s (sc oSA)) 32 = vRho (key p k σ)
  x24 : s.gpr .x24 = flag (AllF p (key p k σ) e)
  val : AllF p (key p k σ) e → ∀ e' < e, PolyIs s.mem (pa s (eP p k e')) (ent (eSeed p (key p k σ) e'))

/-- And `ρ` in the first `j` of the three seeds. -/
def SR (p : Params) (k : KeyKind) (j e : Nat) (σ s : State) : Prop :=
  SP p k e σ s ∧ ∀ i < j, bytesAt s.mem (pa s (sc (oSA4 + 34 * i))) 32 = vRho (key p k σ)

/-- A piece that writes `ws` keeps what `SP p k e` says but of `x24`. -/
def spChk (p : Params) (k : KeyKind) (e : Nat) (ws : List (Ptr × Nat)) : Bool :=
  tpChk p k ws && keepB (pR p k) (pW p k) ws (sc oSA) 32 &&
    keepB (pR p k) (pW p k) ws (.x27, matrixKeyRows (k.len p)) (1024 * slot p e)

/-- And the first `j` of the three seeds. -/
def srChk (p : Params) (k : KeyKind) (j : Nat) (ws : List (Ptr × Nat)) : Bool :=
  (List.range j).all fun i => keepB (pR p k) (pW p k) ws (sc (oSA4 + 34 * i)) 32

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

/-- What `SP` says but of `x24`, after a piece. -/
theorem sp_keep {e : Nat} {σ s s' : State} (hv : PPre p k σ) (tp : TP p k σ s)
    (sa : bytesAt s.mem (pa s (sc oSA)) 32 = vRho (key p k σ))
    (val : AllF p (key p k σ) e → ∀ e' < e, PolyIs s.mem (pa s (eP p k e')) (ent (eSeed p (key p k σ) e')))
    {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) (hc : spChk p k e ws = true) :
    TP p k σ s' ∧ bytesAt s'.mem (pa s' (sc oSA)) 32 = vRho (key p k σ) ∧
      (AllF p (key p k σ) e → ∀ e' < e, PolyIs s'.mem (pa s' (eP p k e')) (ent (eSeed p (key p k σ) e'))) := by
  simp only [spChk, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have L := tp.lay hp hv
  refine ⟨tp.step hp hv hP c1, (L.keepBytes hP c2).trans sa, fun ha e' he' => ?_⟩
  have := slot_lt p he'
  exact polys_keep L hP c3 (j := 1024 * slot p e') (by omega_using [this]) (val ha e' he')

theorem SP.keepV {e : Nat} {σ s s' : State} (hv : PPre p k σ) (h : SP p k e σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) (hc : spChk p k e ws = true) :
    TP p k σ s' ∧ bytesAt s'.mem (pa s' (sc oSA)) 32 = vRho (key p k σ) ∧
      (AllF p (key p k σ) e → ∀ e' < e, PolyIs s'.mem (pa s' (eP p k e')) (ent (eSeed p (key p k σ) e'))) :=
  sp_keep hp hv h.tp h.sa h.val hP hc

theorem SP.keep {e : Nat} {σ s s' : State} (hv : PPre p k σ) (h : SP p k e σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) (hc : spChk p k e ws = true) (h24 : s'.gpr .x24 = s.gpr .x24) : SP p k e σ s' :=
  have r := h.keepV hp hv hP hc
  ⟨r.1, r.2.1, h24.trans h.x24, r.2.2⟩

theorem sr_keep {j : Nat} {σ s s' : State} (hv : PPre p k σ) (h : TP p k σ s)
    (hr : ∀ i < j, bytesAt s.mem (pa s (sc (oSA4 + 34 * i))) 32 = vRho (key p k σ)) {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) (hc : srChk p k j ws = true) :
    ∀ i < j, bytesAt s'.mem (pa s' (sc (oSA4 + 34 * i))) 32 = vRho (key p k σ) := fun i hi =>
  ((h.lay hp hv).keepBytes hP (List.all_eq_true.mp hc i (List.mem_range.mpr hi))).trans (hr i hi)

omit hp in
theorem rho_chk : ∀ p ∈ params, ∀ k ∈ kinds,
    (copyPChk (pR p k) (pW p k) (sc oSA) (.x25, 0) && tpChk p k [(sc oSA, 32)] && decide (32 ≤ k.len p)) = true := by
  decide +kernel

theorem rho_pc : Pc p k (fun σ s => TP p k σ s ∧ s.gpr .x24 = 1) (SP p k 0) (.block (copy32 .x25 0 .x26 oSA)) := by
  have hc := rho_chk p hp k (mem_kinds k)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  refine ⟨fun σ s hv ⟨h, h24⟩ => ?_, ptaint hp (fun _ _ h => h.1) [.x25, .x26] (by decide) (by taint_decide)⟩
  have L := h.lay hp hv
  refine WP.mono (copyP_ok L c1) fun s' ⟨hP, hk, hb⟩ => ⟨h.step hp hv hP c2, ?_, ?_, fun _ e' he' => absurd he' (Nat.not_lt_zero _)⟩
  · rw [sc_pa hP, hb, h.keySlice (by omega_using [c3]), List.drop_zero]; rfl
  · rw [hk.get .x24, h24]; exact (ite_eq_left (allF_zero p (key p k σ))).symm

omit hp in
theorem seeds_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ j < 3,
    (inB (pR p k ++ pW p k) (sc oSA) 32 && inB (pW p k) (sc (oSA4 + 34 * j)) 32 &&
      sepB (pR p k) (pW p k) (sc oSA) 32 (sc (oSA4 + 34 * j)) 32 && spChk p k 0 [(sc (oSA4 + 34 * j), 32)] &&
      srChk p k j [(sc (oSA4 + 34 * j), 32)]) = true := by
  decide +kernel

theorem seeds_pc : Pc p k (SP p k 0) (SR p k 3 0) (.block ((List.range 3).flatMap copySeed)) := by
  refine ⟨fun σ s hv h => WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => SR p k j 0 σ t)
      (fun j t hj ht => ?_) 3 (Nat.le_refl _) s ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun _ h => h,
    ptaint hp (fun _ _ h => h.tp) [.x26] (by decide) (hc := .block []) (by with_unfolding_all rfl)⟩
  have hc := seeds_chk p hp k (mem_kinds k) j hj
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have L := ht.1.tp.lay hp hv
  refine WP.mono (copySeed_generic L c1 c2 c3) fun t' ⟨hP, hk, hb⟩ =>
    ⟨ht.1.keep hp hv hP c4 (hk.get .x24), fun i hi => ?_⟩
  rcases (by omega_using [hi] : i < j ∨ i = j) with hi | rfl
  · exact sr_keep hp hv ht.1.tp ht.2 hP c5 i hi
  · rw [sc_pa hP, hb, ht.1.sa]

/-! ### Three entries -/

/-- The seeds of the entries `e`, `e + 1` and `e + 2`. -/
def S3 (p : Params) (k : KeyKind) (e : Nat) (σ s : State) : Prop :=
  SR p k 3 e σ s ∧ ∀ j < 3, seed4 s.mem (pa s (sc oSA4)) j = eSeed p (key p k σ) (e + j)

omit hp in
theorem slots_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56, e < p.k * p.ℓ →
    (idxChk (pR p k) (pW p k) && spChk p k e idxWs && srChk p k 3 idxWs) = true := by
  decide +kernel

omit hp in
theorem kl_all : ∀ p ∈ params, p.ℓ ∈ [4, 5, 7] ∧ p.k * p.ℓ ≤ 56 ∧ p.k ≤ 8 := by decide

omit hp in
theorem aSeed_bytes (key : List Byte) (r c : Nat) :
    aSeed key r c = vRho key ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r] := by
  rw [aSeed, Verify.integerToBytes_one, Verify.integerToBytes_one, List.append_assoc]; rfl

theorem slots_pc {e : Nat} (he : e < p.k * p.ℓ) : Pc p k (SR p k 3 e) (S3 p k e) (setIdx3 p.ℓ e) := by
  have hkl := kl_all p hp
  have he' : e < 56 := by omega_using [he, hkl]
  have hc := slots_chk p hp k (mem_kinds k) e he' he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  refine ⟨fun σ s hv h => ?_, ptaint hp (fun _ _ h => h.1.tp) [.x26] (by decide) (slots_taint p.ℓ e)⟩
  have L := h.1.tp.lay hp hv
  refine WP.mono (setIdx3_ok L c1 p.ℓ e) fun t ⟨hP, hk, hb⟩ => ?_
  have hr : SR p k 3 e σ t := ⟨h.1.keep hp hv hP c2 (hk.get .x24), sr_keep hp hv h.1.tp h.2 hP c3⟩
  refine ⟨hr, fun j hj => ?_⟩
  have b := hb j hj
  rw [idxBytes_ok p.ℓ hkl.1 e he' j hj, ← sc_pa hP] at b
  unfold seed4
  rw [show pa t (sc oSA4) + BitVec.ofNat 64 (34 * j) = pa t (sc (oSA4 + 34 * j)) from sc_add _ _ _,
    bytes34, hr.2 j hj, sc_add, eSeed, aSeed_bytes]
  exact congrArg (_ ++ ·) b

omit hp in
theorem S3.bytes {e : Nat} {σ s : State} (h : S3 p k e σ s) : bytesAt s.mem (pa s (sc oSA4)) 102 =
    eSeed p (key p k σ) (e + 0) ++ eSeed p (key p k σ) (e + 1) ++ eSeed p (key p k σ) (e + 2) := by
  have b0 := h.2 0 (by decide)
  have b1 := h.2 1 (by decide)
  have b2 := h.2 2 (by decide)
  unfold seed4 at b0 b1 b2
  rw [show 34 * 0 = 0 from rfl, BitVec.add_zero] at b0
  rw [bytes102, b0, ← b1, ← b2]

/-- After the sampler of the entries `e`, `e + 1` and `e + 2`, of which those from `e + m` on are in
their places. -/
structure SM (p : Params) (k : KeyKind) (e m : Nat) (σ s : State) : Prop where
  tp : TP p k σ s
  sa : bytesAt s.mem (pa s (sc oSA)) 32 = vRho (key p k σ)
  sr : ∀ i < 3, bytesAt s.mem (pa s (sc (oSA4 + 34 * i))) 32 = vRho (key p k σ)
  x24 : s.gpr .x24 = flag (AllF p (key p k σ) (e + 3))
  val : AllF p (key p k σ) e → ∀ e' < e, PolyIs s.mem (pa s (eP p k e')) (ent (eSeed p (key p k σ) e'))
  new : AllF p (key p k σ) (e + 3) → ∀ j < 3,
    PolyIs s.mem (pa s (if m ≤ j then eP p k (e + j) else nP p k e j)) (ent (eSeed p (key p k σ) (e + j)))

/-- What the three-way sampler writes. -/
abbrev w3 (p : Params) (k : KeyKind) (e : Nat) : List (Ptr × Nat) :=
  [(eP p k e, 3072), (sc oRV, 8192)] ++ ([] ++ [(eP p k e, 3072)])

omit hp in
theorem call3_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ g < 19, 3 * g + 3 ≤ p.k * p.ℓ →
    (rej3Chk (pR p k) (pW p k) (sc oSA4) (eP p k (3 * g)) (sc oRV) && spChk p k (3 * g) (w3 p k (3 * g)) &&
      srChk p k 3 (w3 p k (3 * g)) && inB (pW p k) (eP p k (3 * g)) 3072 &&
      inB (pR p k ++ pW p k) (eP p k (3 * g)) 3072) = true := by
  decide +kernel

omit hp in
theorem mask3_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ g < 19,
    (taint.check (AArch64.Taint.ofRegs [.x27])
      (Impl.MlDsa.AArch64.Optimized.MatrixMask.code (eP p k (3 * g)) 768)
      (VG.Taint.hintOf taint (AArch64.Taint.ofRegs [.x27])
        (Impl.MlDsa.AArch64.Optimized.MatrixMask.code (.x27, 0) 768))).isSome = true := by
  decide +kernel

omit hp in
theorem eSeed_congr {key key' : List Byte} (h : vRho key = vRho key') (e : Nat) : eSeed p key e = eSeed p key' e := by
  rw [eSeed, eSeed, aSeed, aSeed, h]

theorem call3_pc {P : Prims} (hP : PrepOk P) {g : Nat} (hg : 3 * g + 3 ≤ p.k * p.ℓ) :
    Pc p k (S3 p k (3 * g)) (SM p k (3 * g) 3)
      (.seq (rej3At P (sc oRV) (sc oSA4) (eP p k (3 * g))) (.seq (.block and24) (mask3 (eP p k (3 * g))))) := by
  have hkl := kl_all p hp
  have hc := call3_chk p hp k (mem_kinds k) g (by omega_using [hg, hkl]) hg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  refine ⟨fun σ s hv h => ?_, prel hp (fun _ _ h => h.1.1.tp) (Q := fun x y => Lay stk (pR p k) (pW p k) x ∧
    Lay stk (pR p k) (pW p k) y ∧ bytesAt x.mem (pa x (sc oSA4)) 102 = bytesAt y.mem (pa y (sc oSA4)) 102 ∧ SameB x y) ?_
    fun σ₁ σ₂ x y h₁ h₂ e ⟨Lx, Ly, sb⟩ => ⟨Lx, Ly, by
      rw [h₁.bytes, h₂.bytes, eSeed_congr e, eSeed_congr e, eSeed_congr e], sb⟩⟩
  · have L := h.1.1.tp.lay hp hv
    refine WP.seq (WP.mono (rej3Val_ok hP L c1) fun s2 ⟨hP2, h24, h0, hval⟩ => ?_)
    have L2 := L.post hP2
    refine WP.seq (WP.mono (and24_ok s2) fun s20 ⟨h20, e24⟩ => ?_)
    have hP20 : PPostB stk s2 s20 [] := postB_of_keep h20.keep (by decide) (by rw [h20.mem]; exact Frame.refl _ _)
    have L20 := L2.post hP20
    refine WP.mono (mask3_ok L20 (a := eP p k (3 * g)) c4 c5 (by rw [h20.get .x0]; exact res01 h0)) fun s3 ⟨hP3, k3, hco⟩ => ?_
    have hP13 : PPostB stk s s3 (w3 p k (3 * g)) := PPostB.app hP2 (PPostB.app hP20 hP3 (by simp)) (by simp)
    rw [h20.get .x0, hP20.pa (show Reg.x27 ∈ keptRegs by decide), hP2.pa (show Reg.x27 ∈ keptRegs by decide), h20.mem] at hco
    have hs : Full3 s.mem (pa s (sc oSA4)) ↔ ∀ j < 3, Full (eSeed p (key p k σ) (3 * g + j)) :=
      forall_congr' fun j => forall_congr' fun hj => by rw [h.2 j hj]
    have r := h.1.1.keepV hp hv hP13 c2
    refine ⟨r.1, r.2.1, sr_keep hp hv h.1.1.tp h.1.2 hP13 c3, ?_, r.2.2, fun ha j hj => ?_⟩
    · rw [k3.get .x24]
      exact flag_and (by rw [e24, h24, h.1.1.x24]) h0 ((and_congr_right fun _ => hs).trans allF_add)
    · rw [ite_eq_right (Nat.not_le_of_lt hj), hP13.pa (show Reg.x27 ∈ keptRegs by decide), ← poly4_pa]
      have hf := hs.mpr (allF_add.mpr ha).2
      have hv3 := hval hf j hj
      rw [h.2 j hj] at hv3
      refine polyIs_mask (fun i hi => ?_) hv3
      rw [coeffAt_poly4, coeffAt_poly4, hco _ (by omega_using [hj, hi]), h0, ite_eq_left hf, ite_eq_left rfl]
  · have ok := fun x (L : Lay stk (pR p k) (pW p k) x) => WP.mono (rej3Val_ok hP L c1)
      fun _ h => (⟨_, h.1⟩ : ∃ W, PostB stk x _ W)
    exact RelCT.seq (postDepQ (F := fun x x' => ∃ W, PostB stk x x' W)
      (rej3At_tr hP.rej3 hP.rej3Ret (layOkP p k) c1 (fun _ _ h => h))
      (fun x y h => ⟨ok x h.1, ok y h.2.1⟩) fun _ _ _ _ h ⟨_, hx⟩ ⟨_, hy⟩ hr =>
        ⟨⟨by rw [hx.sp, hy.sp]; exact h.2.2.2.2, fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          rw [hx.bs .x27 (by decide), hy.bs .x27 (by decide)]; exact h.2.2.2.1 .x27 (by decide)⟩, hr⟩)
      (maskPubAt_tr (r := .x27) (by decide) (mask3_chk p hp k (mem_kinds k) g (by omega_using [hg, hkl])))

/-- What moving entry `e + j` needs of the layout. -/
def moveChk (p : Params) (k : KeyKind) (e j : Nat) : Bool :=
  let ws := [(eP p k (e + j), 1024)]
  copyChk (pR p k) (pW p k) (eP p k (e + j)) (nP p k e j) 1024 && spChk p k e ws && srChk p k 3 ws &&
    (List.range 3).all fun i =>
      i == j || keepB (pR p k) (pW p k) ws (if j + 1 ≤ i then eP p k (e + i) else nP p k e i) 1024

omit hp in
theorem move_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ g < 19, 3 * g + 3 ≤ p.k * p.ℓ → ∀ j < 3,
    (3 * g + j) / p.ℓ ≠ 3 * g / p.ℓ → moveChk p k (3 * g) j = true := by
  decide +kernel

theorem move_pc {g : Nat} (hg : 3 * g + 3 ≤ p.k * p.ℓ) {j : Nat} (hj : j < 3) :
    Pc p k (SM p k (3 * g) (j + 1)) (SM p k (3 * g) j) (move p k (3 * g) j) := by
  have hkl := kl_all p hp
  unfold move
  split
  · next he =>
    refine ⟨fun σ s _ h => WP.block_nil ⟨h.tp, h.sa, h.sr, h.x24, h.val, fun ha i hi => ?_⟩,
      RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial⟩
    have h' := h.new ha i hi
    rcases (by omega_using [] : i = j ∨ (j + 1 ≤ i ↔ j ≤ i)) with rfl | hij
    · rw [ite_eq_right (Nat.not_succ_le_self i)] at h'
      rw [ite_eq_left (Nat.le_refl i)]
      have e : eP p k (3 * g + i) = nP p k (3 * g) i := by
        have h1 := slot_eq p (3 * g + i)
        have h2 := slot_eq p (3 * g)
        rw [he] at h1
        show ((.x27, matrixKeyRows (k.len p) + 1024 * slot p (3 * g + i)) : Ptr) =
          (.x27, matrixKeyRows (k.len p) + 1024 * slot p (3 * g) + 1024 * i)
        rw [show matrixKeyRows (k.len p) + 1024 * slot p (3 * g + i) =
          matrixKeyRows (k.len p) + 1024 * slot p (3 * g) + 1024 * i by omega_using [h1, h2]]
      rw [e]; exact h'
    · simpa only [hij] using h'
  · next he =>
    have hc := move_chk p hp k (mem_kinds k) g (by omega_using [hg, hkl]) hg j hj he
    simp only [moveChk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    refine ⟨fun σ s hv h => ?_, ptaint hp (fun _ _ h => h.tp) bases (fun _ h => h) (copyT (by decide) (by decide) _ _ _)⟩
    have L := h.tp.lay hp hv
    refine WP.mono (copy_ok L c1) fun s' ⟨hP, h24, hb⟩ => ?_
    have r := sp_keep hp hv h.tp h.sa h.val hP c2
    refine ⟨r.1, r.2.1, sr_keep hp hv h.tp h.sr hP c3, h24.trans h.x24, r.2.2, fun ha i hi => ?_⟩
    have h' := h.new ha i hi
    rcases (by omega_using [] : i = j ∨ (i ≠ j ∧ (j + 1 ≤ i ↔ j ≤ i))) with rfl | ⟨hne, hij⟩
    · rw [ite_eq_right (Nat.not_succ_le_self i)] at h'
      rw [ite_eq_left (Nat.le_refl i), hP.pa (show Reg.x27 ∈ keptRegs by decide)]
      have := polyIs_copy hb (o := 0) (by omega_using []) (by rw [BitVec.add_zero]; exact h')
      rwa [BitVec.add_zero] at this
    · have ck := List.all_eq_true.mp c4 i (List.mem_range.mpr hi)
      rw [Bool.or_eq_true, beq_iff_eq] at ck
      have ck := ck.resolve_left hne
      simp only [hij] at ck h'
      generalize (if j ≤ i then eP p k (3 * g + i) else nP p k (3 * g) i) = q at ck h' ⊢
      exact polys_keep L hP (r := q.1) (o := q.2) ck (j := 0) (Nat.le_refl _) h'

omit hp in
theorem SM.done {e : Nat} {σ s : State} (h : SM p k e 1 σ s) : SR p k 3 (e + 3) σ s := by
  refine ⟨⟨h.tp, h.sa, h.x24, fun ha e' he' => ?_⟩, h.sr⟩
  rcases (by omega_using [] : e' < e ∨ e ≤ e') with hlt | hge
  · exact h.val (allF_add.mpr ha).1 e' hlt
  · obtain ⟨j, rfl⟩ : ∃ j, e' = e + j := ⟨e' - e, by omega_using [hge]⟩
    have h' := h.new ha j (by omega_using [he'])
    rcases (by omega_using [] : j = 0 ∨ 1 ≤ j) with rfl | hj
    · exact h'
    · rwa [ite_eq_left hj] at h'

/-! ### One entry -/

/-- The seed of entry `e`. -/
def S1 (p : Params) (k : KeyKind) (e : Nat) (σ s : State) : Prop :=
  SP p k e σ s ∧ bytesAt s.mem (pa s (sc oSA)) 34 = eSeed p (key p k σ) e

abbrev wIJ : List (Ptr × Nat) := [(sc (oSA + 32), 1), (sc (oSA + 32 + 1), 1)]

omit hp in
theorem ij_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56, e < p.k * p.ℓ →
    (inB (pW p k) (sc (oSA + 32)) 1 && inB (pW p k) (sc (oSA + 32 + 1)) 1 && spChk p k e wIJ) = true := by
  decide +kernel

theorem ij_pc {e : Nat} (he : e < p.k * p.ℓ) : Pc p k (SP p k e) (S1 p k e)
    (.block (setB (sc (oSA + 32)) (e % p.ℓ) ++ setB (sc (oSA + 33)) (e / p.ℓ))) := by
  have hkl := kl_all p hp
  have hc := ij_chk p hp k (mem_kinds k) e (by omega_using [he, hkl]) he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hl : 0 < p.ℓ ∧ p.ℓ < 8 := by
    have := hkl.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega_using [this]
  have hq : e / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hr : e % p.ℓ < p.ℓ := Nat.mod_lt _ hl.1
  refine ⟨fun σ s hv h => ?_, ptaint hp (fun _ _ h => h.tp) [.x26] (by decide)
    (setIJ_taint _ (by omega_using [hl, hr]) _ (by omega_using [hkl, hq]))⟩
  have L := h.tp.lay hp hv
  refine WP.mono (Verify.vsetTwo_ok L (o := oSA + 32) (a := e % p.ℓ) (b := e / p.ℓ) (by decide) c1 c2)
    fun s' ⟨hP', k', hb⟩ => ?_
  have h' := h.keep hp hv hP' c3 (k'.get .x24)
  refine ⟨h', ?_⟩
  rw [bytes34, h'.sa, sc_add, sc_pa hP', hb, eSeed, aSeed_bytes]

/-- What the sampler of one entry writes. -/
abbrev w1 (p : Params) (k : KeyKind) (e : Nat) : List (Ptr × Nat) := [(eP p k e, 1024), (sc oSS, 2048)] ++ [(eP p k e, 1024)]

omit hp in
theorem call1_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56, e < p.k * p.ℓ →
    (rejNttChk (pR p k) (pW p k) (sc oSA) (eP p k e) (sc oSS) && spChk p k e (w1 p k e) &&
      inB (pW p k) (eP p k e) 1024 && inB (pR p k ++ pW p k) (eP p k e) 1024) = true := by
  decide +kernel

omit hp in
theorem mask1_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56,
    (taint.check (AArch64.Taint.ofRegs [.x27]) (.seq (.block and24) (mask (eP p k e)))
      (VG.Taint.hintOf taint (AArch64.Taint.ofRegs [.x27]) (.seq (.block and24) (mask (.x27, 0))))).isSome = true := by
  decide +kernel

theorem call1_pc {P : Prims} (hP : PrepOk P) {e : Nat} (he : e < p.k * p.ℓ) :
    Pc p k (S1 p k e) (SP p k (e + 1)) (sampled (rejNttAt P (sc oSS) (sc oSA) (eP p k e)) (eP p k e)) := by
  have hkl := kl_all p hp
  have hc := call1_chk p hp k (mem_kinds k) e (by omega_using [he, hkl]) he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c4⟩, c5⟩ := hc
  unfold sampled
  refine ⟨fun σ s hv h => ?_, prel hp (fun _ _ h => h.1.tp) (Q := fun x y => Lay stk (pR p k) (pW p k) x ∧
    Lay stk (pR p k) (pW p k) y ∧ bytesAt x.mem (pa x (sc oSA)) 34 = bytesAt y.mem (pa y (sc oSA)) 34 ∧ SameB x y) ?_
    fun σ₁ σ₂ x y h₁ h₂ e ⟨Lx, Ly, sb⟩ => ⟨Lx, Ly, by rw [h₁.2, h₂.2, eSeed_congr e], sb⟩⟩
  · have L := h.1.tp.lay hp hv
    refine WP.seq (WP.mono (rejVal_ok hP L c1) fun s2 ⟨hP2, h24, h0, hval⟩ => ?_)
    rw [h.2] at h0 hval
    refine WP.mono (tail_ok (L.post hP2) c4 c5 (res01 h0)) fun s3 ⟨hP3, e24, hco⟩ => ?_
    have hP13 : PPostB stk s s3 (w1 p k e) := PPostB.app hP2 hP3 (by simp)
    rw [hP2.pa (show Reg.x27 ∈ keptRegs by decide)] at hco
    have r := h.1.keepV hp hv hP13 c2
    refine ⟨r.1, r.2.1, flag_and (by rw [e24, h24, h.1.x24]) h0 allF_succ, fun ha e' he' => ?_⟩
    obtain ⟨ha1, ha2⟩ := allF_succ.mpr ha
    rcases (by omega_using [he'] : e' < e ∨ e' = e) with hlt | rfl
    · exact r.2.2 ha1 e' hlt
    · rw [hP13.pa (show Reg.x27 ∈ keptRegs by decide)]
      exact polyIs_mask (fun i hi => by rw [hco i hi, h0, ite_eq_left ha2, ite_eq_left rfl]) (hval ha2)
  · have ok := fun x (L : Lay stk (pR p k) (pW p k) x) => WP.mono (rejVal_ok hP L c1)
      fun _ h => (⟨_, h.1⟩ : ∃ W, PostB stk x _ W)
    refine RelCT.seq (R := fun (x y : State) => x.sp = y.sp ∧ ∀ r ∈ [Reg.x27], x.gpr r = y.gpr r)
      (RelCT.postDep (F := fun x x' => ∃ W, PostB stk x x' W)
      (rejNttCall_tr (name := "vg_mldsa_rej_ntt_poly" ++ P.suffix) hP.rejNtt (layOkP p k) c1 (fun _ _ h => h))
      (fun x y h => ⟨ok x h.1, ok y h.2.1⟩) fun _ _ _ _ h ⟨_, hx⟩ ⟨_, hy⟩ =>
        ⟨by rw [hx.sp, hy.sp]; exact h.2.2.2.2, fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          rw [hx.bs .x27 (by decide), hy.bs .x27 (by decide)]; exact h.2.2.2.1 .x27 (by decide)⟩)
      (taintRel [.x27] (fun _ _ h => h) (mask1_chk p hp k (mem_kinds k) e (by omega_using [he, hkl])))

theorem sample3_pc {P : Prims} (hP : PrepOk P) {g : Nat} (hg : 3 * g + 3 ≤ p.k * p.ℓ) :
    Pc p k (SR p k 3 (3 * g)) (SR p k 3 (3 * g + 3)) (sample3 P p k (3 * g)) :=
  ((slots_pc hp (by omega_using [hg])).seq ((call3_pc hp hP hg).seq
    ((move_pc hp hg (j := 2) (by decide)).seq (move_pc hp hg (j := 1) (by decide))))).mono
      (fun _ _ h => h) fun _ _ h => h.done

/-- `Â`. -/
theorem matrix_pc {P : Prims} (hP : PrepOk P) :
    Pc p k (fun σ s => TP p k σ s ∧ s.gpr .x24 = 1) (SP p k (p.k * p.ℓ)) (matrix P p k) := by
  unfold matrix
  refine (rho_pc hp).seq ((seeds_pc hp).seq ?_)
  have hB : Pc p k (SR p k 3 0) (SR p k 3 (3 * (p.k * p.ℓ / 3)))
      (seqR (fun g => sample3 P p k (3 * g)) 0 (p.k * p.ℓ / 3)) := by
    simpa only [Nat.zero_add, Nat.mul_zero] using
      Pc.seqR (f := fun g => sample3 P p k (3 * g)) (I := fun g => SR p k 3 (3 * g)) (p.k * p.ℓ / 3) 0 fun g _ hg =>
        sample3_pc hp hP (by omega_using [hg])
  refine Pc.mono ((hB.mono (fun _ _ h => h) fun _ _ h => h.1).seq
    (Pc.seqR (I := SP p k) (f := sample1 P p k) (p.k * p.ℓ % 3) (3 * (p.k * p.ℓ / 3)) fun e _ he =>
      (ij_pc hp (by omega_using [he])).seq (call1_pc hp hP (by omega_using [he])))) (fun _ _ h => h) fun _ _ h => ?_
  have he : 3 * (p.k * p.ℓ / 3) + p.k * p.ℓ % 3 = p.k * p.ℓ := by omega_using []
  rwa [he] at h

end

/-! ## The rows -/

/-- With `Â` and the polynomials of the key of the first `r` rows written: `x24` is the flag. -/
structure RP (p : Params) (k : KeyKind) (r : Nat) (σ s : State) : Prop where
  tp : TP p k σ s
  x24 : s.gpr .x24 = keyF p (key p k σ)
  rows : ∀ r' < r, PolyIs s.mem (pa s (outP p k r')) (keyPoly p k (key p k σ) r')
  mat : AllF p (key p k σ) (p.k * p.ℓ) → ∀ r' < p.k, ∀ c < p.ℓ,
    PolyIs s.mem (pa s (.x27, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r' + (c + 1))))
      (ent (aSeed (key p k σ) r' c))

/-- A piece that writes `ws` keeps `RP p k r`: the first `r` rows, and what follows the polynomial of
the key in row `r`. -/
def rpChk (p : Params) (k : KeyKind) (r : Nat) (ws : List (Ptr × Nat)) : Bool :=
  tpChk p k ws && keepB (pR p k) (pW p k) ws (.x27, matrixKeyRows (k.len p)) (1024 * ((p.ℓ + 1) * r)) &&
    (decide (p.k ≤ r) || keepB (pR p k) (pW p k) ws (.x27, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + 1))
      (1024 * ((p.ℓ + 1) * p.k - ((p.ℓ + 1) * r + 1))))

theorem row_le {l r r' c : Nat} (hr : r' < r) (hc : c ≤ l) : (l + 1) * r' + c + 1 ≤ (l + 1) * r := by
  have := Nat.mul_le_mul_left (l + 1) (show r' + 1 ≤ r from hr)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega_using [this, hc]

section
variable {p : Params} {k : KeyKind} (hp : p ∈ params)
include hp

theorem RP.keep {r : Nat} {σ s s' : State} (hv : PPre p k σ) (h : RP p k r σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB stk s s' ws) (hc : rpChk p k r ws = true) (h24 : s'.gpr .x24 = s.gpr .x24) : RP p k r σ s' := by
  simp only [rpChk, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have L := h.tp.lay hp hv
  refine ⟨h.tp.step hp hv hP c1, h24.trans h.x24, fun r' hr' => ?_, fun ha r' hr' c hc => ?_⟩
  · have := row_le hr' (Nat.zero_le p.ℓ)
    exact polys_keep L hP c2 (by omega_using [this]) (h.rows r' hr')
  · rcases Nat.lt_or_ge r' r with hlt | hge
    · have := row_le hlt (show c + 1 ≤ p.ℓ from hc)
      exact polys_keep L hP c2 (by omega_using [this]) (h.mat ha r' hr' c hc)
    · rw [Bool.or_eq_true, decide_eq_true_eq] at c3
      have c3 := c3.resolve_left (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hge hr'))
      have h1 := Nat.mul_le_mul_left (p.ℓ + 1) hge
      have h2 := row_le hr' (show c + 1 ≤ p.ℓ from hc)
      have e : matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r' + (c + 1)) =
          matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + 1) + 1024 * ((p.ℓ + 1) * r' + c - (p.ℓ + 1) * r) := by
        omega_using [h1]
      have := h.mat ha r' hr' c hc
      rw [e] at this ⊢
      exact polys_keep L hP c3 (by omega_using [h1, h2]) this

omit hp in
theorem rows_start (σ s : State) (h : SP p k (p.k * p.ℓ) σ s) : RP p k 0 σ s := by
  refine ⟨h.tp, h.x24, fun _ h => absurd h (Nat.not_lt_zero _), fun ha r hr c hc => ?_⟩
  have := h.val ha (p.ℓ * r + c) (entry_lt hr hc)
  rwa [eSeed, eP, (entry_eq hc).1, (entry_eq hc).2] at this

/-- And the polynomial `f` in the place of the polynomial of the key of row `r`. -/
def RT (p : Params) (k : KeyKind) (f : List Byte → Poly) (r : Nat) (σ s : State) : Prop :=
  RP p k r σ s ∧ PolyIs s.mem (pa s (outP p k r)) (f (key p k σ))

/-- Where the polynomial of the key for row `r` is in the key, and its length. -/
def srcP (p : Params) : KeyKind → Nat → Ptr × Nat
  | .verifying, r => ((.x25, 32 + 320 * r), 320)
  | .signing, r => ((.x25, oT0 p + 416 * r), 416)

omit hp in
theorem unpack_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ r < 8, r < p.k →
    (rwChk (pR p k) (pW p k) (srcP p k r).1 (srcP p k r).2 (outP p k r) 1024 && rpChk p k r [(outP p k r, 1024)] &&
      decide ((srcP p k r).1.2 + (srcP p k r).2 ≤ k.len p) && decide (oT0 p + 416 * r = t0Off p r)) = true := by
  decide +kernel

omit hp in
theorem bp_t0 : BpOk 4095 4096 416 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem unpack_pc {P : Prims} (hP : PrepOk P) {r : Nat} (hr : r < p.k) :
    Pc p k (RP p k r) (RT p k (keyPoly0 p k · r) r) (unpack P p k r) := by
  have hkl := kl_all p hp
  have hc := unpack_chk p hp k (mem_kinds k) r (by omega_using [hr, hkl]) hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  cases k
  · refine ⟨fun σ s hv h => ?_, prel hp (fun _ _ h => h.tp) (t1At_tr hP.unpackT1 (layOkP p _) c1 fun _ _ h => h)
      fun _ _ _ _ _ _ _ h => h⟩
    refine WP.mono (t1At_ok (by decide) hP.unpackT1 (h.tp.lay hp hv) c1) fun s' ⟨hP', h24, hq⟩ =>
      ⟨h.keep hp hv hP' c2 h24, ?_⟩
    rw [hP'.pa (show Reg.x27 ∈ keptRegs by decide)]
    have e : bytesAt s.mem (pa s (.x25, 32 + 320 * r)) 320 = ((key p .verifying σ).drop (32 + 320 * r)).take 320 :=
      h.tp.keySlice c3
    rw [e] at hq
    exact hq
  · refine ⟨fun σ s hv h => ?_, prel hp (fun _ _ h => h.tp) (buAt_tr hP.bitUnpack (layOkP p _) c1 bp_t0 fun _ _ h => h)
      fun _ _ _ _ _ _ _ h => h⟩
    refine WP.mono (buAt_ok (by decide) hP.bitUnpack (h.tp.lay hp hv) c1 bp_t0) fun s' ⟨hP', h24, hq⟩ =>
      ⟨h.keep hp hv hP' c2 h24, ?_⟩
    rw [hP'.pa (show Reg.x27 ∈ keptRegs by decide)]
    have e : bytesAt s.mem (pa s (.x25, oT0 p + 416 * r)) 416 = ((key p .signing σ).drop (oT0 p + 416 * r)).take 416 :=
      h.tp.keySlice c3
    rw [e] at hq
    show PolyIs _ _ (toRq (bitUnpack ((List.drop (t0Off p r) _).take 416) 4095 4096))
    rw [← c4]
    exact hq

omit hp in
theorem ntt_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ r < 8, r < p.k →
    (ipChk (pR p k) (pW p k) (outP p k r) (sc oSS) && rpChk p k r [(outP p k r, 1024), (sc oSS, 1024)]) = true := by
  decide +kernel

theorem ntt_pc {P : Prims} (hP : PrepOk P) {r : Nat} (hr : r < p.k) :
    Pc p k (RT p k (keyPoly0 p k · r) r) (RP p k (r + 1)) (transform p k r) := by
  have hkl := kl_all p hp
  have hc := ntt_chk p hp k (mem_kinds k) r (by omega_using [hr, hkl]) hr
  simp only [Bool.and_eq_true] at hc
  refine ⟨fun σ s hv h => ?_, prel hp (fun _ _ h => h.1.tp) (ipAt_tr (t := ntt) hP.neon (layOkP p k) hc.1 fun _ _ h => h)
    fun _ _ _ _ h₁ h₂ _ h => ⟨h.1, h.2.1, h₁.2.1, h₂.2.1, h.2.2⟩⟩
  refine WP.mono (ipAt_ok (t := ntt) (by decide) hP.neon (h.1.tp.lay hp hv) hc.1 h.2.1) fun s' ⟨hP', h24, hq⟩ =>
    have h' := h.1.keep hp hv hP' hc.2 h24
    ⟨h'.tp, h'.x24, fun r' hr' => ?_, h'.mat⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hlt | rfl
  · exact h'.rows r' hlt
  · rw [h.2.2, keyPoly_eq] at hq
    rw [hP'.pa (show Reg.x27 ∈ keptRegs by decide)]
    exact hq

theorem rows_pc {P : Prims} (hP : PrepOk P) : Pc p k (RP p k 0) (RP p k p.k) (seqR (row P p k) 0 p.k) := by
  have := Pc.seqR (I := RP p k) (f := row P p k) p.k 0 fun r _ hr => by
    rw [Nat.zero_add] at hr
    exact (unpack_pc hp hP hr).seq (ntt_pc hp hP hr)
  rwa [Nat.zero_add] at this

/-! ## The encoded key and the flag -/

omit hp in
theorem last_chk : ∀ p ∈ params, ∀ k ∈ kinds,
    (copyChk (pR p k) (pW p k) (.x27, 0) (.x25, 0) (k.len p) && rpChk p k p.k [((.x27, 0), k.len p)] &&
      rpChk p k p.k [((.x27, k.len p), 8)] && keepB (pR p k) (pW p k) [((.x27, k.len p), 8)] (.x27, 0) (k.len p) &&
      inB (pW p k) (.x27, k.len p) 8 && decide (k.len p % 8 = 0 ∧ k.len p < 4096 * 8)) = true := by
  decide +kernel

/-- With the encoded key. -/
def KP (p : Params) (k : KeyKind) (σ s : State) : Prop :=
  RP p k p.k σ s ∧ bytesAt s.mem (pa s (.x27, 0)) (k.len p) = key p k σ

theorem key_pc : Pc p k (RP p k p.k) (KP p k) (copy (.x27, 0) (.x25, 0) (k.len p)) := by
  have hc := last_chk p hp k (mem_kinds k)
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, _⟩, _⟩, _⟩, _⟩ := hc
  refine ⟨fun σ s hv h => ?_, ptaint hp (fun _ _ h => h.tp) bases (fun _ h => h) (copyT (by decide) (by decide) _ _ _)⟩
  refine WP.mono (copy_ok (h.tp.lay hp hv) c1) fun s' ⟨hP', h24, hb⟩ => ⟨h.keep hp hv hP' c2 h24, ?_⟩
  rw [hP'.pa (show Reg.x27 ∈ keptRegs by decide), hb, h.tp.key]

/-- With everything. -/
def FP (p : Params) (k : KeyKind) (σ s : State) : Prop :=
  KP p k σ s ∧ matrixKeyFlag (k.len p) s.mem (σ.gpr .x1) = keyF p (key p k σ)

omit hp in
theorem flag_taint : ∀ p ∈ params, ∀ k ∈ kinds,
    (taint.check (AArch64.Taint.ofRegs [.x27]) (.block (setFlag p k)) (.block [])).isSome = true := by
  decide +kernel

theorem flag_pc : Pc p k (KP p k) (FP p k) (.block (setFlag p k)) := by
  have hc := last_chk p hp k (mem_kinds k)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, _⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  refine ⟨fun σ s hv h => ?_, ptaint hp (fun _ _ h => h.1.tp) [.x27] (by decide) (flag_taint p hp k (mem_kinds k))⟩
  have L := h.1.tp.lay hp hv
  unfold setFlag
  refine wp_strx (a := pa s (.x27, k.len p)) c6 rfl (L.inW c5) fun s' m => wp_nil ?_
  have hP' : PPostB stk s s' [((.x27, k.len p), 8)] := by
    refine postB_of_keep (rs := []) ⟨fun r _ => congrFun m.gpr r, m.rd, m.wr, m.sp, m.vcs⟩ (by decide) ?_
    rw [m.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨h.1.keep hp hv hP' c3 (congrFun m.gpr .x24), (L.keepBytes hP' c4).trans h.2⟩, ?_⟩
  rw [matrixKeyFlag, ← h.1.tp.x27, m.mem]
  exact (Mem.readW_writeW_self64 _ _ _).trans h.1.x24

end

/-! ## The function -/

theorem FP.prepared {p : Params} {k : KeyKind} {σ s : State} (h : FP p k σ s) :
    Prepared p k (key p k σ) s.mem (σ.gpr .x1) := by
  obtain ⟨⟨hr, he⟩, hf⟩ := h
  have e27 := hr.tp.x27
  refine Prepared.of ?_ hf (fun r hr' => ?_) fun ha r hr' c hc => ?_
  · rwa [Verify.vpa0, e27] at he
  · have := hr.rows r hr'
    rwa [pa, e27] at this
  · have := hr.mat ha r hr' c hc
    rwa [pa, e27] at this

theorem prepare_pc {P : Prims} (hP : PrepOk P) {p : Params} (hp : p ∈ params) (k : KeyKind) :
    Pc p k (fun σ s => s = σ) (Ret (FP p k)) (prepare P p k) := by
  unfold prepare
  exact (enter_pc hp).seq ((matrix_pc hp hP).seq (((rows_pc hp hP).mono (rows_start (p := p) (k := k)) fun _ _ h => h).seq
    ((key_pc hp).seq ((flag_pc hp).seq (epi_pc hp fun _ _ h => h.1.1.tp)))))

theorem prepare_correct {P : Prims} (hP : PrepOk P) {p : Params} (hp : p ∈ params) {k : KeyKind} {σ : State}
    (hv : PPre p k σ) :
    ∃ t s', Exec isa (prepare P p k) σ t s' ∧ abiPreserved σ s' ∧ Prepared p k (key p k σ) s'.mem (σ.gpr .x1) := by
  obtain ⟨t, s', he, s₀, h₀, hm, ha⟩ := (prepare_pc hP hp k).ok σ σ hv rfl
  exact ⟨t, s', he, ha, by rw [hm]; exact h₀.prepared⟩

theorem prepare_ct {P : Prims} (hP : PrepOk P) {p : Params} (hp : p ∈ params) (k : KeyKind) :
    ConstantTime isa (PPre p k) (PPub p k) (prepare P p k) :=
  fun s₁ s₂ _ _ _ _ h₁ h₂ pub e₁ e₂ => ((prepare_pc hP hp k).tr _ _ _ _ _ _ ⟨s₁, s₂, h₁, h₂, pub, rfl, rfl⟩ e₁ e₂).1

/-! ## The contracts -/

/-- A state satisfying the preconditions of the contracts. -/
def prepSat (p : Params) (k : KeyKind) : State where
  gpr r := match r with
    | .x0 => 0x10000 | .x1 => 0x100000 | .x2 => 0x200000 | _ => 0
  sp := 0x800000
  mem _ := 0
  rd := [⟨0x10000, k.len p⟩]
  wr := [⟨0x100000, keyB p k⟩, ⟨0x200000, scrLen p⟩]

theorem public_sat : ∀ p ∈ params, ∃ s, (publicContract p AArch64.abi 256).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨prepSat mlDsa44 .verifying, ?_⟩
    sig_sat_check [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
  · refine ⟨prepSat mlDsa65 .verifying, ?_⟩
    sig_sat_check [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
  · refine ⟨prepSat mlDsa87 .verifying, ?_⟩
    sig_sat_check [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]

theorem secret_sat : ∀ p ∈ params, ∃ s, (secretContract p AArch64.abi 256).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨prepSat mlDsa44 .signing, ?_⟩
    sig_sat_check [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
  · refine ⟨prepSat mlDsa65 .signing, ?_⟩
    sig_sat_check [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
  · refine ⟨prepSat mlDsa87 .signing, ?_⟩
    sig_sat_check [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]

theorem public_pre {p : Params} {s : State} (h : (publicContract p AArch64.abi stk).pre s) : PPre p .verifying s := by
  sig_pre [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs] at h
  obtain ⟨hwf, hrd, hwr, d1, d2, d3, k1, k2, k3, n1, n2, n3⟩ := h
  exact ⟨le_of_wfP hwf, hrd, hwr, d1, d2, d3, k1, k2, k3, n1, n2, n3⟩

theorem secret_pre {p : Params} {s : State} (h : (secretContract p AArch64.abi stk).pre s) : PPre p .signing s := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs] at h
  obtain ⟨hwf, hrd, hwr, d1, d2, d3, k1, k2, k3, n1, n2, n3⟩ := h
  exact ⟨le_of_wfP hwf, hrd, hwr, d1, d2, d3, k1, k2, k3, n1, n2, n3⟩

theorem public_verified {P : Prims} (hP : PrepOk P) {p : Params} (hp : p ∈ params) :
    Verified AArch64.target (prepare P p .verifying) (publicContract p AArch64.abi stk) := by
  refine ⟨fun σ h => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ pub e₁ e₂ => ?_,
    FrameAbi.abi.stackMono (Nat.le_of_ble_eq_true rfl) (by decide) (public_sat p hp)⟩
  · obtain ⟨t, s', he, ha, h'⟩ := prepare_correct hP hp (public_pre h)
    refine ⟨t, s', he, ha, ?_⟩
    sig_post [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
    exact h'
  · sig_pub [publicContract, preparePublicKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs] at pub
    obtain ⟨hsp, hb, h0, h1, h2⟩ := pub
    exact prepare_ct hP hp _ _ _ _ _ _ _ (public_pre h₁) (public_pre h₂)
      ⟨h0, h1, h2, hsp, congrArg vRho (Proof.MlDsa.KeyGen.leakBytes_inj hb)⟩ e₁ e₂

theorem secret_verified {P : Prims} (hP : PrepOk P) {p : Params} (hp : p ∈ params) :
    Verified AArch64.target (prepare P p .signing) (secretContract p AArch64.abi stk) := by
  refine ⟨fun σ h => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ pub e₁ e₂ => ?_,
    FrameAbi.abi.stackMono (Nat.le_of_ble_eq_true rfl) (by decide) (secret_sat p hp)⟩
  · obtain ⟨t, s', he, ha, h'⟩ := prepare_correct hP hp (secret_pre h)
    refine ⟨t, s', he, ha, ?_⟩
    sig_post [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs]
    exact h'
  · sig_pub [secretContract, prepareSecretKeyMatrixSig, AArch64.abi, VG.AArch64.argRegs] at pub
    obtain ⟨hsp, hb, h0, h1, h2⟩ := pub
    exact prepare_ct hP hp _ _ _ _ _ _ _ (secret_pre h₁) (secret_pre h₂)
      ⟨h0, h1, h2, hsp, Proof.MlDsa.KeyGen.leakBytes_inj hb⟩ e₁ e₂

end VG.Proof.MlDsa.AArch64.PreparedKey
