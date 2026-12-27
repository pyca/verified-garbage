module

import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragHash
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragOf
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragC
meta import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
meta import VerifiedGarbage.Proof.MlKem.Kpke16Contract
meta import VerifiedGarbage.Proof.MlKem.KpkeMulContract
public import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlKem.X86_64.FragHash
public import VerifiedGarbage.Proof.MlKem.X86_64.FragOf
public import VerifiedGarbage.Proof.MlKem.X86_64.FragC
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
public import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel

/-! ### `MlDsa.X86_64.KeyGen.Inv`, which only this module used -/

section

/-!
# ML-DSA key generation on x86-64: what holds throughout, and pieces

What holds of the state throughout (`KC`: `Top`, the seed `ξ` at `seed`, and
MXCSR's control bits), and a piece of code (`Piece p I J c`): it takes each
run from `I` to `J` (`ok`), and two runs related by `I` leak the same (`tr`).
Pieces compose (`Piece.seq`, `Piece.seqR`), which proves correctness and
constant time together.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params keyGenSeeds)
open VG.Spec.Sha3 (bytesAt)

/-! ## The seed and what it gives -/

/-- `ξ`. -/
abbrev xiOf (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) 32
/-- `ρ`, `ρ′` and `K`. -/
abbrev rhoOf (p : Params) (σ : State) : List Byte := (keyGenSeeds p (xiOf σ)).1
abbrev rho'Of (p : Params) (σ : State) : List Byte := (keyGenSeeds p (xiOf σ)).2.1
abbrev kOf (p : Params) (σ : State) : List Byte := (keyGenSeeds p (xiOf σ)).2.2

/-! ## What holds throughout -/

/-- What holds throughout, from the entry state `σ`. -/
structure KC (p : Params) (σ s : State) : Prop where
  top : Top kgM σ s
  mx : MX s = MX σ

/-- A piece that writes `ws` keeps `KC`. -/
def kcChk (p : Params) (ws : List (Ptr × Nat)) : Bool := topChk (kgB p) ws

/-- Until the first hash: `KC`, and `seed` in `r14`. -/
structure KC0 (p : Params) (σ s : State) : Prop where
  top : Top kgM0 σ s
  xi : bytesAt s.mem (pa s (.r14, 0)) 32 = xiOf σ
  mx : MX s = MX σ

/-- A piece that writes `ws` keeps `KC0`. -/
def kc0Chk (p : Params) (ws : List (Ptr × Nat)) : Bool := topChk (kgB0 p) ws && keepB (kgB0 p) ws (.r14, 0) 32

/-- A piece that writes `ws` keeps `K1`. -/
def k1Chk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  kcChk p ws && keepB (kgB p) ws (sc oHX) 128 && keepB (kgB p) ws (sc oSB) 64 &&
    keepB (kgB p) ws (sc (oSB + 65)) 1 &&
    (List.range 8).all fun k => keepB (kgB p) ws (sc (oSA8 + 34 * k)) 32

section
variable {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ)
include hF hp

theorem KC.lay {s : State} (h : KC p σ s) : Lay kgR (kgW p) s := kgLay hF hp h.top

theorem KC.site {s : State} (h : KC p σ s) : Site p s := ⟨h.lay hF hp, by rw [h.top.rsp]; exact hp.1⟩

theorem KC.step {s s' : State} (h : KC p σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hx : MX s' = MX s)
    (hc : kcChk p ws = true) : KC p σ s' :=
  ⟨h.top.step (h.lay hF hp) hP kgM_bases hc, hx.trans h.mx⟩

theorem KC0.lay {s : State} (h : KC0 p σ s) : Lay kgR0 (kgW p) s := kgLay0 hF hp h.top

theorem KC0.step {s s' : State} (h : KC0 p σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hx : MX s' = MX s)
    (hc : kc0Chk p ws = true) : KC0 p σ s' := by
  simp only [kc0Chk, Bool.and_eq_true] at hc
  have L := h.lay hF hp
  exact ⟨h.top.step L hP kgM0_bases hc.1, by rw [L.keepBytes hP hc.2]; exact h.xi, hx.trans h.mx⟩

end

theorem KC0.kc {p : Params} {σ s : State} (h : KC0 p σ s) : KC p σ s := ⟨topKg h.top, h.mx⟩

theorem kc0_lrel {p : Params} (hF : PFacts p) {σ₁ σ₂ x y : State} (p₁ : (kgK p).pre σ₁) (p₂ : (kgK p).pre σ₂)
    (pub : (kgK p).pub σ₁ σ₂) (h₁ : KC0 p σ₁ x) (h₂ : KC0 p σ₂ y) : LRel kgR0 (kgW p) x y := by
  obtain ⟨e1, e2, e3, e4, e5, _⟩ := pub
  refine ⟨h₁.lay hF p₁, h₂.lay hF p₂, fun b hb => ?_, by rw [h₁.top.rsp, h₂.top.rsp, e5]⟩
  simp only [kgR0, kgW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · rw [h₁.top.regs (.r14, .rdi) (by decide), h₂.top.regs (.r14, .rdi) (by decide), e1]
  · rw [h₁.top.regs (.rbx, .rcx) (by decide), h₂.top.regs (.rbx, .rcx) (by decide), e4]
  · rw [h₁.top.regs (.r12, .rsi) (by decide), h₂.top.regs (.r12, .rsi) (by decide), e2]
  · rw [h₁.top.regs (.r13, .rdx) (by decide), h₂.top.regs (.r13, .rdx) (by decide), e3]

theorem kc_two {p : Params} (hF : PFacts p) {σ₁ σ₂ x y : State} (p₁ : (kgK p).pre σ₁) (p₂ : (kgK p).pre σ₂)
    (pub : (kgK p).pub σ₁ σ₂) (h₁ : KC p σ₁ x) (h₂ : KC p σ₂ y) : Two p x y := by
  obtain ⟨e1, e2, e3, e4, e5, _⟩ := pub
  refine ⟨h₁.site hF p₁, h₂.site hF p₂, fun r hr => ?_, by rw [h₁.top.rsp, h₂.top.rsp, e5]⟩
  simp only [kgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.top.regs (.rbx, .rcx) (by decide), h₂.top.regs (.rbx, .rcx) (by decide), e4]
  · rw [h₁.top.regs (.r12, .rsi) (by decide), h₂.top.regs (.r12, .rsi) (by decide), e2]
  · rw [h₁.top.regs (.r13, .rdx) (by decide), h₂.top.regs (.r13, .rdx) (by decide), e3]

/-! ## Pieces -/

/-- Two runs of the function, from entry states that satisfy the
precondition and agree on the public data, each related by `I` to its
entry state. -/
abbrev R (p : Params) (I : State → State → Prop) : State → State → Prop := Rel2 (kgK p).pre (kgK p).pub I

/-- `c` takes each run from `I` to `J`, and leaks the same in two runs related by `I`. -/
structure Piece (p : Params) (I J : State → State → Prop) (c : Prog isa) : Prop where
  ok : ∀ σ s, (kgK p).pre σ → I σ s → WP isa c s (J σ)
  tr : RelCT isa (R p I) c fun _ _ => True

section
variable {p : Params} {I J K : State → State → Prop}

theorem Piece.seq {c₁ c₂ : Prog isa} (h₁ : Piece p I J c₁) (h₂ : Piece p J K c₂) : Piece p I K (.seq c₁ c₂) :=
  ⟨fun σ s hp hs => WP.seq (WP.mono (h₁.ok σ s hp hs) fun s' h => h₂.ok σ s' hp h),
    RelCT.seq (relInv h₁.ok h₁.tr) h₂.tr⟩

theorem Piece.mono {c : Prog isa} {I' J' : State → State → Prop} (h : Piece p I J c)
    (hI : ∀ σ s, (kgK p).pre σ → I' σ s → I σ s) (hJ : ∀ σ s, (kgK p).pre σ → J σ s → J' σ s) :
    Piece p I' J' c :=
  ⟨fun σ s hp hs => WP.mono (h.ok σ s hp (hI σ s hp hs)) fun s' h => hJ σ s' hp h,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, hI _ _ p₁ i₁, hI _ _ p₂ i₂⟩)
      fun _ _ h => h⟩

theorem Piece.seqR {f : Nat → Prog isa} {I : Nat → State → State → Prop} :
    ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → Piece p (I k) (I (k + 1)) (f k)) →
      Piece p (I a) (I (a + n)) (seqR f a n)
  | n, a, h =>
    ⟨fun σ s hp hs => seqR_ok (I := fun k => I k σ) n a (fun k h₁ h₂ s hs => (h k h₁ h₂).ok σ s hp hs) s hs,
      RelCT.mono (seqR_tr (R := fun k => R p (I k)) n a fun k h₁ h₂ => relInv (h k h₁ h₂).ok (h k h₁ h₂).tr)
        (fun _ _ h => h) fun _ _ _ => trivial⟩

/-- A piece's constant time, from a relation implied by the invariants of two runs. -/
theorem rel_of {c : Prog isa} {Q : State → State → Prop} (htr : RelCT isa Q c fun _ _ => True)
    (h : ∀ σ₁ σ₂ x y, (kgK p).pre σ₁ → (kgK p).pre σ₂ → (kgK p).pub σ₁ σ₂ → I σ₁ x → I σ₂ y → Q x y) :
    RelCT isa (R p I) c fun _ _ => True :=
  RelCT.mono htr (fun _ _ ⟨_, _, p₁, p₂, hpub, i₁, i₂⟩ => h _ _ _ _ p₁ p₂ hpub i₁ i₂) fun _ _ h => h

end

end VG.Proof.MlDsa.X86_64.KeyGen

namespace VG.Proof.MlDsa.X86_64.KeyGen

/-- `lay`, which also unfolds the checks of pieces (`kcChk`, `copyChk`, `hashChk`, …). -/
tactic_template "layk" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| lay [VG.Proof.MlDsa.X86_64.KeyGen.kcChk, VG.Proof.MlDsa.X86_64.KeyGen.k1Chk, VG.Proof.MlKem.X86_64.topChk, VG.Proof.MlKem.X86_64.copyChk,
      VG.Proof.MlKem.X86_64.hashChk, VG.Proof.MlKem.X86_64.pieceChk, VG.Proof.MlKem.X86_64.kabsChk,
      VG.Proof.MlKem.X86_64.ksqzChk, VG.Proof.MlKem.X86_64.kChk, VG.Proof.MlKem.X86_64.rdOk,
      VG.Proof.MlKem.X86_64.wrOk, List.range_succ, List.range_zero, List.all_append, List.nil_append,
      List.all_cons, List.all_nil, VG.Impl.MlKem.X86_64.oSV, $ls,*])

/-- `layk` without extra lemmas. -/
tactic_template "layk" : tactic => `(tactic| layk [])

/-- A check about the layout that mentions no variable but the parameter set and
bounded indices, decided for each parameter set (`decide_at`): cheaper than
`layk`, which unfolds it into arithmetic on the parameters for `omega`, unless
there are many indices to try. -/
tactic_template "layd" : tactic => `(tactic| (
      have hmem := (‹VG.Proof.MlDsa.X86_64.KeyGen.PFacts _›).mem; decide_at hmem))

section
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params)

theorem keepB_append {bs : List (Reg × Nat)} {ws₁ ws₂ : List (Ptr × Nat)} {q : Ptr} {l : Nat}
    (h₁ : keepB bs ws₁ q l = true) (h₂ : keepB bs ws₂ q l = true) : keepB bs (ws₁ ++ ws₂) q l = true := by
  simp only [keepB, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem kcChk_append {p : Params} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : kcChk p ws₁ = true)
    (h₂ : kcChk p ws₂ = true) : kcChk p (ws₁ ++ ws₂) = true := by
  simp only [kcChk, topChk, List.all_append, Bool.and_eq_true, List.all_eq_true] at *
  exact ⟨fun k hk => keepB_append (h₁.1 k hk) (h₂.1 k hk), h₁.2, h₂.2⟩

theorem k1Chk_append {p : Params} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : k1Chk p ws₁ = true)
    (h₂ : k1Chk p ws₂ = true) : k1Chk p (ws₁ ++ ws₂) = true := by
  simp only [k1Chk, Bool.and_eq_true, List.all_eq_true] at *
  obtain ⟨⟨⟨⟨a₁, b₁⟩, d₁⟩, e₁⟩, f₁⟩ := h₁
  obtain ⟨⟨⟨⟨a₂, b₂⟩, d₂⟩, e₂⟩, f₂⟩ := h₂
  exact ⟨⟨⟨⟨kcChk_append a₁ a₂, keepB_append b₁ b₂⟩, keepB_append d₁ d₂⟩, keepB_append e₁ e₂⟩,
    fun k hk => keepB_append (f₁ k hk) (f₂ k hk)⟩

/-- `k1Chk` of a write to `scratch` from `oSS` on, proved once for any region. -/
theorem k1Chk_rbx {p : Params} {o n : Nat} (h1 : VG.Impl.MlKem.X86_64.oSS ≤ o) (h2 : o + n ≤ scrLen p) :
    k1Chk p [((.rbx, o), n)] = true := by
  simp only [VG.Impl.MlKem.X86_64.oSS] at h1
  simp only [scrLen, Spec.MlDsa.keyGenScratchWords] at h2
  rw [k1Chk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨by layk, fun k hk => ?_⟩
  rw [List.mem_range] at hk
  layk

end

end VG.Proof.MlDsa.X86_64.KeyGen

end

end

/-!
# ML-DSA key generation on x86-64: the prologue and the seeds

The prologue saves the callee-saved registers and keeps the pointers
(`pro_piece`); then `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)` to `HX`, `ρ` to the seeds
of `RejNTTPoly` and `ρ′ ‖ 0` to that of `RejBoundedPoly` (`seeds_piece`,
`K1`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc setB copy topPro at_ seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params keyGenSeeds integerToBytes)
open VG.Spec.Sha3 (bytesAt)

/-! ## Two runs in the layout -/

theorem Two.lrel {p : Params} {x y : State} (h : Two p x y) : LRel kgR (kgW p) x y :=
  ⟨h.sx.lay, h.sy.lay, fun b hb => h.regs _ (by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp [kgRegs]), h.rsp⟩

/-- A piece of code that keeps the layout, from two runs in it, leaves two runs in it. -/
theorem Two.step {p : Params} {c : Prog isa} (htr : RelCT isa (Two p) c fun _ _ => True)
    (hok : ∀ x, Site p x → WP isa c x fun x' => ∃ W, PostB x x' W) : RelCT isa (Two p) c (Two p) :=
  RelCT.postDep htr (F := fun x x' => ∃ W, PostB x x' W) (fun x y h => ⟨hok x h.sx, hok y h.sy⟩)
    fun x y x' y' h ⟨_, hx⟩ ⟨_, hy⟩ => ⟨⟨h.sx.lay.post hx (kgB_bases p), by rw [hx.rsp]; exact h.sx.h32⟩,
      ⟨h.sy.lay.post hy (kgB_bases p), by rw [hy.rsp]; exact h.sy.h32⟩,
      fun r hr => by
        have hb : r ∈ bases := by simp only [kgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl | rfl | rfl <;> decide
        rw [hx.bs r hb, hy.bs r hb]; exact h.regs r hr, by rw [hx.rsp, hy.rsp]; exact h.rsp⟩

theorem two_rbx {p : Params} {x y : State} (h : Two p x y) : ∀ r ∈ [Reg.rbx], x.gpr r = y.gpr r := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact h.regs .rbx (by decide)

/-! ## Pieces with the sponge, a byte or a copy -/

theorem copy_noLd (dst src : Ptr) (n : Nat) : noLd (copy dst src n) = true := by
  unfold copy Impl.MlKem.X86_64.copyLen
  split <;> rfl

theorem setB_noLd (q : Ptr) (v : Nat) : noLd (.block (setB q v)) = true := by
  unfold setB
  rcases loadImm_cases .rax (BitVec.ofNat 32 v) with h | ⟨_, h⟩ <;> rw [h] <;> rfl

section
variable {p : Params} {rbs : List (Reg × Nat)} {s : State} (L : Lay rbs (kgW p) s)
include L

theorem setB_okM {q : Ptr} {v : Nat} (hr : q.1 ≠ .rax) (hv : v < 256) (hc : inB (kgW p) q 1 = true) :
    WP isa (.block (setB q v)) s fun s' => (PPost s s' [(q, 1)] ∧ bytesAt s'.mem (pa s q) 1 = [BitVec.ofNat 8 v]) ∧
      MX s' = MX s :=
  WP.mx (noLd_spec (setB_noLd q v)) (setB_okL L hr hv hc)

theorem copy_okM {dst src : Ptr} {n : Nat} (hsr : src.1 ≠ .rdi) (hc : copyChk (rbs ++ kgW p) (kgW p) dst src n = true) :
    WP isa (copy dst src n) s fun s' => (PPost s s' [(dst, n)] ∧
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n) ∧ MX s' = MX s :=
  WP.mx (noLd_spec (copy_noLd _ _ _)) (copy_okL L hsr hc)

end

theorem noLd_seq {a b : Prog isa} (ha : noLd a = true) (hb : noLd b = true) : noLd (.seq a b) = true := by
  simp only [noLd, Code.allInstrs] at ha hb ⊢; rw [ha, hb]; rfl

theorem noLd_call {n : String} {b : Prog isa} (hb : noLd b = true) : noLd (.call n b) = true := by
  simp only [noLd, Code.allInstrs] at hb ⊢; exact hb

/-- A sponge function called as proven (`Stream.SpongeVia`). -/
theorem noLd_via {v : Impl.Sha3.X86_64.Stream.SpongeVia} {i : Nat} {n : String} {b : Prog isa}
    (hv : v.proven = true) (hb : noLd b = true) : noLd (v.call i n b) = true := by
  cases v with
  | direct => exact noLd_call hb
  | lea => exact noLd_call (noLd_seq rfl hb)
  | slots => exact absurd hv Bool.false_ne_true

section
open VG.Proof.Sha3.X86_64 (Permutation)
open VG.Impl.Sha3.X86_64.Stream (absorbWith padWith squeezeWith)

theorem absorb_noLd (Q : Permutation) : noLd (absorbWith Q.callee) = true :=
  Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _) Q.blocksNoMx (by decide +kernel)

theorem pad_noLd (Q : Permutation) : noLd (padWith Q.callee) = true :=
  Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Pad.pad_fill _) Q.noMx (by decide +kernel)

theorem squeeze_noLd (Q : Permutation) : noLd (squeezeWith Q.callee) = true :=
  Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Squeeze.squeeze_fill _) Q.noMx (by decide +kernel)

theorem absAll_noLd (Q : Permutation) (rate : Nat) :
    ∀ (ps : List (Ptr × Nat)) (pos : Nat), noLd (VG.Impl.MlKem.X86_64.absAllWith Q.callee rate ps pos) = true
  | [], _ => rfl
  | _ :: ps, pos => noLd_seq (noLd_seq (by
      rcases loadImm_cases .rdx (BitVec.ofNat 32 pos) with h | ⟨_, h⟩ <;> rw [h] <;> rfl)
      (noLd_via Q.viaOk (absorb_noLd Q))) (absAll_noLd Q rate ps _)

theorem hash_noLd (Q : Permutation) (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) :
    noLd (VG.Impl.MlKem.X86_64.hashAtWith Q.callee ps rate suffix out len) = true :=
  noLd_seq (by rfl) (noLd_seq (absAll_noLd Q rate ps 0) (noLd_seq (noLd_seq (by rfl) (noLd_via Q.viaOk (pad_noLd Q)))
    (noLd_seq (by rfl) (noLd_via Q.viaOk (squeeze_noLd Q)))))

/-- `P`'s absorption of the pieces, its sponge function called by name. -/
theorem absAllC_by (P : Prims) (rate : Nat) :
    ∀ (ps : List (Ptr × Nat)) (pos : Nat),
      absAllC P direct rate ps pos = absAllBy (.call ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb) rate ps pos
  | [], _ => rfl
  | (q, l) :: ps, pos => by
    rw [absAllC, absAllBy, absAllC_by P rate ps]; rfl

/-- `P`'s hash, its sponge functions called by name. -/
theorem hashC_by (P : Prims) (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) :
    hashC P direct ps rate suffix out len = hashBy (.call ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb)
      (.call ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad) (.call ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze)
      ps rate suffix out len := by
  rw [hashC, hashBy, absAllC_by]; rfl

theorem absAllBy_noLd {f : String} {c : Prog isa} (hc : noLd c = true) (rate : Nat) :
    ∀ (ps : List (Ptr × Nat)) (pos : Nat), noLd (absAllBy (.call f c) rate ps pos) = true
  | [], _ => rfl
  | _ :: ps, pos => noLd_seq (noLd_seq (by
      rcases loadImm_cases .rdx (BitVec.ofNat 32 pos) with h | ⟨_, h⟩ <;> rw [h] <;> rfl)
      (noLd_call hc)) (absAllBy_noLd hc rate ps _)

theorem hashBy_noLd {fa fp fs : String} {ca cp cs : Prog isa} (ha : noLd ca = true) (hp : noLd cp = true)
    (hs : noLd cs = true) (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) :
    noLd (hashBy (.call fa ca) (.call fp cp) (.call fs cs) ps rate suffix out len) = true :=
  noLd_seq (by rfl) (noLd_seq (absAllBy_noLd ha rate ps 0) (noLd_seq (noLd_seq (by rfl) (noLd_call hp))
    (noLd_seq (by rfl) (noLd_call hs))))

theorem hash_okM {p : Params} {P : Prims} (hK : KeccakOk P) {rbs : List (Reg × Nat)} {ps : List (Ptr × Nat)}
    {rate suffix : Nat} {out : Ptr} {len : Nat} (hc : hashChk (rbs ++ kgW p) (kgW p) ps rate out len = true)
    (hsuf : suffix < 256) {s : State} (L : Lay rbs (kgW p) s)
    (hcs : ∀ b ∈ rbs ++ kgW p, b.1 ∈ bases := by exact kgB_bases p) :
    WP isa (hashC P direct ps rate suffix out len) s fun s' => (PPost s s' [(sc 0, 200), (sc 200, 640), (out, len)] ∧
      bytesAt s'.mem (pa s out) len =
        Spec.Sha3.squeezeFrom rate (Proof.MlKem.padded rate (BitVec.ofNat 8 suffix) (pieces s ps)) 0 len) ∧
      MX s' = MX s := by
  rw [hashC_by]
  exact WP.mx (noLd_spec (hashBy_noLd hK.noMx.1 hK.noMx.2.1 hK.noMx.2.2 ps rate suffix out len))
    (hashBy_ok hK.absorb hK.pad hK.squeeze hcs hc hsuf L)

theorem hash_trC {P : Prims} (hK : KeccakOk P) {rbs wbs : List (Reg × Nat)} (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases)
    {ps : List (Ptr × Nat)} {rate suffix : Nat} {out : Ptr} {len : Nat}
    (hc : hashChk (rbs ++ wbs) wbs ps rate out len = true) (hsuf : suffix < 256) :
    RelCT isa (LRel rbs wbs) (hashC P direct ps rate suffix out len) fun _ _ => True := by
  rw [hashC_by]
  exact hashBy_tr hK.absorb hK.pad hK.squeeze hcs hc hsuf
end

/-! ## The prologue -/

theorem pro_eq : pro = [.store (at_ .rcx 840) .rbx, .store (at_ .rcx 848) .rbp, .store (at_ .rcx 856) .r12,
    .store (at_ .rcx 864) .r13, .store (at_ .rcx 872) .r14, .store (at_ .rcx 880) .r15, .mov .rbx (.reg .rcx),
    .mov .r14 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx), .mov32 .r15 (.imm 1)] := rfl

theorem pro_ok {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) :
    WP isa (.block pro) σ fun s => KC0 p σ s ∧ s.gpr .r15 = 1 := by
  have hp' := hp
  obtain ⟨_, hrd, hwr, d1, d2, d3, d4, d5, d6, r1, r2, r3, r4, k1, k2, k3, k4, n1, n2, n3, n4⟩ := hp'
  have hS : ⟨σ.gpr .rcx, scrLen p⟩ ∈ σ.wr := by rw [hwr]; simp
  have hs : 888 ≤ scrLen p := by have := hF.k; simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_arith
  have hs2 : scrLen p < 2 ^ 64 := by
    have := hF.k; have := hF.l; have := hF.kl; simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_arith
  have c : ∀ o, o + 8 ≤ 888 → (⟨σ.gpr .rcx, scrLen p⟩ : Region).Contains (σ.gpr .rcx + BitVec.ofNat 64 o) 8 :=
    fun o ho => contains_offset' (by omega_arith) (by omega_arith)
  have w : ∀ o, o + 8 ≤ 888 → InRegions σ.wr (σ.gpr .rcx + BitVec.ofNat 64 o) 8 := fun o ho => ⟨_, hS, c o ho⟩
  have w0 := w 840 (by omega_arith); have w1 := w 848 (by omega_arith); have w2 := w 856 (by omega_arith)
  have w3 := w 864 (by omega_arith); have w4 := w 872 (by omega_arith); have w5 := w 880 (by omega_arith)
  rw [pro_eq]
  refine WP.mono (WP.mx (noLd_spec (by rfl)) (WP.keep [.rbx, .r14, .r12, .r13, .r15] (Q := fun s =>
    s.mem = (((((σ.mem.writeW (σ.gpr .rcx + BitVec.ofNat 64 840) (σ.gpr .rbx)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 848) (σ.gpr .rbp)).writeW (σ.gpr .rcx + BitVec.ofNat 64 856) (σ.gpr .r12)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 864) (σ.gpr .r13)).writeW (σ.gpr .rcx + BitVec.ofNat 64 872) (σ.gpr .r14)).writeW
      (σ.gpr .rcx + BitVec.ofNat 64 880) (σ.gpr .r15) ∧
    s.gpr .rbx = σ.gpr .rcx ∧ s.gpr .r14 = σ.gpr .rdi ∧ s.gpr .r12 = σ.gpr .rsi ∧ s.gpr .r13 = σ.gpr .rdx ∧
    s.gpr .r15 = 1)
    (by xrun [w0, w1, w2, w3, w4, w5]) (by decide))) fun s ⟨⟨⟨hm, hbx, hbp, h12, h13, h15⟩, k⟩, hx⟩ => ⟨?_, h15⟩
  have hf : Frame [⟨σ.gpr .rcx, scrLen p⟩] σ.mem s.mem := by
    rw [hm]
    exact (((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 840 (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (c 848 (by omega_arith))).writeW (List.mem_singleton_self _) _ (c 856 (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (c 864 (by omega_arith))).writeW (List.mem_singleton_self _) _ (c 872 (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (c 880 (by omega_arith)))
  have hsp : s.gpr .rsp = σ.gpr .rsp := k.gpr (by decide)
  refine ⟨⟨k.2.1, k.2.2, hsp, fa4 hbx hbp h12 h13, fun j hj => ?_, k.gpr (by decide), ?_⟩, ?_, hx⟩
  · simp only [pa, hbx, hm]
    exact stores_read σ.mem (σ.gpr .rcx) (fun j => σ.gpr (savedReg j)) j hj
  · exact hf.readW (Region.contains_self _ _) (by simpa using r4) (by decide)
  · rw [pa, hbp, add_ofNat_zero]
    exact Proof.MlKem.bytesAt_frame hf (by simpa using d3) (by decide)

theorem pro_piece {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => s = σ) (fun σ s => KC0 p σ s ∧ s.gpr .r15 = 1) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact pro_ok hF hp,
    taintRel [.rcx, .rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂
      exact fa4 pub.2.2.2.1 pub.1 pub.2.1 pub.2.2.1) (by taint_decide)⟩

/-! ## The seeds -/

/-- `H(ξ ‖ k ‖ ℓ, 128)`. -/
abbrev hxOf (p : Params) (σ : State) : List Byte := Spec.MlDsa.H (xiOf σ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128

/-- After the seeds, with `ρ` copied to the first `j` seeds of `oSA8`. -/
structure K1R (p : Params) (j : Nat) (σ s : State) : Prop where
  kc : KC p σ s
  hx : bytesAt s.mem (pa s (sc oHX)) 128 = hxOf p σ
  sb : bytesAt s.mem (pa s (sc oSB)) 64 = rho'Of p σ
  z : bytesAt s.mem (pa s (sc (oSB + 65))) 1 = [0]
  sa : ∀ k < j, bytesAt s.mem (pa s (sc (oSA8 + 34 * k))) 32 = rhoOf p σ

/-- After the seeds. -/
abbrev K1 (p : Params) (σ s : State) : Prop := K1R p 8 σ s

theorem K1.step {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {s s' : State} (h : K1 p σ s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hx : MX s' = MX s) (hc : k1Chk p ws = true) : K1 p σ s' := by
  simp only [k1Chk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, h3⟩, h4⟩, a⟩ := hc
  have L := h.kc.lay hF hp
  refine ⟨h.kc.step hF hp hP hx h0, by rw [L.keepBytes hP h1]; exact h.hx,
    by rw [L.keepBytes hP h3]; exact h.sb, by rw [L.keepBytes hP h4]; exact h.z, fun k hk => by
    rw [L.keepBytes hP (a k hk)]; exact h.sa k hk⟩

theorem shake31' : BitVec.ofNat 8 31 = Spec.Sha3.shakeSuffix := by decide

theorem hx_eq (p : Params) (σ : State) :
    hxOf p σ = Spec.Sha3.squeezeFrom 136 (Proof.MlKem.padded 136 (BitVec.ofNat 8 31)
      (xiOf σ ++ ([BitVec.ofNat 8 p.k] ++ [BitVec.ofNat 8 p.ℓ]))) 0 128 := by
  rw [hxOf, Proof.MlDsa.KeyGen.integerToBytes_one, Proof.MlDsa.KeyGen.integerToBytes_one, shake31',
    List.append_assoc, ← Proof.MlKem.shake256_eq]; rfl

theorem rho_eq (p : Params) (σ : State) : rhoOf p σ = (hxOf p σ).take 32 := rfl
theorem rho'_eq (p : Params) (σ : State) : rho'Of p σ = ((hxOf p σ).drop 32).take 64 := rfl
theorem kOf_eq (p : Params) (σ : State) : kOf p σ = ((hxOf p σ).drop 96).take 32 := rfl

/-- Two bytes, at `scratch + o` and `scratch + o + 1`. -/
theorem setTwo_ok {p : Params} {rbs : List (Reg × Nat)} {s : State} (L : Lay rbs (kgW p) s) {o a b : Nat} (ha : a < 256) (hb : b < 256)
    (h1 : inB (kgW p) (sc o) 1 = true) (h2 : inB (kgW p) (sc (o + 1)) 1 = true)
    (hk : keepB (rbs ++ kgW p) [(sc (o + 1), 1)] (sc o) 1 = true)
    (hcs : ∀ b ∈ rbs ++ kgW p, b.1 ∈ bases := by exact kgB_bases p) :
    WP isa (.block (setB (sc o) a ++ setB (sc (o + 1)) b)) s fun s' =>
      PPost s s' [(sc o, 1), (sc (o + 1), 1)] ∧ MX s' = MX s ∧
      bytesAt s'.mem (pa s (sc o)) 2 = [BitVec.ofNat 8 a, BitVec.ofNat 8 b] := by
  have hr : Reg.rbx ≠ .rax := by decide
  have hc : ∀ w ∈ [(sc (o + 1), 1)], w.1.1 ∈ calleeSaved := fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact rbx_cs
  refine WP.block_append (WP.mono (setB_okM L (q := sc o) (v := a) hr ha h1)
    fun s₁ ⟨⟨hP₁, hb₁⟩, hx₁⟩ => WP.mono (setB_okM (L.post hP₁.b hcs) (q := sc (o + 1)) (v := b)
      hr hb h2) fun s₂ ⟨⟨hP₂, hb₂⟩, hx₂⟩ => ⟨PPost.app hP₁ hP₂ hc, hx₂.trans hx₁, ?_⟩)
  have L₁ := L.post hP₁.b hcs
  have e1 : pa s₁ (sc o) = pa s (sc o) := hP₁.pa rbx_cs
  have k1 := L₁.keepBytes hP₂.b hk
  rw [hP₂.pa rbx_cs, e1] at k1
  have e : pa s (sc o) + BitVec.ofNat 64 1 = pa s₁ (sc (o + 1)) := by rw [hP₁.pa rbx_cs]; exact off_add _ _ _
  rw [show 2 = 1 + 1 from rfl, Proof.MlKem.bytesAt_add, k1, hb₁, e, hb₂]
  rfl

theorem setKL_ok {p : Params} (hF : PFacts p) {s : State} (L : Lay kgR0 (kgW p) s) {a b : Nat} (ha : a < 256)
    (hb : b < 256) :
    WP isa (.block (setB (sc oKL) a ++ setB (sc (oKL + 1)) b)) s fun s' =>
      PPost s s' [(sc oKL, 1), (sc (oKL + 1), 1)] ∧ MX s' = MX s ∧
      bytesAt s'.mem (pa s (sc oKL)) 2 = [BitVec.ofNat 8 a, BitVec.ofNat 8 b] :=
  setTwo_ok L ha hb (by layd) (by layd) (by layd) (kgB0_bases p)

/-- `ρ` to seed `j` of `oSA8`. -/
theorem copyR_ok {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {j : Nat} (hj : j < 8) {s : State}
    (h : K1R p j σ s) :
    WP isa (copy (sc (oSA8 + 34 * j)) (sc oHX) 32) s fun s' => K1R p (j + 1) σ s' ∧ s'.gpr .r15 = s.gpr .r15 := by
  have hk := hF.k; have hl := hF.l
  have L := h.kc.lay hF hp
  refine WP.mono (copy_okM L (dst := sc (oSA8 + 34 * j)) (src := sc oHX) (n := 32) (by decide) (by layd))
    fun s' ⟨⟨hP, hb⟩, hx⟩ => ⟨⟨h.kc.step hF hp hP.b hx (by layd), by rw [L.keepBytes hP.b (by layd)]; exact h.hx,
      by rw [L.keepBytes hP.b (by layd)]; exact h.sb,
      by rw [L.keepBytes hP.b (by layd)]; exact h.z, fun k hk' => ?_⟩, hP.cs .r15 (by decide)⟩
  rcases (by omega_arith : k < j ∨ k = j) with hk' | rfl
  · rw [L.keepBytes hP.b (by layd)]; exact h.sa k hk'
  · rw [hP.pa rbx_cs, hb, ← Proof.MlKem.bytesAt_take s.mem (pa s (sc oHX)) (show 32 ≤ 128 by decide), h.hx, ← rho_eq]

/-- After `k ‖ ℓ` is written. -/
structure SA (p : Params) (σ s : State) : Prop where
  kc : KC0 p σ s
  r15 : s.gpr .r15 = 1
  kl : bytesAt s.mem (pa s (sc oKL)) 2 = [BitVec.ofNat 8 p.k, BitVec.ofNat 8 p.ℓ]

/-- After `H(ξ ‖ k ‖ ℓ, 128)`: `seed` is no longer needed. -/
structure SH (p : Params) (σ s : State) : Prop where
  kc : KC p σ s
  r15 : s.gpr .r15 = 1
  hx : bytesAt s.mem (pa s (sc oHX)) 128 = hxOf p σ

theorem setKL_taint : ∀ v < 16, ∀ w < 16, (taint.check (X86_64.Taint.ofRegs [.rbx])
    (.block (setB (sc oKL) v ++ setB (sc (oKL + 1)) w)) (.block [])).isSome = true := by decide +kernel

theorem lrel0_rbx {p : Params} {x y : State} (h : LRel kgR0 (kgW p) x y) : ∀ r ∈ [Reg.rbx], x.gpr r = y.gpr r :=
  fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h.2.2.1 (.rbx, scrLen p) (by simp)

theorem kl_ok {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {s : State} (h : KC0 p σ s)
    (h15 : s.gpr .r15 = 1) : WP isa (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ)) s (SA p σ) := by
  have hk := hF.k; have hl := hF.l
  refine WP.mono (setKL_ok hF (h.lay hF hp) (a := p.k) (b := p.ℓ) (by omega_arith) (by omega_arith))
    fun s' ⟨hP, hx, hb⟩ => ⟨h.step hF hp hP.b hx ?_, by rw [hP.cs .r15 (by decide), h15], by rw [hP.pa rbx_cs]; exact hb⟩
  layd

theorem kl_tr {p : Params} (hF : PFacts p) :
    RelCT isa (LRel kgR0 (kgW p)) (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ)) fun _ _ => True := by
  have hk := hF.k; have hl := hF.l
  exact taintRel [.rbx] (fun x y h => lrel0_rbx h) (setKL_taint p.k (by omega_arith) p.ℓ (by omega_arith))

theorem kl_piece {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => KC0 p σ s ∧ s.gpr .r15 = 1) (SA p) (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ)) :=
  ⟨fun _ _ hp h => kl_ok hF hp h.1 h.2, rel_of (kl_tr hF) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc0_lrel hF p₁ p₂ pub h₁.1 h₂.1⟩

theorem hash_piece {P : Prims} (hK : KeccakOk P) {p : Params} (hF : PFacts p) :
    Piece p (SA p) (SH p) (hashC P direct [((.r14, 0), 32), (sc oKL, 2)] 136 0x1f (sc oHX) 128) := by
  refine ⟨fun σ s hp h => WP.mono (hash_okM hK (ps := [((.r14, 0), 32), (sc oKL, 2)]) (rate := 136) (suffix := 31)
    (out := sc oHX) (len := 128) (by layd) (by decide) (h.kc.lay hF hp) (kgB0_bases p)) fun s' ⟨⟨hP, ho⟩, hx⟩ => ?_,
    rel_of (hash_trC hK (kgB0_bases p) (ps := [((.r14, 0), 32), (sc oKL, 2)]) (rate := 136) (suffix := 31)
      (out := sc oHX) (len := 128) (by layd) (by decide)) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc0_lrel hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have hpc : pieces s [((.r14, 0), 32), (sc oKL, 2)] = xiOf σ ++ ([BitVec.ofNat 8 p.k] ++ [BitVec.ofNat 8 p.ℓ]) := by
    simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.kc.xi, h.kl]; rfl
  rw [hpc, ← hx_eq, ← hP.pa rbx_cs] at ho
  exact ⟨(h.kc.step hF hp hP.b hx (by layd)).kc, by rw [hP.cs .r15 (by decide), h.r15], ho⟩

theorem rest_ok {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {s₂ : State} (h : SH p σ s₂) :
    WP isa (.seq (copy (sc oSB) (sc (oHX + 32)) 64) (.seq (.block (setB (sc (oSB + 65)) 0))
      (seqR (fun j => copy (sc (oSA8 + 34 * j)) (sc oHX) 32) 0 8))) s₂ fun s' => K1 p σ s' ∧ s'.gpr .r15 = 1 := by
  have hk := hF.k; have hl := hF.l
  have h₂ := h.kc
  have ho₂ := h.hx
  have L₂ := h₂.lay hF hp
  refine WP.seq (WP.mono (copy_okM L₂ (dst := sc oSB) (src := sc (oHX + 32)) (n := 64) (by decide) (by layd))
    fun s₄ ⟨⟨hP₄, hb₄⟩, hx₄⟩ => ?_)
  have h₄ := h₂.step hF hp hP₄.b hx₄ (by layd)
  have L₄ := h₄.lay hF hp
  have e₄ : ∀ o, pa s₄ (sc o) = pa s₂ (sc o) := fun o => hP₄.pa rbx_cs
  have hsb : bytesAt s₂.mem (pa s₂ (sc (oHX + 32))) 64 = rho'Of p σ := by
    rw [rho'_eq, ← ho₂, Proof.MlKem.bytesAt_slice _ _ (show 32 + 64 ≤ 128 by decide), pa, pa, off_add]
  rw [hsb, ← e₄] at hb₄
  refine WP.seq (WP.mono (WP.mx (noLd_spec (by rfl)) (setB_okL L₄ (p := sc (oSB + 65)) (v := 0) (by decide)
    (by decide) (by layd))) fun s₅ ⟨⟨hP₅, hb₅⟩, hx₅⟩ => ?_)
  have h₅ : K1R p 0 σ s₅ := ⟨h₄.step hF hp hP₅.b hx₅ (by layd),
    by rw [L₄.keepBytes hP₅.b (by layd), L₂.keepBytes hP₄.b (by layd)]; exact ho₂,
    by rw [L₄.keepBytes hP₅.b (by layd)]; exact hb₄, by rw [hP₅.pa rbx_cs]; exact hb₅,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have f₅ : s₅.gpr .r15 = 1 := by
    rw [hP₅.cs .r15 (by decide), hP₄.cs .r15 (by decide), h.r15]
  exact seqR_ok (I := fun j s => K1R p j σ s ∧ s.gpr .r15 = 1) 8 0
    (fun j _ hj s h => WP.mono (copyR_ok hF hp (by omega_arith) h.1) fun s' h' => ⟨h'.1, h'.2.trans h.2⟩) s₅ ⟨h₅, f₅⟩

theorem rest_tr {p : Params} (hF : PFacts p) :
    RelCT isa (Two p) (.seq (copy (sc oSB) (sc (oHX + 32)) 64) (.seq (.block (setB (sc (oSB + 65)) 0))
      (seqR (fun j => copy (sc (oSA8 + 34 * j)) (sc oHX) 32) 0 8))) fun _ _ => True := by
  have hk := hF.k; have hl := hF.l
  refine RelCT.seq (Two.step (taintRel [.rbx] (fun x y h => two_rbx h) (by taint_decide))
    fun x S => WP.mono (copy_okM S.lay (dst := sc oSB) (src := sc (oHX + 32)) (n := 64) (by decide) (by layd))
      fun _ h => ⟨_, h.1.1.b⟩) ?_
  exact taintRel [.rbx] (fun x y h => two_rbx h) (by taint_decide)

theorem seeds_piece {P : Prims} (hK : KeccakOk P) {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => KC0 p σ s ∧ s.gpr .r15 = 1) (fun σ s => K1 p σ s ∧ s.gpr .r15 = 1) (seeds P p) := by
  unfold seeds
  exact (kl_piece hF).seq ((hash_piece hK hF).seq ⟨fun _ _ hp h => rest_ok hF hp h,
    rel_of (rest_tr hF) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩)

end VG.Proof.MlDsa.X86_64.KeyGen
