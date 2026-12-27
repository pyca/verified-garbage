module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoop
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Proof.Weierstrass.Unch

/-!
# Programs of blocks with loops over limbs and products through slots

`FldS.lean`'s programs are straight-line blocks between products whose factors are in registers. Here a block can
also be

* a straight-line block under masks it sets itself in `k6` and `k7` (`kpre`), beside the single-lane masks `k2`–`k5`
  that every block assumes (`kFix`);
* a loop over the eight limbs (`LimbLoop.lean`), which does what its passes written out do;
* a product (or square) whose factors are loaded from slots of the working space, at `r8` and `r9`, and whose result is
  stored to a slot, at `rdx`: the loads and the store are checked as copies, with their addresses rebased to `rdi`.

Blocks may write the scratch registers `rax`, `rcx`, `rdx`, `r8`, `r9`, `r11`, the flags and `k6`, `k7` (`VsL`). What
they compute is what `FldS.lean`'s blocks compute (`BlkL.blk`), so the values of a program are `seqX` of those.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 (LanesK.setK LanesK.ldA LanesK.ldB LanesK.stR)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Weierstrass (Unch)

/-! ## What blocks keep -/

/-- The general registers a block may write. -/
def scr (r : Reg) : Bool := r == .rax || r == .rcx || r == .rdx || r == .r8 || r == .r9 || r == .r11

/-- `s₀` with what blocks may change taken from `s`. -/
def vmL (s₀ s : State) : State :=
  { vm s₀ s with gpr := s.gpr, cf := s.cf, zf := s.zf, sf := s.sf, of := s.of, kreg := s.kreg }

/-- From `s₀` to `s` only the vector registers, the scratch registers, the flags, `k6`, `k7` and the parts `P.zs` of
the working space changed. -/
structure VsL (P : Par) (s₀ s : State) : Prop where
  eq : vmL s₀ s = s
  gpr : ∀ r, scr r = false → s.gpr r = s₀.gpr r
  kreg : ∀ k, k ≠ .k6 → k ≠ .k7 → s.kreg k = s₀.kreg k
  mem : Unch (s₀.gpr .rdi) P.zs s₀.mem s.mem

theorem VsL.rd {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem VsL.wr {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.wr = s₀.wr := by rw [← h.eq]; rfl
theorem VsL.rdi {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.gpr .rdi = s₀.gpr .rdi := h.gpr .rdi rfl

theorem VsL.refl (P : Par) (s : State) : VsL P s s := ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, Unch.refl _ _ _⟩

theorem VsL.trans {P : Par} {s₀ s₁ s₂ : State} (h : VsL P s₀ s₁) (h' : VsL P s₁ s₂) : VsL P s₀ s₂ := by
  refine ⟨?_, fun r hr => (h'.gpr r hr).trans (h.gpr r hr), fun k h6 h7 => (h'.kreg k h6 h7).trans (h.kreg k h6 h7),
    fun x hx => ?_⟩
  · rw [← h'.eq, ← h.eq]; rfl
  · rw [h'.mem x (by rw [h.rdi]; exact hx), h.mem x hx]

theorem Vs.vsL {P : Par} {s₀ s : State} (h : Vs P s₀ s) : VsL P s₀ s := by
  have e := h.eq
  have g : s.gpr = s₀.gpr := h.gpr
  have k : s.kreg = s₀.kreg := by rw [← e]; rfl
  have c : s.cf = s₀.cf := by rw [← e]; rfl
  have z : s.zf = s₀.zf := by rw [← e]; rfl
  have sg : s.sf = s₀.sf := by rw [← e]; rfl
  have o : s.of = s₀.of := by rw [← e]; rfl
  refine ⟨?_, fun r _ => by rw [g], fun _ _ _ => by rw [k], h.mem⟩
  show { vm s₀ s with gpr := s.gpr, cf := s.cf, zf := s.zf, sf := s.sf, of := s.of, kreg := s.kreg } = s
  rw [g, k, c, z, sg, o]
  exact e

/-- A state with other general registers, flags and opmask registers. -/
def Lt (s u : State) : Prop :=
  ∃ g c z sg o kk, u = { s with gpr := g, cf := c, zf := z, sf := sg, of := o, kreg := kk } ∧ g .rdi = s.gpr .rdi

theorem Lt.vsL {P : Par} {s₀ s u : State} (h : VsL P s₀ s) (hl : Lt s u) (hg : ∀ r, scr r = false → u.gpr r = s.gpr r)
    (hk : ∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) : VsL P s₀ u := by
  obtain ⟨g, c, z, sg, o, kk, rfl, _⟩ := hl
  refine h.trans ⟨rfl, hg, hk, ?_⟩
  exact Unch.refl _ _ _

theorem pl_lt {al : Nat} {s u : State} (h : Lt s u) (p k : Nat) : pl al u p k = pl al s p k := by
  obtain ⟨g, c, z, sg, o, kk, rfl, hr⟩ := h
  unfold pl leafP
  cases Nat.blt p 32
  · simp only [Bool.cond_false, T.eval, hr]
  · rfl

theorem HoldsS.lt {m : Nat} [NeZero m] {U al n : Nat} {s u : State} {K : List EntS} {x : Nat → Fin m} (h : HoldsS U al n s K x)
    (hl : Lt s u) : HoldsS U al n u K x := by
  intro i hi
  have H := h i hi
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [pl_lt hl]; exact H.bd j hj
  · rw [← H.val]
    exact congrArg _ (congrArg (numL · n) (funext fun j => pl_lt hl _ _))

theorem ctx_congr {P : Par} {s s' : State} (hc : Ctx P s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem)
    (hg : ∀ b, (b = .rdi ∨ b = P.cb ∨ P.lim b ≠ 0) → s'.gpr b = s.gpr b) : Ctx P s' := by
  have hd := hg .rdi (.inl rfl)
  have hb := hg P.cb (.inr (.inl rfl))
  refine ⟨fun d h => ?_, hc.small, fun b d h1 h2 h3 => ?_, fun b d h1 h2 h3 => ?_, fun d h => ?_, fun d h => ?_,
    fun i h => ?_, hc.cb⟩
  · rw [hwr, hd]; exact hc.win d h
  · rw [hrd, hwr, hg b (.inr (.inr (by omega)))]; exact hc.rd b d h1 h2 h3
  · rw [hg b (.inr (.inr (by omega))), hd]; exact hc.sep b d h1 h2 h3
  · rw [hrd, hwr, hb]; exact hc.crd d h
  · rw [hb, hd]; exact hc.csep d h
  · rw [hm, hb]; exact hc.cst i h

/-- What the parameters must be for blocks that write the scratch registers. -/
structure ParL (P : Par) : Prop where
  cst : 4 ≤ P.cst.length
  cb : scr P.cb = false
  lim : ∀ b, scr b = true → P.lim b = 0

theorem Ctx.vsL {P : Par} (hp : ParL P) {s₀ s : State} (hc : Ctx P s₀) (h : VsL P s₀ s) : Ctx P s := by
  have hc' : Ctx P (vm s₀ s) := hc.vs hp.cst ⟨rfl, h.mem⟩
  refine ctx_congr hc' (by rw [h.rd]; rfl) (by rw [h.wr]; rfl) rfl fun b hb => ?_
  have : scr b = false := by
    rcases hb with rfl | rfl | hb
    · rfl
    · exact hp.cb
    · cases e : scr b
      · rfl
      · exact absurd (hp.lim b e) hb
  exact h.gpr b this

/-! ## Masks -/

/-- The single-lane masks. -/
def kFix : List (KReg × Nat) := [(.k2, 1), (.k3, 2), (.k4, 4), (.k5, 8)]

/-- A block's own masks, in `k6` and `k7` (none where it is 16). -/
def kpre (m6 m7 : Nat) : List Instr :=
  (if m6 < 16 then LanesK.setK .k6 m6 else []) ++ (if m7 < 16 then LanesK.setK .k7 m7 else [])

/-- The masks a block runs under. -/
def kmL (m6 m7 : Nat) : List (KReg × Nat) :=
  (if m7 < 16 then [(.k7, m7)] else []) ++ (if m6 < 16 then [(.k6, m6)] else []) ++ kFix

theorem kmovw_bits : ∀ m < 16, ∀ j < 4,
    (kmovw ((BitVec.ofNat 32 m).setWidth 64)).getLsbD j = m.testBit j := by decide

theorem setK_ok (k : KReg) {m : Nat} (s : State) {Q : State → Prop}
    (h : Q ((s.setReg .rax ((BitVec.ofNat 32 m).setWidth 64)).setK k (kmovw ((BitVec.ofNat 32 m).setWidth 64)))) :
    WP isa (.block (LanesK.setK k m)) s Q :=
  WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil h⟩⟩

theorem Lt.refl (s : State) : Lt s s := ⟨s.gpr, s.cf, s.zf, s.sf, s.of, s.kreg, rfl, rfl⟩

theorem Lt.trans {s u v : State} (h : Lt s u) (h' : Lt u v) : Lt s v := by
  obtain ⟨g, c, z, sg, o, kk, rfl, hr⟩ := h
  obtain ⟨g', c', z', sg', o', kk', rfl, hr'⟩ := h'
  exact ⟨g', c', z', sg', o', kk', rfl, hr'.trans hr⟩

/-- Setting one mask. -/
theorem setK_step {k : KReg} {m : Nat} (hk0 : k ≠ .k0) (hm : m < 16) {l : List (KReg × Nat)} {s : State} (hl : KOk l s)
    {Q : State → Prop}
    (h : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k', k' ≠ k → u.kreg k' = s.kreg k') →
      KOk ((k, m) :: l) u → Q u) :
    WP isa (.block (LanesK.setK k m)) s Q := by
  refine setK_ok k s (h _ ⟨_, s.cf, s.zf, s.sf, s.of, _, rfl, ?_⟩ (fun r hr => ?_) (fun k' hk' => ?_) fun k' m' e => ?_)
  · simp only [State.setReg, show Reg.rdi ≠ Reg.rax by decide, ↓reduceIte]
  · simp only [State.setK, State.setReg, hr, ↓reduceIte]
  · simp only [State.setK, State.setReg, hk', ↓reduceIte]
  · simp only [kmOf] at e
    by_cases e' : k = k'
    · subst e'
      simp only [↓reduceIte, Option.some.injEq] at e
      subst e
      refine ⟨hk0, fun j hj => ?_⟩
      simp only [State.setK, State.setReg, ↓reduceIte]
      exact kmovw_bits _ hm j hj
    · simp only [e', ↓reduceIte] at e
      obtain ⟨a, b⟩ := hl k' m' e
      refine ⟨a, fun j hj => ?_⟩
      simp only [State.setK, State.setReg, Ne.symm e', ↓reduceIte]
      exact b j hj

/-- After `kpre`, the block's masks hold, and only `rax`, `k6` and `k7` changed. -/
theorem kpre_ok {m6 m7 : Nat} {s : State} (hk : KOk kFix s) {Q : State → Prop}
    (h : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) →
      KOk (kmL m6 m7) u → Q u) :
    WP isa (.block (kpre m6 m7)) s Q := by
  unfold kpre
  rw [WP.block_append_iff]
  have step7 : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) →
      KOk ((if m6 < 16 then [(.k6, m6)] else []) ++ kFix) u →
      WP isa (.block (if m7 < 16 then LanesK.setK .k7 m7 else [])) u Q := by
    intro u hu hg hkk hl
    by_cases h7 : m7 < 16
    · simp only [h7, ↓reduceIte]
      exact setK_step (by decide) h7 hl fun v hv hg' hk' hl' =>
        h v (hu.trans hv) (fun r hr => (hg' r hr).trans (hg r hr)) (fun k a b => (hk' k b).trans (hkk k a b))
          (by simp only [kmL, h7, ↓reduceIte, List.singleton_append]; exact hl')
    · simp only [h7, ↓reduceIte]
      exact WP.block_nil (h u hu hg hkk (by simp only [kmL, h7, ↓reduceIte, List.nil_append]; exact hl))
  by_cases h6 : m6 < 16
  · simp only [h6, ↓reduceIte]
    exact setK_step (by decide) h6 hk fun v hv hg hk' hl => step7 v hv hg (fun k a _ => hk' k a)
      (by simp only [h6, ↓reduceIte, List.singleton_append]; exact hl)
  · simp only [h6, ↓reduceIte]
    exact WP.block_nil (step7 s (Lt.refl s) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (by simp only [h6, ↓reduceIte, List.nil_append]; exact hk))

theorem KOk.vsL {P : Par} {s₀ s : State} (hk : KOk kFix s₀) (h : VsL P s₀ s) : KOk kFix s := by
  intro k m e
  have h6 : k ≠ .k6 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
  have h7 : k ≠ .k7 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
  rw [h.kreg k h6 h7]; exact hk k m e

/-! ## Copies -/

/-- Copies: element `i` to place `(f i).1`, lane `(f i).2`, for `i < len`. -/
def cpOuts (f : Nat → Nat × Nat) (len : Nat) : List Out := (List.range len).map fun i => ⟨(f i).1, (f i).2, [⟨i, 1, false⟩]⟩

theorem ofNat_one_mul {m : Nat} [NeZero m] (y : Fin m) : Fin.ofNat m 1 * y = y := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_ofNat]
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    subst this; have := y.isLt; omega
  · rw [Nat.one_mod_eq_one.2 (by omega), Nat.one_mul, Nat.mod_eq_of_lt y.isLt]

theorem cpOuts_val {m : Nat} [NeZero m] (x : Nat → Fin m) (f : Nat → Nat × Nat) {len i : Nat} (hi : i < len) :
    outX x (cpOuts f len) i = x i := by
  unfold outX cpOuts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, evF, Bool.cond_false, ofNat_one_mul, Fin.zero_add]

theorem cpOuts_length (f : Nat → Nat × Nat) (len : Nat) : (cpOuts f len).length = len := by
  simp only [cpOuts, List.length_map, List.length_range]

theorem outKS_length (K : List EntS) (o : List Out) : (outKS K o).length = o.length := List.length_map _

/-- Copies do not change the elements' values. -/
theorem HoldsS.cp {m : Nat} [NeZero m] {U al n : Nat} {s : State} {K : List EntS} {x : Nat → Fin m} {f : Nat → Nat × Nat}
    {len : Nat} (h : HoldsS U al n s (outKS K (cpOuts f len)) (outX x (cpOuts f len))) :
    HoldsS U al n s (outKS K (cpOuts f len)) x :=
  h.congr fun i hi => by
    rw [outKS_length, cpOuts_length] at hi
    exact cpOuts_val x f hi

/-- A product's factors into place 0 (and 8), the other elements where they are. -/
def ldOuts (c : Nat) (K : List EntS) : List Out :=
  cpOuts (fun i => if i < c then (if i < 4 then 0 else 8, i % 4) else ((K.getD i .zero).b, (K.getD i .zero).k)) (max c K.length)

/-- A product's result into place `p`, the other elements where they are. -/
def stOuts (p : Nat) (K : List EntS) : List Out :=
  cpOuts (fun i => if i < 4 then (p, i) else ((K.getD i .zero).b, (K.getD i .zero).k)) K.length

/-! ## Blocks -/

/-- Blocks: straight-line under masks, loops over limbs, products through slots (`sq`: a square; the factors at bytes
`a` and `b`, or in registers where `a` is 0; the result to byte `o`, or left in registers where it is 0). -/
inductive BlkL where
  | lin (o : List Out) (m6 m7 : Nat) (is : List Instr)
  | loop (o : List Out) (m6 m7 : Nat) (body : List Instr)
  | prod (sq : Bool) (a b o : Nat)

/-- Pointers to the working space. -/
def leaL : List (Reg × Nat) → List Instr := List.map fun p => .lea p.1 (at_ .rdi p.2)

def prodLeas (sq : Bool) (a b o : Nat) : List (Reg × Nat) :=
  (if a = 0 then [] else [(.r8, a)]) ++ (if a = 0 ∨ sq = true then [] else [(.r9, b)]) ++ (if o = 0 then [] else [(.rdx, o)])

/-- The code of a product through slots, with the calls inlined. -/
def prodC (sq ml : List Instr) (s : Bool) (a b o : Nat) : Prog isa :=
  if a = 0 ∧ o = 0 then .block (if s then sq else ml) else
    .seq (.block (leaL (prodLeas s a b o)))
      (.seq (.block (if a = 0 then [] else LanesK.ldA ++ (if s then [] else LanesK.ldB)))
        (.seq (.block (if s then sq else ml)) (.block (if o = 0 then [] else LanesK.stR))))

def BlkL.prog (sq ml : List Instr) : BlkL → Prog isa
  | .lin _ m6 m7 is => .block (kpre m6 m7 ++ is)
  | .loop _ m6 m7 body => .seq (.block (kpre m6 m7 ++ [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 8)])) (limbLoop body)
  | .prod s a b o => prodC sq ml s a b o

/-- The number of factors. -/
def cOf (s : Bool) : Nat := if s then 4 else 8

/-- The loads, rebased. -/
def ldR (s : Bool) (a b : Nat) : List Instr :=
  LanesK.ldA.map (rbI (a : Int)) ++ (if s then [] else LanesK.ldB.map (rbI (b : Int)))

/-- The elements after a product's loads. -/
def prodK1 (s : Bool) (a : Nat) (K : List EntS) : List EntS := if a = 0 then K else outKS K (ldOuts (cOf s) K)

/-- The elements after a product. -/
def prodK2 (s : Bool) (a : Nat) (K : List EntS) : List EntS := one4S ++ (prodK1 s a K).drop (cOf s)

def BlkL.ents (K : List EntS) : BlkL → List EntS
  | .lin o .. | .loop o .. => outKS K o
  | .prod s a _ o => if o = 0 then prodK2 s a K else outKS (prodK2 s a K) (stOuts (o / 32 + 32) (prodK2 s a K))

/-- What a block computes, as `FldS.lean`'s blocks. -/
def BlkL.blk : BlkL → Blk
  | .lin o .. | .loop o .. => .lin o []
  | .prod true .. => .sqr
  | .prod false .. => .mul

/-- The checks of a block. -/
def BlkL.Ok (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : BlkL → Prop
  | .lin o m6 m7 is => linChkSK P (kmL m6 m7) n X K o is = some ()
  | .loop o m6 m7 body => body.all (safeI .r11) = true ∧ linChkSK P (kmL m6 m7) n X K o (unroll body) = some ()
  | .prod s a b o => (a ≠ 0 → linChkS P n X K (ldOuts (cOf s) K) (ldR s a b) = some ()) ∧
      ArgsS P.al n 8 (if s then Ys else Y) Yl zs (cOf s) (prodK1 s a K) ∧
      (o ≠ 0 → linChkS P n X (prodK2 s a K) (stOuts (o / 32 + 32) (prodK2 s a K)) (LanesK.stR.map (rbI (o : Int))) = some ())

theorem ldA_safe : LanesK.ldA.all (safeI .r8) = true := by decide
theorem ldB_safe : LanesK.ldB.all (safeI .r9) = true := by decide
theorem stR_safe : LanesK.stR.all (safeI .rdx) = true := by decide

theorem setWidth_eight : (8 : BitVec 32).setWidth 64 = BitVec.ofNat 64 8 := by decide

theorem ea_atL (s : State) (d : Nat) : s.ea (at_ .rdi d) = s.gpr .rdi + BitVec.ofInt 64 (d : Int) := rfl

theorem leaL_ok : ∀ (l : List (Reg × Nat)), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 ≠ .rdi) → ∀ (s : State),
    WP isa (.block (leaL l)) s fun u => Lt s u ∧ u.kreg = s.kreg ∧ (∀ r, (∀ p ∈ l, p.1 ≠ r) → u.gpr r = s.gpr r) ∧
      ∀ p ∈ l, u.gpr p.1 = s.gpr .rdi + BitVec.ofInt 64 (p.2 : Int)
  | [], _, _, s => WP.block_nil ⟨Lt.refl s, rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | (r, d) :: l, hn, hr, s => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hr0 : r ≠ .rdi := hr (r, d) List.mem_cons_self
    refine WP.block_cons_iff.2 ⟨s.setReg r (s.ea (at_ .rdi d)), rfl, WP.mono (leaL_ok l hn.2
      (fun p hp => hr p (List.mem_cons_of_mem _ hp)) _) fun u ⟨hl, hk, hg, hpp⟩ => ?_⟩
    have e1 : (s.setReg r (s.ea (at_ .rdi d))).gpr .rdi = s.gpr .rdi := by
      simp only [State.setReg, Ne.symm hr0, ↓reduceIte]
    refine ⟨Lt.trans (s := s) ⟨_, s.cf, s.zf, s.sf, s.of, s.kreg, rfl, e1⟩ hl, hk, fun r' hr' => ?_, fun p hp => ?_⟩
    · rw [hg r' fun p hp => hr' p (List.mem_cons_of_mem _ hp)]
      simp only [State.setReg, Ne.symm (hr' (r, d) List.mem_cons_self), ↓reduceIte]
    · rcases List.mem_cons.1 hp with rfl | hq
      · rw [hg r fun q hq e => hn.1 (e ▸ List.mem_map_of_mem hq)]
        simp only [State.setReg, ↓reduceIte, ea_atL]
      · rw [hpp p hq, e1]

theorem prodLeas_nodup (s : Bool) (a b o : Nat) : ((prodLeas s a b o).map Prod.fst).Nodup := by
  unfold prodLeas
  split <;> split <;> split <;>
    simp only [List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil] <;> decide

theorem prodLeas_rdi (s : Bool) (a b o : Nat) : ∀ p ∈ prodLeas s a b o, p.1 ≠ .rdi := by
  intro p hp
  unfold prodLeas at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp <;> (split at hp <;> simp only [List.not_mem_nil, List.mem_singleton] at hp) <;>
    (rw [hp]; intro h; cases h)

theorem prodLeas_scr (s : Bool) (a b o : Nat) : ∀ p ∈ prodLeas s a b o, scr p.1 = true := by
  intro p hp
  unfold prodLeas at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp <;> (split at hp <;> simp only [List.not_mem_nil, List.mem_singleton] at hp) <;>
    (rw [hp]; rfl)

/-- Elements at place 0 moved to place `p` (where a product's result was stored). -/
def renK (p : Nat) (K : List EntS) : List EntS := K.map fun e => { e with b := if e.b = 0 then p else e.b }

/-- Outputs to places 0 and 8 (a product's factors) moved to places `A` and `B` (the slots the product loads). -/
def renO (A B : Nat) (o : List Out) : List Out :=
  o.map fun e => { e with b := if e.b = 0 then A else if e.b = 8 then B else e.b }

theorem WP.seq_assoc {a b c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq (.seq a b) c) s Q) :
    WP isa (.seq a (.seq b c)) s Q := by
  rw [WP.seq_iff, WP.seq_iff] at h
  rw [WP.seq_iff]
  exact WP.mono h fun _ h => WP.seq_iff.2 h

/-! ## Programs -/

/-- Blocks one after the other. -/
def seqCL (sq ml : List Instr) : List BlkL → Prog isa
  | [] => .block []
  | [b] => b.prog sq ml
  | b :: l => .seq (b.prog sq ml) (seqCL sq ml l)

def seqKL (K : List EntS) : List BlkL → List EntS
  | [] => K
  | b :: l => seqKL (b.ents K) l

def SeqOkL (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : List BlkL → Prop
  | [] => True
  | b :: l => b.Ok P n Ys Y Yl X zs K ∧ SeqOkL P n Ys Y Yl X zs (b.ents K) l

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure RunL (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List BlkL)
    (K' : List EntS) : Prop where
  ok : SeqOkL P n Ys Y Yl X zs K l
  le : LeKS (seqKL K l) K'

/-! ### Deciding them, the elements known evaluated after every step -/

/-- The copies of the elements `K`, which are elements `i`, `i + 1`, …, where they are. -/
noncomputable def cpR {β : Type} (K : List EntS) : Nat → (List Out → β) → β :=
  List.rec (motive := fun _ => Nat → (List Out → β) → β) (fun _ c => c [])
    (fun e _ ih i c => natF i fun i => ih (Nat.succ i) fun o => c (⟨e.b, e.k, [⟨i, 1, false⟩]⟩ :: o)) K

theorem cpR_eq {β : Type} : ∀ (K : List EntS) (i : Nat) (c : List Out → β),
    cpR K i c = c ((List.range K.length).map fun j => ⟨(K.getD j .zero).b, (K.getD j .zero).k, [⟨i + j, 1, false⟩]⟩)
  | [], _, _ => rfl
  | e :: K, i, c => by
    show natF i (fun i => cpR K (Nat.succ i) fun o => c (⟨e.b, e.k, [⟨i, 1, false⟩]⟩ :: o)) = _
    rw [natF_eq, cpR_eq K, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (fun l => c (_ :: l)) (List.map_congr_left fun j _ => ?_)
    show (⟨(K.getD j .zero).b, (K.getD j .zero).k, [⟨Nat.succ i + j, 1, false⟩]⟩ : Out) = ⟨(K.getD j .zero).b, (K.getD j .zero).k, [⟨i + (j + 1), 1, false⟩]⟩
    rw [Nat.succ_add]; rfl

/-- The first `c` elements to the places and lanes `g`, the others where they are. -/
def mvOuts (g : Nat → Nat × Nat) (c : Nat) (K : List EntS) : List Out :=
  cpOuts (fun i => if i < c then g i else ((K.getD i .zero).b, (K.getD i .zero).k)) (max c K.length)

/-- `k` of `mvOuts g c K`, without counting to each element. -/
noncomputable def mvF {β : Type} (g : Nat → Nat × Nat) (c : Nat) (K : List EntS) (k : List Out → β) : β :=
  bif Nat.ble c K.length then cpR (K.drop c) c fun o => k (cpOuts g c ++ o) else k (mvOuts g c K)

theorem mvF_eq {β : Type} {g : Nat → Nat × Nat} {c : Nat} {K : List EntS} {k : List Out → β} : mvF g c K k = k (mvOuts g c K) := by
  unfold mvF
  cases h : Nat.ble c K.length with
  | false => rfl
  | true =>
    have h := Nat.ble_eq.mp h
    rw [Bool.cond_true, cpR_eq]
    refine congrArg k ?_
    unfold mvOuts cpOuts
    rw [Nat.max_eq_right h]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < c
    · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hi), List.getElem?_map, List.getElem?_map, List.getElem?_range hi,
        List.getElem?_range (Nat.lt_of_lt_of_le hi h), Option.map_some, Option.map_some]
      simp only [hi, ite_true]
    · have hi := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; exact hi), List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_map, List.length_drop]
      by_cases hl : i < K.length
      · rw [List.getElem?_range (by omega), List.getElem?_range hl, Option.map_some, Option.map_some]
        simp only [Nat.not_lt.mpr hi, ite_false, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hi]
      · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

/-- `k` of the elements `K` after `is`, which moves the first `c` to the places `g`, if its checks hold; of `K` if `z` is 0. -/
noncomputable def mvK (P : Par) (n X z : Nat) (g : Nat → Nat × Nat) (c : Nat) (is : List Instr) (K : List EntS) (k : List EntS → Bool) : Bool :=
  bif Nat.beq z 0 then k K else mvF g c K fun o => Option.rec false (fun _ => outF K o k) (linChkS P n X K o is)

theorem mvK_iff {P : Par} {n X z : Nat} {g : Nat → Nat × Nat} {c : Nat} {is : List Instr} {K : List EntS} {k : List EntS → Bool} :
    mvK P n X z g c is K k = true ↔
      (z ≠ 0 → linChkS P n X K (mvOuts g c K) is = some ()) ∧ k (if z = 0 then K else outKS K (mvOuts g c K)) = true := by
  unfold mvK
  by_cases h : z = 0
  · rw [Nat.beq_eq.mpr h, ite_eq_left h]
    exact ⟨fun h' => ⟨fun h'' => absurd h h'', h'⟩, fun h => h.2⟩
  · rw [show Nat.beq z 0 = false from Bool.eq_false_iff.mpr fun e => h (Nat.beq_eq.mp e), ite_eq_right h, Bool.cond_false, mvF_eq, outF_eq]
    cases linChkS P n X K (mvOuts g c K) is with
    | none => exact ⟨fun h => (nomatch h), fun h' => (nomatch h'.1 h)⟩
    | some _ => exact ⟨fun h => ⟨fun _ => rfl, h⟩, fun h => h.2⟩

/-- The checks of a product through slots, of the elements `K` (its factors `c`, the second from place `y`; `ok` the check of its
arguments), and of what `k` checks of the elements it gives, the results `one` first. -/
noncomputable def prodF (P : Par) (n X c y : Nat) (one : List EntS) (ok : List EntS → Bool) (a o : Nat) (ld st : List Instr) (K : List EntS)
    (k : List EntS → Bool) : Bool :=
  mvK P n X a (fun i => (if i < 4 then 0 else y, i % 4)) c ld K fun K₁ => bif ok K₁ then
    forceK (one ++ K₁.drop c) fun K₂ => mvK P n X o (fun i => (Nat.add (Nat.div o 32) 32, i)) 4 st K₂ k else false

theorem stOuts_eq {K one R : List EntS} (h : K = one ++ R) (h4 : one.length = 4) (o : Nat) :
    mvOuts (fun i => (Nat.add (Nat.div o 32) 32, i)) 4 K = stOuts (o / 32 + 32) K := by
  unfold mvOuts stOuts
  rw [Nat.max_eq_right (by rw [h, List.length_append]; omega)]
  rfl

theorem prodF_iff {P : Par} {n X c y : Nat} {one : List EntS} {ok : List EntS → Bool} {a o : Nat} {ld st : List Instr} {K K₁ : List EntS}
    {k : List EntS → Bool} (h4 : one.length = 4)
    (hK₁ : K₁ = if a = 0 then K else outKS K (mvOuts (fun i => (if i < 4 then 0 else y, i % 4)) c K)) :
    prodF P n X c y one ok a o ld st K k = true ↔
      ((a ≠ 0 → linChkS P n X K (mvOuts (fun i => (if i < 4 then 0 else y, i % 4)) c K) ld = some ()) ∧ ok K₁ = true ∧
        (o ≠ 0 → linChkS P n X (one ++ K₁.drop c) (stOuts (o / 32 + 32) (one ++ K₁.drop c)) st = some ())) ∧
        k (if o = 0 then one ++ K₁.drop c else outKS (one ++ K₁.drop c) (stOuts (o / 32 + 32) (one ++ K₁.drop c))) = true := by
  unfold prodF
  rw [mvK_iff, ← hK₁]
  cases ok K₁ with
  | false => exact ⟨fun h => (nomatch h.2), fun h => (nomatch h.1.2.1)⟩
  | true =>
    rw [Bool.cond_true, forceK_eq, mvK_iff, stOuts_eq rfl h4]
    exact ⟨fun h => ⟨⟨h.1, rfl, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.2, h.2⟩⟩

/-- Whether the checks of a block of the elements `K` hold, and `k` of those after it. -/
noncomputable def BlkL.okF (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (b : BlkL)
    (k : List EntS → Bool) : Bool :=
  BlkL.rec (fun o m6 m7 is => Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) n X K o is))
    (fun o m6 m7 body => bif body.all (safeI .r11) then
      Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) n X K o (unroll body)) else false)
    (fun s a b o => prodF P n X (cOf s) 8 one4S (fun K => decide (ArgsS P.al n 8 (if s then Ys else Y) Yl zs (cOf s) K)) a o (ldR s a b)
      (LanesK.stR.map (rbI (o : Int))) K k) b

theorem okF_lin {β : Type} {a : Option Unit} {b : β} {k : β → Bool} :
    (Option.rec false (fun _ => k b) a : Bool) = true ↔ a = some () ∧ k b = true := by
  cases a with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | some _ => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

theorem BlkL.okF_iff {P : Par} {n : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS} {k : List EntS → Bool} :
    ∀ {b : BlkL}, b.okF P n Ys Y Yl X zs K k = true ↔ b.Ok P n Ys Y Yl X zs K ∧ k (b.ents K) = true
  | .lin o m6 m7 is => by
    show (Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) n X K o is) : Bool) = true ↔ _
    rw [outF_eq]; exact okF_lin
  | .loop o m6 m7 body => by
    show (bif body.all (safeI .r11) then
      (Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) n X K o (unroll body)) : Bool) else false) = true ↔ _
    rw [outF_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := bif_true h
      exact ⟨⟨h₁, (okF_lin.1 h₂).1⟩, (okF_lin.1 h₂).2⟩
    · rw [h.1.1]; exact okF_lin.2 ⟨h.1.2, h.2⟩
  | .prod s a b o => (prodF_iff rfl rfl).trans (and_congr_left' (and_congr_right' (and_congr_left' decide_eq_true_iff)))

/-- The checks of a program. The kernel would otherwise evaluate the elements after a block from all the blocks before it, whenever
it looks at one. -/
noncomputable def runB (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K' : List EntS) (l : List BlkL) :
    List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) (fun K => decide (LeKS K K')) (fun b _ ih K => b.okF P n Ys Y Yl X zs K ih) l

theorem runB_iff {P : Par} {n : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)} {K' : List EntS} : ∀ {l : List BlkL} {K : List EntS},
    runB P n Ys Y Yl X zs K' l K = true ↔ RunL P n Ys Y Yl X zs K l K'
  | [], _ => ⟨fun h => ⟨trivial, of_decide_eq_true h⟩, fun h => decide_eq_true h.le⟩
  | _ :: l, _ => (BlkL.okF_iff (k := runB P n Ys Y Yl X zs K' l)).trans
    ⟨fun h => ⟨⟨h.1, (runB_iff.1 h.2).ok⟩, (runB_iff.1 h.2).le⟩, fun h => ⟨h.ok.1, runB_iff.2 ⟨h.ok.2, h.le⟩⟩⟩

noncomputable instance (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List BlkL)
    (K' : List EntS) : Decidable (RunL P n Ys Y Yl X zs K l K') :=
  decidable_of_iff (runB P n Ys Y Yl X zs K' l K = true) runB_iff

section
variable {m : Nat} [NeZero m] {U : Nat} {P : Par} {n : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)}
  {sq ml : List Instr}

/-- A product's loads. -/
theorem ld_ok (hX : X * U < 2 ^ 63) (hal : P.al < 32) {s : Bool} {a b : Nat} {s₁ : State} (hc : Ctx P s₁) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₁ K x)
    (hk : a ≠ 0 → linChkS P n X K (ldOuts (cOf s) K) (ldR s a b) = some ())
    (h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int))
    (h9 : a ≠ 0 → s = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int)) :
    WP isa (.block (if a = 0 then [] else LanesK.ldA ++ (if s then [] else LanesK.ldB))) s₁ fun t =>
      Vs P s₁ t ∧ Kp s₁ t ∧ HoldsS U P.al n t (prodK1 s a K) x := by
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte, prodK1]
    exact WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hH⟩
  simp only [ha, ↓reduceIte, prodK1]
  have hw := lin_okS hX hal hc hH (hk ha)
  have post : ∀ t, ((∃ σ, SRel P σ s₁ t) ∧ HoldsS U P.al n t (outKS K (ldOuts (cOf s) K)) (outX x (ldOuts (cOf s) K))) →
      Kp s₁ t → Vs P s₁ t ∧ Kp s₁ t ∧ HoldsS U P.al n t (outKS K (ldOuts (cOf s) K)) x :=
    fun t ⟨⟨_, r⟩, H⟩ hp => ⟨r.vs hc.small, hp, HoldsS.cp H⟩
  cases s
  · simp only [ldR, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [WP.block_append_iff] at hw ⊢
    refine WP.mono (block_rb_kp ldA_safe (h8 ha) hw) fun t ⟨hw', hp⟩ => ?_
    refine WP.mono (block_rb_kp ldB_safe (by rw [hp.1]; exact h9 ha rfl) hw') fun t' ⟨hq, hp'⟩ =>
      post t' hq (hp.trans hp')
  · simp only [ldR, ↓reduceIte, List.append_nil] at hw ⊢
    exact WP.mono (block_rb_kp ldA_safe (h8 ha) hw) fun t ⟨hq, hp⟩ => post t hq hp

/-- A product's store. -/
theorem stL_ok (hX : X * U < 2 ^ 63) (hal : P.al < 32) {o : Nat} {s₂ : State} (hc : Ctx P s₂) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₂ K x)
    (hk : o ≠ 0 → linChkS P n X K (stOuts (o / 32 + 32) K) (LanesK.stR.map (rbI (o : Int))) = some ())
    (hd : o ≠ 0 → s₂.gpr .rdx = s₂.gpr .rdi + BitVec.ofInt 64 (o : Int)) :
    WP isa (.block (if o = 0 then [] else LanesK.stR)) s₂ fun t =>
      Vs P s₂ t ∧ Kp s₂ t ∧ HoldsS U P.al n t (if o = 0 then K else outKS K (stOuts (o / 32 + 32) K)) x := by
  by_cases ho : o = 0
  · simp only [ho, ↓reduceIte]
    exact WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hH⟩
  simp only [ho, ↓reduceIte]
  exact WP.mono (block_rb_kp stR_safe (hd ho) (lin_okS hX hal hc hH (hk ho))) fun t ⟨⟨⟨_, r⟩, H⟩, hp⟩ =>
    ⟨r.vs hc.small, hp, HoldsS.cp H⟩

/-- A product's core. -/
theorem core_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {sb : Bool} {a b o : Nat} {t : State} (hc : Ctx P t) {K : List EntS}
    {x : Nat → Fin m} (hA : ArgsS P.al n 8 (if sb then Ys else Y) Yl zs (cOf sb) (prodK1 sb a K))
    (hH : HoldsS U P.al n t (prodK1 sb a K) x) :
    WP isa (.block (if sb then sq else ml)) t fun u =>
      Vs P t u ∧ HoldsS U P.al n u (prodK2 sb a K) ((BlkL.prod sb a b o).blk.val x) := by
  cases sb
  · exact h.mul_ok hc hA hH
  · exact h.sqr_ok hc hA hH

variable (hp : ParL P) (hX : X * U < 2 ^ 63) (hal : P.al < 32)
include hp hX hal

/-- A product through slots. -/
theorem prodL_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x) {sb : Bool} {a b o : Nat} (hb : (BlkL.prod sb a b o).Ok P n Ys Y Yl X zs K) :
    WP isa (prodC sq ml sb a b o) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧
      HoldsS U P.al n t ((BlkL.prod sb a b o).ents K) ((BlkL.prod sb a b o).blk.val x) := by
  obtain ⟨hld, hA, hst⟩ := hb
  by_cases hz : a = 0 ∧ o = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp only [prodC, and_self, ↓reduceIte]
    refine WP.mono (core_ok (b := b) (o := 0) (x := x) h hc hA (by simp only [prodK1, ↓reduceIte]; exact hH)) fun t ⟨v, H⟩ => ?_
    have V := v.vsL
    exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, by simp only [BlkL.ents, ↓reduceIte]; exact H⟩
  simp only [prodC, hz, ↓reduceIte]
  refine WP.seq (WP.mono (leaL_ok _ (prodLeas_nodup sb a b o) (prodLeas_rdi sb a b o) s₀) fun s₁ ⟨hl, hk, hg, hpl⟩ => ?_)
  have v₁ : VsL P s₀ s₁ := Lt.vsL (VsL.refl _ _) hl
    (fun r hr => hg r fun p hq e => by have := prodLeas_scr sb a b o p hq; rw [e, hr] at this; cases this)
    (fun k _ _ => by rw [hk])
  have c₁ := Ctx.vsL hp hc v₁
  have mem : ∀ {p : Reg × Nat}, p ∈ prodLeas sb a b o → s₁.gpr p.1 = s₁.gpr .rdi + BitVec.ofInt 64 (p.2 : Int) :=
    fun hq => by rw [hpl _ hq, v₁.rdi]
  have h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int) := fun ha =>
    mem (p := (.r8, a)) (by simp only [prodLeas, ha, ↓reduceIte, List.mem_append, List.mem_singleton, true_or])
  have h9 : a ≠ 0 → sb = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int) := fun ha hs =>
    mem (p := (.r9, b)) (by simp only [prodLeas, ha, hs, ↓reduceIte, List.mem_append, List.mem_singleton, true_or, or_true,
      or_false, Bool.false_eq_true])
  have hd : o ≠ 0 → s₁.gpr .rdx = s₁.gpr .rdi + BitVec.ofInt 64 (o : Int) := fun ho =>
    mem (p := (.rdx, o)) (by simp only [prodLeas, ho, ↓reduceIte, List.mem_append, List.mem_singleton, or_true])
  refine WP.seq (WP.mono (ld_ok hX hal c₁ (hH.lt hl) hld h8 h9) fun t ⟨vt, kt, Ht⟩ => ?_)
  have ct := c₁.vs hp.cst vt
  refine WP.seq (WP.mono (core_ok (b := b) (o := o) (x := x) h ct hA Ht) fun t₂ ⟨v₂, H₂⟩ => ?_)
  have c₂ := ct.vs hp.cst v₂
  have hd' : o ≠ 0 → t₂.gpr .rdx = t₂.gpr .rdi + BitVec.ofInt 64 (o : Int) := fun ho => by
    rw [v₂.gpr, kt.1]; exact hd ho
  refine WP.mono (stL_ok hX hal c₂ H₂ hst hd') fun t₃ ⟨v₃, _, H₃⟩ => ?_
  have V := v₁.trans (vt.trans (v₂.trans v₃)).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H₃⟩

/-- A straight-line block under its masks. -/
theorem linL_ok {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS} {x : Nat → Fin m}
    (hH : HoldsS U P.al n s₀ K x) {o : List Out} {m6 m7 : Nat} {is : List Instr} (hb : linChkSK P (kmL m6 m7) n X K o is = some ()) :
    WP isa (.block (kpre m6 m7 ++ is)) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsS U P.al n t (outKS K o) (outX x o) := by
  rw [WP.block_append_iff]
  refine kpre_ok hk₀ fun u hl hg hk hku => ?_
  have v₁ : VsL P s₀ u := Lt.vsL (VsL.refl _ _) hl (fun r hr => hg r (by rintro rfl; cases hr)) hk
  have c₁ := Ctx.vsL hp hc v₁
  refine WP.mono (lin_okSK hX hal c₁ hku (hH.lt hl) hb) fun t ⟨⟨_, r⟩, H⟩ => ?_
  have V := v₁.trans (r.vs c₁.small).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H⟩

/-- A loop over limbs. -/
theorem loopL_ok {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS} {x : Nat → Fin m}
    (hH : HoldsS U P.al n s₀ K x) {o : List Out} {m6 m7 : Nat} {body : List Instr} (hs : body.all (safeI .r11) = true)
    (hb : linChkSK P (kmL m6 m7) n X K o (unroll body) = some ()) :
    WP isa (.seq (.block (kpre m6 m7 ++ ([.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 8)] : List Instr))) (limbLoop body)) s₀ fun t =>
      VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsS U P.al n t (outKS K o) (outX x o) := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine kpre_ok hk₀ fun u hl hg hk hku => ?_
  have v₁ : VsL P s₀ u := Lt.vsL (VsL.refl _ _) hl (fun r hr => hg r (by rintro rfl; cases hr)) hk
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  show WP isa (limbLoop body) ((u.setReg .r11 (u.ea (at_ .rdi 0))).setReg32 .rcx 8) _
  generalize hu₂ : (u.setReg .r11 (u.ea (at_ .rdi 0))).setReg32 .rcx 8 = u₂
  have g : ∀ r, r ≠ .r11 → r ≠ .rcx → u₂.gpr r = u.gpr r := fun r h1 h2 => by
    rw [← hu₂]; simp only [State.setReg32, State.setReg, h1, h2, ↓reduceIte]
  have hl₂ : Lt u u₂ := ⟨u₂.gpr, u.cf, u.zf, u.sf, u.of, u.kreg, by rw [← hu₂]; rfl, g .rdi (by decide) (by decide)⟩
  have h11 : u₂.gpr .r11 = u₂.gpr .rdi := by
    rw [g .rdi (by decide) (by decide), ← hu₂]
    simp only [State.setReg32, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, ↓reduceIte, ea_atL, Int.natCast_zero,
      BitVec.ofInt_ofNat, BitVec.add_zero]
  have hcx : u₂.gpr .rcx = BitVec.ofNat 64 8 := by
    rw [← hu₂]; simp only [State.setReg32, State.setReg, ↓reduceIte]; exact setWidth_eight
  have v₂ : VsL P s₀ u₂ := Lt.vsL v₁ hl₂ (fun r hr => g r (by rintro rfl; cases hr) (by rintro rfl; cases hr))
    (fun _ _ _ => by rw [← hu₂]; rfl)
  have c₂ := Ctx.vsL hp hc v₂
  have hk₂ : KOk (kmL m6 m7) u₂ := by rw [← hu₂]; exact hku
  refine WP.mono (limbLoop_ok hs h11 hcx (lin_okSK hX hal c₂ hk₂ ((hH.lt hl).lt hl₂) hb))
    fun v ⟨t, ⟨⟨_, r⟩, Ht⟩, hgt, g', c, z, sg, of, hv, g11, gcx, gr⟩ => ?_
  have vt := (r.vs c₂.small).vsL
  have hl₃ : Lt t v := ⟨g', c, z, sg, of, t.kreg, hv, (gr .rdi (by decide) (by decide)).trans (congrFun hgt .rdi).symm⟩
  have V : VsL P s₀ v := Lt.vsL (v₂.trans vt) hl₃
    (fun r hr => by rw [hv]; exact (gr r (by rintro rfl; cases hr) (by rintro rfl; cases hr)).trans (congrFun hgt r).symm)
    (fun _ _ _ => by rw [hv]; rfl)
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, Ht.lt hl₃⟩

/-- A block. -/
theorem blkL_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x) {b : BlkL} (hb : b.Ok P n Ys Y Yl X zs K) :
    WP isa (b.prog sq ml) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsS U P.al n t (b.ents K) (b.blk.val x) :=
  match b, hb with
  | .lin .., hb => linL_ok hp hX hal hc hk₀ hH hb
  | .loop .., hb => loopL_ok hp hX hal hc hk₀ hH hb.1 hb.2
  | .prod .., hb => prodL_ok hp hX hal h hc hk₀ hH hb

theorem seq_okL (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) : ∀ (l : List BlkL) {s₀ : State}, Ctx P s₀ → KOk kFix s₀ →
    ∀ {K : List EntS} {x : Nat → Fin m}, HoldsS U P.al n s₀ K x → SeqOkL P n Ys Y Yl X zs K l →
    WP isa (seqCL sq ml l) s₀ fun s => VsL P s₀ s ∧ Ctx P s ∧ KOk kFix s ∧ HoldsS U P.al n s (seqKL K l) (seqX x (l.map BlkL.blk))
  | [], _, hc, hk, _, _, hH, _ => WP.block_nil ⟨VsL.refl _ _, hc, hk, hH⟩
  | [_], _, hc, hk, _, _, hH, hl => blkL_ok hp hX hal h hc hk hH hl.1
  | _ :: b :: l, _, hc, hk, _, _, hH, hl => WP.seq (WP.mono (blkL_ok hp hX hal h hc hk hH hl.1) fun _ ⟨v, c, k, H⟩ =>
      WP.mono (seq_okL h (b :: l) c k H hl.2) fun _ ⟨v', c', k', H'⟩ => ⟨v.trans v', c', k', H'⟩)

/-- What blocks do to the field elements. -/
theorem run_okL (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {l : List BlkL} {K K' : List EntS}
    (r : RunL P n Ys Y Yl X zs K l K') {s₀ : State} (hc : Ctx P s₀) (hk : KOk kFix s₀) {x y : Nat → Fin m}
    (hH : HoldsS U P.al n s₀ K x) (hy : ∀ i < K'.length, seqX x (l.map BlkL.blk) i = y i) :
    WP isa (seqCL sq ml l) s₀ fun s => VsL P s₀ s ∧ Ctx P s ∧ KOk kFix s ∧ HoldsS U P.al n s K' y :=
  WP.mono (seq_okL hp hX hal h l hc hk hH r.ok) fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, holds_leS H r.le hy⟩

end

end VG.Proof.Fe48.X86_64
