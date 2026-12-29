module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldMv
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoopN
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Lit

/-!
# Programs of blocks with loops over limbs and products through slots

`FldS.lean`'s programs are straight-line blocks between products whose factors are in registers. Here a block can
also be

* a straight-line block under masks it sets itself in `k6` and `k7` (`kpre`), beside the single-lane masks `k2`–`k5`
  that every block assumes (`kFix`);
* a loop over the eight limbs (`loop_okW`), of which one pass is checked;
* a product (or square) whose factors are loaded from slots of the working space, at `r8` and `r9`, and whose result is
  stored to a slot, at `rdx`: `FldMv.lean` has what the loads and the store do.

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

theorem cpOuts_length (f : Nat → Nat × Nat) (len : Nat) : (cpOuts f len).length = len := by
  simp only [cpOuts, List.length_map, List.length_range]

theorem outKS_length (K : List EntS) (o : List Out) : (outKS K o).length = o.length := List.length_map _

/-- A limb that a run's check finds right. -/
theorem limb_r64 {P : Par} {K : List EntS} {o : Out} {j : Nat} {s₀ s : State} {σ : VSym} {t : SymRun.Tree T} (hal : P.al < 32)
    (hw : P.win < 2 ^ 62) (hs : SRel P σ s₀ s) (h2 : SymRun.Tree.Holds 5 t σ.reg) (a1 : o.k < 4) (a3 : ∀ t ∈ o.l, (K.getD t.i .zero).k < 4)
    (c : limbOk P (entsS K) t σ.st o j = true) :
    R64 ((leafP P.al (o.b + j)).eval s o.k) (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
  have ng := negL_ok P.al s₀ (K := entsS K) j (l := o.l) fun t ht => by rw [entsS_getD]; exact a3 t ht
  simp only [entsS_getD, EntS.ent] at ng
  have fin {f : LF} {u : BitVec 64} (hu : R64 u (ev (valP P.al s₀) f)) (hf : allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l)) = true) :
      R64 u (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
    have := allM_ok (v := valP P.al s₀) hf
    rw [ev_add] at this
    refine r64_dvd hu (dvd_eq (Int.dvd_sub (show (2 ^ 64 : Int) ∣ _ from this) ng) (by omega))
  unfold limbOk at c
  cases hb : Nat.blt (Nat.add o.b j) 32 with
  | true =>
    have hb' := Nat.blt_eq.mp hb
    rw [place_ok (p := o.b + j) hs hw hal a1 (Or.inl hb'), show Nat.blt (o.b + j) 32 = true from hb]
    rw [hb] at c
    have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l))) (t.get (o.b + j) fun v => linT P.al v o.k) : Bool) = true := c
    rw [SymRun.Tree.get_eq 5 h2 (k := o.b + j) hb'] at c
    cases hf : linT P.al (σ.reg (o.b + j)) o.k with
    | none => rw [hf] at c; cases c
    | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
  | false =>
    rw [hb] at c
    cases hw' : Nat.ble (Nat.add (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32))) 32) P.win with
    | false => rw [hw'] at c; cases c
    | true =>
      rw [place_ok (p := o.b + j) hs hw hal a1 (Or.inr (Nat.ble_eq.mp hw')), show Nat.blt (o.b + j) 32 = false from hb]
      rw [hw'] at c
      have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l)))
          (linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k) : Bool) = true := c
      cases hf : linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k with
      | none => rw [hf] at c; cases c
      | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c

/-! ## Loops over limbs

A pass of a loop over limbs does to limb `j` what the first does to the first limb, `32 j` bytes on, so only the first is run: a loop
gives an element where its first pass gives the element's first limb, if no pass writes what a later one reads or an earlier one gave. -/

/-- The symbolic run's stores, as the places they are to. -/
noncomputable def plcs (st : List (Nat × T)) : List Nat := st.map fun e => Nat.add (Nat.div e.1 32) 32

/-- An element's place is apart from those of the other limbs of the stores to `W`. -/
noncomputable def apE (n : Nat) (W : List Nat) (b : Nat) : Bool := W.all fun w => Nat.beq w b || (Nat.ble (Nat.add b n) w || Nat.ble (Nat.add w n) b)
noncomputable def apL (n : Nat) (W : List Nat) (b : Nat) : Bool :=
  Nat.ble 32 b && Nat.ble b (2 ^ 30) && apE n W b
noncomputable def apB (n : Nat) (W : List Nat) (b : Nat) : Bool :=
  Nat.ble 32 b && Nat.ble b (2 ^ 30) && W.all fun w => Nat.ble (Nat.add w n) b || Nat.ble (Nat.add b n) w

/-- The part of the working space a pass sees. -/
def parP (P : Par) (n : Nat) : Par := parV (P.win - 32 * (n - 1)) P.al [(0, P.win)]

/-- The check of an element the loop makes, of its first limb. -/
noncomputable def outP (P : Par) (n X : Nat) (K : List EntS) (W : List Nat) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) : Bool :=
  bif Nat.blt o.k 4 then bif Nat.ble 32 o.b then bif Nat.ble o.b (2 ^ 30) then
    bif leI (evHS K o.l) X then bif leI (evLS K o.l) X then bif inK (entsS K) o.l then
    bif apE n W o.b then bif o.l.all (fun t => apL n W (K.getD t.i .zero).b) then
      limbOk P (entsS K) t st o 0 else false else false else false else false else false else false else false else false

/-- The check of an element left where it was. -/
noncomputable def cpP (n : Nat) (W : List Nat) (o : Out) (e : EntS) : Bool :=
  EntS.rec (fun b k _ _ => Nat.beq b o.b && Nat.beq k o.k && Nat.blt k 4 && apB n W b) e

/-- The checks of the elements the loop makes, `S` the elements of `K` from `cur` on, as `chkR`'s: `f`, but for one
left where it was. -/
noncomputable def chkP (n : Nat) (W : List Nat) (f : Out → Bool) (K : List EntS) (outs : List Out) :
    Nat → List EntS → Bool :=
  List.rec (motive := fun _ => Nat → List EntS → Bool) (fun _ _ => true) (fun o _ ih cur S =>
    cpI o.l (bif f o then ih cur S else false) fun i =>
      walkS K cur S i false fun e S' => bif bif cpP n W o e then true else f o then ih i S' else false) outs

/-- `k` of the list `l` evaluated. -/
noncomputable def natsF {β : Type} (l : List Nat) (k : List Nat → β) : β :=
  List.rec (motive := fun _ => (List Nat → β) → β) (fun k => k []) (fun a _ ih k => natF a fun a => ih fun l => k (a :: l)) l k

theorem natsF_eq {β : Type} : ∀ {l : List Nat} {k : List Nat → β}, natsF l k = k l
  | [], _ => rfl
  | a :: l, k => by
    show natF a (fun a => natsF l fun l => k (a :: l)) = _
    rw [natF_eq, natsF_eq]

/-- The check of a loop over `n` limbs. -/
noncomputable def loopChk (P : Par) (km : List (KReg × Nat)) (n X : Nat) (K : List EntS) (outs : List Out) (body : List Instr) : Option Unit :=
  VSym.runKK (parP P n) km (body.map (rbI 0)) fun t st =>
    bif Nat.ble (32 * n) P.win && st.all fun e => P.zs.any fun z => Nat.ble z.1 e.1 && Nat.ble (Nat.add e.1 (32 * n)) (Nat.add z.1 z.2) then
      natsF (plcs st) fun W => bif chkP n W (outP (parP P n) n X K W t st) K outs 0 K then some () else none
    else none

/-- What the check finds of an element: it is one left where it was, or `f` holds of it. -/
theorem chkP_ok {n : Nat} {W : List Nat} {f : Out → Bool} {K : List EntS} :
    ∀ (outs : List Out) (cur : Nat) (S : List EntS), S = K.drop cur → chkP n W f K outs cur S = true →
      ∀ o ∈ outs, f o = true ∨ ∃ i, i < K.length ∧ o.l = [⟨i, 1, false⟩] ∧ cpP n W o (K.getD i .zero) = true := by
  intro outs
  induction outs with
  | nil => exact fun _ _ _ _ _ h => absurd h List.not_mem_nil
  | cons o outs ih =>
    intro cur S hS h o' ho
    have h : cpI o.l (bif f o then chkP n W f K outs cur S else false) (fun i =>
      walkS K cur S i false fun e S' =>
        bif bif cpP n W o e then true else f o then chkP n W f K outs i S' else false) = true := h
    rcases cpI_cases o.l (bif f o then chkP n W f K outs cur S else false) (fun i =>
      walkS K cur S i false fun e S' =>
        bif bif cpP n W o e then true else f o then chkP n W f K outs i S' else false) with e | ⟨i, hl, e⟩
    · rw [e] at h
      obtain ⟨h1, h2⟩ := bif_true h
      rcases List.mem_cons.1 ho with rfl | ho
      · exact .inl h1
      · exact ih cur S hS h2 o' ho
    · rw [e, walkS_eq hS] at h
      obtain ⟨hi, h⟩ := bif_true h
      obtain ⟨h1, h2⟩ := bif_true h
      rcases List.mem_cons.1 ho with rfl | ho
      · cases hc : cpP n W o' (K.getD i .zero) with
        | true => exact .inr ⟨i, Nat.blt_eq.mp hi, hl, hc⟩
        | false => rw [hc] at h1; exact .inl h1
      · exact ih i _ rfl h2 o' ho

theorem evI_congr {f g : Nat → Int} : ∀ {l : List Tm}, (∀ t ∈ l, f t.i = g t.i) → evI f l = evI g l
  | [], _ => rfl
  | t :: l, h => by
    unfold evI
    rw [h t List.mem_cons_self, evI_congr fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- What the check of an element's first limb says. -/
theorem outP_ok {P : Par} {n X : Nat} {K : List EntS} {W : List Nat} {t : SymRun.Tree T} {st : List (Nat × T)} {o : Out}
    (h : outP P n X K W t st o = true) :
    o.k < 4 ∧ 32 ≤ o.b ∧ o.b ≤ 2 ^ 30 ∧ evHS K o.l ≤ X ∧ evLS K o.l ≤ X ∧ (∀ t ∈ o.l, t.i < K.length ∧ (K.getD t.i .zero).k < 4) ∧
      (∀ w ∈ W, w = o.b ∨ o.b + n ≤ w ∨ w + n ≤ o.b) ∧ (∀ t ∈ o.l, apL n W (K.getD t.i .zero).b = true) ∧ limbOk P (entsS K) t st o 0 = true := by
  obtain ⟨a1, h⟩ := bif_true h
  obtain ⟨a2, h⟩ := bif_true h
  obtain ⟨a3, h⟩ := bif_true h
  obtain ⟨a4, h⟩ := bif_true h
  obtain ⟨a5, h⟩ := bif_true h
  obtain ⟨a6, h⟩ := bif_true h
  obtain ⟨a7, h⟩ := bif_true h
  obtain ⟨a8, h⟩ := bif_true h
  refine ⟨Nat.blt_eq.mp a1, Nat.ble_eq.mp a2, Nat.ble_eq.mp a3, leI_ok a4, leI_ok a5, fun t ht => ?_, fun w hw => ?_, List.all_eq_true.1 a8, h⟩
  · have := inK_ok a6 t ht
    rwa [entsS_length, entsS_getD] at this
  · have := List.all_eq_true.1 a7 w hw
    rwa [Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at this

theorem apL_ok {n : Nat} {W : List Nat} {b : Nat} (h : apL n W b = true) :
    32 ≤ b ∧ b ≤ 2 ^ 30 ∧ ∀ w ∈ W, w = b ∨ b + n ≤ w ∨ w + n ≤ b := by
  simp only [apL, apE, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The parts of the working space that the passes write. -/
abbrev zsL (n : Nat) (st : List (Nat × T)) : List (Nat × Nat) := st.map fun e => (e.1, 32 * n)

/-- What a loop's check says of its first pass's symbolic run `σ`. -/
structure LoopC (P : Par) (km : List (KReg × Nat)) (n X : Nat) (K : List EntS) (outs : List Out) (body : List Instr) (σ : VSym)
    (t : SymRun.Tree T) : Prop where
  run : VSym.init.runK' (parP P n) km (body.map (rbI 0)) = some σ
  reg : SymRun.Tree.Holds 5 t σ.reg
  win : 32 * n ≤ P.win
  zs : ∀ e ∈ σ.st, ∃ z ∈ P.zs, z.1 ≤ e.1 ∧ e.1 + 32 * n ≤ z.1 + z.2
  out : ∀ o ∈ outs, outP (parP P n) n X K (plcs σ.st) t σ.st o = true ∨
    ∃ i, i < K.length ∧ o.l = [⟨i, 1, false⟩] ∧ cpP n (plcs σ.st) o (K.getD i .zero) = true

theorem loopChk_ok {P : Par} {km : List (KReg × Nat)} {n X : Nat} {K : List EntS} {outs : List Out} {body : List Instr}
    (e : loopChk P km n X K outs body = some ()) : ∃ σ t, LoopC P km n X K outs body σ t := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runKK_ok e
  cases h : (Nat.ble (32 * n) P.win && σ.st.all fun e => P.zs.any fun z => Nat.ble z.1 e.1 && Nat.ble (Nat.add e.1 (32 * n)) (Nat.add z.1 z.2)) with
  | false => rw [h] at h3; cases h3
  | true =>
    rw [h, Bool.cond_true, natsF_eq] at h3
    rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
    refine ⟨σ, t, h1, h2, h.1, fun e he => ?_, chkP_ok outs 0 K rfl (ite_unit h3)⟩
    obtain ⟨z, hz, h⟩ := List.any_eq_true.1 (h.2 e he)
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    exact ⟨z, hz, h⟩

/-- What holds from `s₀` after the passes of the limbs `D`, in any order: the elements that the loop makes have these limbs, and what it
reads has its other ones. -/
structure LoopI (P : Par) (km : List (KReg × Nat)) (n X : Nat) (K : List EntS) (σ : VSym) (t : SymRun.Tree T) (s₀ : State) (D : Nat → Prop)
    (u : State) : Prop where
  vs : VsL { P with zs := zsL n σ.st } s₀ u
  ks : KOk km u
  al : (∃ i, D i) → ∀ e ∈ σ.st, e.1 % 32 = P.al
  out : ∀ o, outP (parP P n) n X K (plcs σ.st) t σ.st o = true → ∀ i < n, D i →
    pl P.al u (o.b + i) o.k = evI (fun q => pl P.al s₀ ((K.getD q .zero).b + i) (K.getD q .zero).k) o.l
  src : ∀ b, apL n (plcs σ.st) b = true → ∀ k < 4, ∀ i < n, ¬D i → pl P.al u (b + i) k = pl P.al s₀ (b + i) k

section
variable {m : Nat} [NeZero m] {P : Par} {km : List (KReg × Nat)} {U : Nat → Nat} {n X : Nat} {K : List EntS} {x : Nat → Fin m} {outs : List Out}
  {body : List Instr} {s₀ : State} {σ : VSym} {t : SymRun.Tree T}

theorem LoopI.start (hk : KOk km s₀) : LoopI P km n X K σ t s₀ (fun _ => False) s₀ :=
  ⟨VsL.refl _ _, hk, fun ⟨_, h⟩ => h.elim, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ => rfl⟩

theorem LoopI.congr {D D' : Nat → Prop} {u : State} (h : LoopI P km n X K σ t s₀ D u) (e : ∀ i, D i ↔ D' i) : LoopI P km n X K σ t s₀ D' u :=
  (funext fun i => propext (e i) : D = D') ▸ h

theorem LoopC.toP (hC : LoopC P km n X K outs body σ t) {s u : State} (h : VsL { P with zs := zsL n σ.st } s u) : VsL P s u :=
  ⟨h.eq, h.gpr, h.kreg, Unch.cover h.mem fun w hw => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact hC.zs e he⟩

/-- The limbs of an element the loop makes. -/
theorem outP_lim (hX : ∀ j < n, X * U j < 2 ^ 63) (hH : HoldsW U P.al n s₀ K x) {W : List Nat} {st : List (Nat × T)} {o : Out}
    (ho : outP (parP P n) n X K W t st o = true) {j : Nat} (hj : j < n) {v : Int}
    (hv : v = evI (fun q => pl P.al s₀ ((K.getD q .zero).b + j) (K.getD q .zero).k) o.l) :
    -(evLS K o.l * U j) ≤ v ∧ v ≤ evHS K o.l * U j ∧ -2 ^ 63 ≤ v ∧ v < 2 ^ 63 := by
  subst hv
  obtain ⟨_, _, _, a4, a5, a6, _⟩ := outP_ok ho
  have b := evIS_bound (K := K) (g := fun q => pl P.al s₀ ((K.getD q .zero).b + j) (K.getD q .zero).k) (l := o.l) (U j) fun t ht => (hH t.i (a6 t ht).1).bd j hj
  have l := Int.mul_le_mul_of_nonneg_right a4 (Int.natCast_nonneg (U j))
  have l' := Int.mul_le_mul_of_nonneg_right a5 (Int.natCast_nonneg (U j))
  have hX' : ((X * U j : Nat) : Int) < 2 ^ 63 := by exact_mod_cast hX j hj
  rw [Int.natCast_mul] at hX'
  exact ⟨b.1, b.2, by omega, by omega⟩

/-- The pass of limb `j`, whose code `is` is the first's from `32 j` bytes on, through `b`. -/
theorem LoopI.step (hC : LoopC P km n X K outs body σ t) (hn' : n < 2 ^ 32) (hp : ParL P) (hX : ∀ j < n, X * U j < 2 ^ 63) (hal : P.al < 32) (hc : Ctx P s₀)
    (hH : HoldsW U P.al n s₀ K x) {D : Nat → Prop} {u : State} (h : LoopI P km n X K σ t s₀ D u) {j : Nat} (hj : j < n) (hD : ¬D j)
    {b : Reg} {is : List Instr} {δ : Int} (hs : is.all (safeI b) = true) (he : is.map (rbI δ) = body.map (rbI 0))
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 (32 * j) + BitVec.ofInt 64 δ) :
    WP isa (.block is) u fun v => Kp u v ∧ LoopI P km n X K σ t s₀ (fun i => D i ∨ i = j) v := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := h
  have small := hc.small
  have hwin := hC.win
  have hW : ∀ e ∈ σ.st, e.1 / 32 + 32 ∈ plcs σ.st := fun e he => List.mem_map_of_mem (f := fun e => Nat.add (Nat.div e.1 32) 32) he
  have hcu := Ctx.vsL hp hc (hC.toP v1)
  have hr := hC.run
  rw [← he] at hr
  refine WP.mono (pass_okD hs (parV_ctx hcu (d := 32 * j) (win := P.win - 32 * (n - 1)) (by omega)) v2 hb (by omega) hr) fun v ⟨kp, hq, hv⟩ => ⟨kp, ?_⟩
  have hv := hv P
  have hsm : (parP P n).win < 2 ^ 62 := by show P.win - 32 * (n - 1) < _; omega
  have hal' : ∀ e ∈ σ.st, e.1 % 32 = P.al := fun e he => (hq.al e he).1
  have kr : v.kreg = u.kreg := by rw [← hv.eq]; rfl
  have keep : ∀ p, 32 ≤ p → p ≤ 2 ^ 40 → (∀ w ∈ plcs σ.st, p ≠ w + j) → ∀ k < 4, pl P.al v p k = pl P.al u p k := by
    intro p hp1 hp2 hw k hk'
    refine pl_keep (by rw [kp.1]) hv.mem hp1 hk' (by omega) fun z hz' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz'
    have := hw _ (hW e he)
    have := hal' e he
    show _ ≤ 32 * j + e.1 ∨ 32 * j + e.1 + 32 ≤ _
    omega
  refine ⟨v1.trans (Vs.vsL (P := { P with zs := zsL n σ.st }) ⟨hv.eq, Unch.cover hv.mem fun w hw => ?_⟩), fun k m' h => by rw [kr]; exact v2 k m' h,
    fun _ => hal', fun o ho i hi hd => ?_, fun b hb k hk' i hi hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, List.mem_map_of_mem he, by show e.1 ≤ 32 * j + e.1 ∧ 32 * j + e.1 + 32 ≤ e.1 + 32 * n; omega⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := outP_ok ho
    by_cases hij : i = j
    · subst hij
      have r := limb_r64 (P := parP P n) hal hsm hq hC.reg a1 (fun t ht => (a6 t ht).2) a9
      have ec : evI (fun q => pl P.al (mvS u (32 * i)) ((K.getD q .zero).b + 0) (K.getD q .zero).k) o.l =
          evI (fun q => pl P.al s₀ ((K.getD q .zero).b + i) (K.getD q .zero).k) o.l :=
        evI_congr fun t ht => by
          have h := a8 t ht
          rw [Nat.add_zero, pl_mv u (apL_ok h).1 (al := P.al) (q := i) (by omega)]
          exact v5 _ h _ (a6 t ht).2 i hj hD
      have r : R64 ((leafP P.al (o.b + 0)).eval (mvS v (32 * i)) o.k) _ := ec ▸ r
      obtain ⟨_, _, l3, l4⟩ := outP_lim hX hH ho hj rfl
      rw [← pl_mv v a2 (al' := P.al) (d := 32 * i) (by omega)]
      exact r.int l3 l4
    · rw [keep (o.b + i) (by omega) (by omega) (fun w hw => by have := a7 w hw; omega) o.k a1]
      exact v4 o ho i hi (hd.resolve_right hij)
  · obtain ⟨h1, h2, h3⟩ := apL_ok hb
    rw [keep (b + i) (by omega) (by omega) (fun w hw => by have := h3 w hw; have : i ≠ j := fun h => hd (.inr h); omega) k hk']
    exact v5 b hb k hk' i hi fun h => hd (.inl h)

/-- What the passes of all limbs leave. -/
theorem LoopI.fin (hC : LoopC P km n X K outs body σ t) (hn : 0 < n) (hal : P.al < 32) (hX : ∀ j < n, X * U j < 2 ^ 63) (hc : Ctx P s₀)
    (hH : HoldsW U P.al n s₀ K x) {D : Nat → Prop} (hD : ∀ i < n, D i) {v : State} (h : LoopI P km n X K σ t s₀ D v) :
    VsL P s₀ v ∧ HoldsW U P.al n v (outKS K outs) (outX x outs) := by
  obtain ⟨v1, _, v3, v4, _⟩ := h
  have small := hc.small
  have hwin := hC.win
  have hW : ∀ e ∈ σ.st, e.1 / 32 + 32 ∈ plcs σ.st := fun e he => List.mem_map_of_mem (f := fun e => Nat.add (Nat.div e.1 32) 32) he
  refine ⟨hC.toP v1, ?_⟩
  have v3 := v3 ⟨0, hD 0 hn⟩
  have h5 : ∀ o ∈ outs, HdW U P.al n v ⟨o.b, o.k, evHS K o.l, evLS K o.l⟩ (evF x o.l) := by
    intro o ho
    rcases hC.out o ho with h | ⟨i, hi, hl, h⟩
    · obtain ⟨_, _, _, _, _, a6, _⟩ := outP_ok h
      refine ⟨fun j hj => ?_, ?_⟩
      · have l := outP_lim hX hH h hj (v4 o h j hj (hD j hj)); exact ⟨l.1, l.2.1⟩
      · show ofI m (sumL (wds n) (fun j => pl P.al v (o.b + j) o.k) (List.range n)) = _
        rw [sumL_congr fun j hj => v4 o h j (List.mem_range.1 hj) (hD j (List.mem_range.1 hj)), sumL_evI, evF_ofI]
        exact evF_congr fun t ht => (hH t.i (a6 t ht).1).val
    · have h : (Nat.beq (K.getD i .zero).b o.b && Nat.beq (K.getD i .zero).k o.k && Nat.blt (K.getD i .zero).k 4 &&
        apB n (plcs σ.st) (K.getD i .zero).b) = true := h
      simp only [apB, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨hb, hk'⟩, h4⟩, ⟨hb1, hb2⟩, hap⟩ := h
      have H := hH i hi
      have eq : ∀ j < n, pl P.al v (o.b + j) o.k = pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k := by
        intro j hj
        rw [← hb, ← hk']
        refine pl_keep v1.rdi v1.mem (by omega) h4 (by omega) fun z hz' => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz'
        have := hap _ (hW e he)
        have := v3 e he
        simp only [Nat.add_eq] at *
        omega
      have eF : evF x o.l = x i := by
        rw [hl]
        show 0 + Fin.ofNat m 1 * x i = x i
        rw [ofNat_one_mul, Fin.zero_add]
      rw [eF, hl, show evHS K [⟨i, 1, false⟩] = (K.getD i .zero).hi by show 0 + ((1 : Nat) : Int) * (K.getD i .zero).hi = _; omega,
        show evLS K [⟨i, 1, false⟩] = (K.getD i .zero).lo by show 0 + ((1 : Nat) : Int) * (K.getD i .zero).lo = _; omega]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [eq j hj]; exact H.bd j hj
      · rw [← H.val]
        exact congrArg _ (sumL_congr fun j hj => eq j (List.mem_range.1 hj))
  intro i hi
  simp only [outKS, List.length_map] at hi
  have e1 : (outKS K outs).getD i .zero = ⟨outs[i].b, outs[i].k, evHS K outs[i].l, evLS K outs[i].l⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [outKS, List.length_map]; exact hi)]
    simp only [outKS, List.getElem_map, Option.getD_some]
  have e2 : outX x outs i = evF x outs[i].l := by
    unfold outX; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact h5 _ (List.getElem_mem hi)

/-- What a loop over `n` limbs does to the field elements known. -/
theorem loop_okW (hp : ParL P) (hn : 0 < n) (hn' : n < 2 ^ 32) (hX : ∀ j < n, X * U j < 2 ^ 63) (hal : P.al < 32)
    (hc : Ctx P s₀) (hk : KOk km s₀) (hH : HoldsW U P.al n s₀ K x) (hs : body.all (safeI .r11) = true) (h11 : s₀.gpr .r11 = s₀.gpr .rdi)
    (hcx : s₀.gpr .rcx = BitVec.ofNat 64 n) (e : loopChk P km n X K outs body = some ()) :
    WP isa (limbLoop body) s₀ fun v => VsL P s₀ v ∧ HoldsW U P.al n v (outKS K outs) (outX x outs) := by
  obtain ⟨σ, t, hC⟩ := loopChk_ok e
  have fin := limbLoop_inv (N := n) hn hn' (body := body) (s := s₀) (fun j => LoopI P km n X K σ t s₀ (· < j))
    ((LoopI.start hk).congr fun i => by simp only [Nat.not_lt_zero]) h11 hcx
    (fun j u h => h.vs.rdi) (fun j v g' c z sg o hg h => ?_) (fun j hj u h hb => ?_)
  · exact WP.mono fin fun v h => h.fin hC hn hal hX hc hH fun _ h => h
  · obtain ⟨v1, v2, v3, v4, v5⟩ := h
    have hl : Lt v (withGpr v g' c z sg o) := ⟨g', c, z, sg, o, v.kreg, rfl, hg .rdi (by decide) (by decide)⟩
    exact ⟨Lt.vsL v1 hl (fun r hr => hg r (by rintro rfl; cases hr) (by rintro rfl; cases hr)) (fun _ _ _ => rfl), v2, v3,
      fun o ho i hi hd => (pl_lt hl _ _).trans (v4 o ho i hi hd), fun b hb k hk' i hi hd => (pl_lt hl _ _).trans (v5 b hb k hk' i hi hd)⟩
  · exact WP.mono (h.step hC hn' hp hX hal hc hH hj (Nat.lt_irrefl j) hs rfl (hb.trans (BitVec.add_zero _).symm)) fun v ⟨kp, h⟩ =>
      ⟨kp, h.congr fun i => Nat.lt_succ_iff_lt_or_eq.symm⟩

end

/-! ## Blocks -/

/-- Copies of four lanes: `(b, q)` moves the elements `q`, …, `q + 3` to the lanes of place `b`. -/
def idO4 (l : List (Nat × Nat)) : List Out :=
  l.flatMap fun p => (List.range 4).map fun j => ⟨p.1, j, [⟨p.2 + j, 1, false⟩]⟩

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

def BlkL.ents (K : List EntS) : BlkL → List EntS
  | .lin o .. | .loop o .. => outKS K o
  | .prod s _ _ o => prodE 1 s o K

/-- What a block computes, as `FldS.lean`'s blocks. -/
def BlkL.blk : BlkL → Blk
  | .lin o .. | .loop o .. => .lin o []
  | .prod true .. => .sqr
  | .prod false .. => .mul

/-- The checks of a block. -/
def BlkL.Ok (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : BlkL → Prop
  | .lin o m6 m7 is => linChkSK P (kmL m6 m7) n X K o is = some ()
  | .loop o m6 m7 body => n = 8 ∧ body.all (safeI .r11) = true ∧ loopChk P (kmL m6 m7) n X K o body = some ()
  | .prod s a b o => n = 8 ∧ prodF P n 8 (if s then Ys else Y) (if s then Ys else Y) Yl 1 zs s a b o K (fun _ => true) = true

theorem ldA_safe : LanesK.ldA.all (safeI .r8) = true := by decide
theorem ldB_safe : LanesK.ldB.all (safeI .r9) = true := by decide
theorem stR_safe : LanesK.stR.all (safeI .rdx) = true := by decide

theorem ldA_chk : ldChk 0 8 LanesK.ldA = some () := by decide +kernel
theorem ldB_chk : ldChk 8 8 LanesK.ldB = some () := by decide +kernel
theorem stR_chk : stChk 8 LanesK.stR = some () := by decide +kernel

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

/-- Whether the checks of a block of the elements `K` hold, and `k` of those after it. -/
noncomputable def BlkL.okF (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (b : BlkL)
    (k : List EntS → Bool) : Bool :=
  BlkL.rec (fun o m6 m7 is => Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) n X K o is))
    (fun o m6 m7 body => bif Nat.beq n 8 && body.all (safeI .r11) then
      Option.rec false (fun _ => outF K o k) (loopChk P (kmL m6 m7) n X K o body) else false)
    (fun s a b o => bif Nat.beq n 8 then prodF P n 8 (if s then Ys else Y) (if s then Ys else Y) Yl 1 zs s a b o K k else false) b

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
    show (bif Nat.beq n 8 && body.all (safeI .r11) then
      (Option.rec false (fun _ => outF K o k) (loopChk P (kmL m6 m7) n X K o body) : Bool) else false) = true ↔ _
    rw [outF_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := bif_true h
      rw [Bool.and_eq_true, Nat.beq_eq] at h₁
      exact ⟨⟨h₁.1, h₁.2, (okF_lin.1 h₂).1⟩, (okF_lin.1 h₂).2⟩
    · rw [Nat.beq_eq.mpr h.1.1, h.1.2.1]; exact okF_lin.2 ⟨h.1.2.2, h.2⟩
  | .prod s a b o => by
    show (bif Nat.beq n 8 then prodF P n 8 _ _ Yl 1 zs s a b o K k else false) = true ↔ _
    rw [prodF_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := bif_true h
      rw [Bool.and_eq_true] at h₂
      exact ⟨⟨Nat.beq_eq.mp h₁, h₂.1⟩, h₂.2⟩
    · rw [Nat.beq_eq.mpr h.1.1, h.1.2]; exact h.2

/-- The checks of a program. The kernel would otherwise evaluate the elements after a block from all the blocks before it, whenever
it looks at one. -/
noncomputable def runB (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K' : List EntS) (l : List BlkL) :
    List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) (fun K => decide (LeKS K K')) (fun b _ ih K => b.okF P n Ys Y Yl X zs K ih) l

kernel_fn runB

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

/-- A product's core. -/
theorem core_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {sb : Bool} {a b o : Nat} {t : State} (hc : Ctx P t) {K : List EntS}
    {x : Nat → Fin m} (hA : ProdOk P n 8 (if sb then Ys else Y) (if sb then Ys else Y) Yl zs sb a b o K)
    (hH : HoldsS U P.al n t (ldK 8 sb K) x) :
    WP isa (.block (if sb then sq else ml)) t fun u =>
      Vs P t u ∧ HoldsS U P.al n u (fourW 0 1 ++ K.drop (cOf sb)) ((BlkL.prod sb a b o).blk.val x) := by
  obtain ⟨a1, a2, a3⟩ := hA.args
  have hA' : ArgsS P.al n 8 (if sb then Ys else Y) Yl zs (cOf sb) (ldK 8 sb K) :=
    ⟨a1, fun i hi => by have := a2 i hi; rwa [ite_self] at this, by rw [a3]; exact hA.slot⟩
  rw [← a3]
  cases sb
  · exact h.mul_ok hc hA' hH
  · exact h.sqr_ok hc hA' hH

variable (hp : ParL P) (hX : X * U < 2 ^ 63) (hal : P.al < 32)
include hp hX hal

omit hX in
/-- A product through slots. -/
theorem prodL_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x) {sb : Bool} {a b o : Nat} (hb : (BlkL.prod sb a b o).Ok P n Ys Y Yl X zs K) :
    WP isa (prodC sq ml sb a b o) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧
      HoldsS U P.al n t ((BlkL.prod sb a b o).ents K) ((BlkL.prod sb a b o).blk.val x) := by
  obtain ⟨rfl, hb⟩ := hb
  have hA := prodF_ok hb
  have ld {s₁ : State} (c₁ : Ctx P s₁) (H₁ : HoldsS U P.al 8 s₁ K x) (h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int))
      (h9 : a ≠ 0 → sb = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int)) :
      WP isa (.block (if a = 0 then [] else LanesK.ldA ++ (if sb then [] else LanesK.ldB))) s₁ fun t =>
        Vs P s₁ t ∧ Kp s₁ t ∧ HoldsS U P.al 8 t (ldK 8 sb K) x :=
    WP.mono (prod_ld hA ldA_safe ldB_safe ldA_chk ldB_chk (by decide) (by decide) hal hp.cst c₁ (holdsW_iff.1 H₁) h8 h9)
      fun _ ⟨v, k, H⟩ => ⟨v, k, holdsW_iff.2 H⟩
  by_cases hz : a = 0 ∧ o = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp only [prodC, and_self, ↓reduceIte]
    have H₁ := (WP.block_nil_iff.1 (ld hc hH (fun h => absurd rfl h) (fun h => absurd rfl h))).2.2
    refine WP.mono (core_ok (x := x) h hc hA H₁) fun t ⟨v, H⟩ => ?_
    have V := v.vsL
    exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H⟩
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
  refine WP.seq (WP.mono (ld c₁ (hH.lt hl) h8 h9) fun t ⟨vt, kt, Ht⟩ => ?_)
  have ct := c₁.vs hp.cst vt
  refine WP.seq (WP.mono (core_ok (x := x) h ct hA Ht) fun t₂ ⟨v₂, H₂⟩ => ?_)
  have c₂ := ct.vs hp.cst v₂
  have hd' : o ≠ 0 → t₂.gpr .rdx = t₂.gpr .rdi + BitVec.ofInt 64 (o : Int) := fun ho => by
    rw [v₂.gpr, kt.1]; exact hd ho
  refine WP.mono (prod_st hA stR_safe stR_chk (by decide) hal c₂ (holdsW_iff.1 H₂) hd') fun t₃ ⟨v₃, _, H₃⟩ => ?_
  have V := v₁.trans (vt.trans (v₂.trans v₃)).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, holdsW_iff.2 H₃⟩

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
    (hH : HoldsS U P.al n s₀ K x) {o : List Out} {m6 m7 : Nat} {body : List Instr} (hn : n = 8) (hs : body.all (safeI .r11) = true)
    (hb : loopChk P (kmL m6 m7) n X K o body = some ()) :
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
  subst hn
  refine WP.mono (loop_okW hp (by decide) (by decide) (fun _ _ => hX) hal c₂ hk₂ (holdsW_iff.1 ((hH.lt hl).lt hl₂)) hs h11 hcx hb)
    fun v ⟨vt, H⟩ => ?_
  have V := v₂.trans vt
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, holdsW_iff.2 H⟩

/-- A block. -/
theorem blkL_ok (h : ProdsS P m n 8 U Ys Y Yl zs sq ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x) {b : BlkL} (hb : b.Ok P n Ys Y Yl X zs K) :
    WP isa (b.prog sq ml) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsS U P.al n t (b.ents K) (b.blk.val x) :=
  match b, hb with
  | .lin .., hb => linL_ok hp hX hal hc hk₀ hH hb
  | .loop .., hb => loopL_ok hp hX hal hc hk₀ hH hb.1 hb.2.1 hb.2.2
  | .prod .., hb => prodL_ok hp hal h hc hk₀ hH hb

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
