module
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Args
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyForm
public import VerifiedGarbage.Proof.Framework.RelCT

import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# ML-DSA on x86-64, `sign_message` and `verify_message`: relating two runs

Untrusted: everything here is checked by Lean. Two runs between the frame's
push and pop with the same layout, each in a `Ctx` state, whose inputs agree
on what the contract makes public (`I`), and each satisfying `Φ` (`Two`).
Blocks whose addresses are `rsp` plus offsets leak the same in both runs
(`block_rsp_tr`, and so the moves of a call's arguments, `setArgs_tr`); a
call whose callee's public data agree in both runs (`call_tr`); and what
each run satisfies by correctness carries over (`two_wp`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep RelCT.postDep)
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt callFlag)
open VG.Spec.MlDsa (Params)

/-! ## Blocks addressed from `rsp` -/

/-- An instruction whose addresses are a function of `rsp`, which it keeps. -/
def SpOnly (i : Instr) : Prop :=
  (∀ s₁ s₂ : State, s₁.gpr .rsp = s₂.gpr .rsp → isa.addrs i s₁ = isa.addrs i s₂) ∧ Taint.clobbers i .rsp = false

theorem execBlock_rsp_tr : ∀ {is : List Instr}, (∀ i ∈ is, SpOnly i) →
    ∀ {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}, s₁.gpr .rsp = s₂.gpr .rsp →
      execBlock isa is s₁ = some (s₁', t₁) → execBlock isa is s₂ = some (s₂', t₂) →
      t₁ = t₂ ∧ s₁'.gpr .rsp = s₂'.gpr .rsp
  | [], _, _, _, _, _, _, _, hsp, e₁, e₂ => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
    exact ⟨rfl, hsp⟩
  | i :: is, h, s₁, s₂, s₁', s₂', t₁, t₂, hsp, e₁, e₂ => by
    simp only [execBlock] at e₁ e₂
    split at e₁ <;> [cases e₁; skip]
    rename_i a₁ ha₁
    split at e₂ <;> [cases e₂; skip]
    rename_i a₂ ha₂
    obtain ⟨⟨b₁, u₁⟩, eb₁, he₁⟩ := Option.map_eq_some_iff.mp e₁
    obtain ⟨⟨b₂, u₂⟩, eb₂, he₂⟩ := Option.map_eq_some_iff.mp e₂
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨rfl, rfl⟩ := he₁; obtain ⟨rfl, rfl⟩ := he₂
    have hi := h i (List.mem_cons_self ..)
    have hsp' : a₁.gpr .rsp = a₂.gpr .rsp := by
      rw [exec_gpr hi.2 ha₁, exec_gpr hi.2 ha₂, hsp]
    obtain ⟨ht, hs⟩ := execBlock_rsp_tr (fun j hj => h j (List.mem_cons_of_mem _ hj)) hsp' eb₁ eb₂
    exact ⟨by rw [show addrs i s₁ = addrs i s₂ from hi.1 _ _ hsp, ht], hs⟩

theorem block_rsp_tr {is : List Instr} (h : ∀ i ∈ is, SpOnly i) {P : State → State → Prop}
    (hp : ∀ a b, P a b → a.gpr .rsp = b.gpr .rsp) : RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hP e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  exact ⟨(execBlock_rsp_tr h (hp _ _ hP) e₁ e₂).1, trivial⟩

theorem arg_spOnly (d : Reg) (hd : d ≠ .rsp) (a : Arg) : ∀ i ∈ a.mov d, SpOnly i := by
  intro i hi
  cases a <;> simp only [Arg.mov, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl <;>
    exact ⟨fun s₁ s₂ h => by simp [addrs, srcAddrs, State.ea, stk, h],
      by cases d <;> simp_all [reduceClobbers, reduceDstOf]⟩

theorem setArgs_spOnly (as : List Arg) : ∀ i ∈ setArgs as, SpOnly i := by
  intro i hi
  simp only [setArgs, List.mem_flatMap] at hi
  obtain ⟨⟨d, a⟩, hm, hi⟩ := hi
  have hd : d ∈ argRegs6 := (List.of_mem_zip hm).1
  exact arg_spOnly d (fun e => by subst e; revert hd; decide) a i hi

/-! ## Runs related through their entry states -/

/-- Two runs whose states are related to entry states `x`, `y` by `A`, with
`P x y`. -/
def Ghost (P A : State → State → Prop) (a b : State) : Prop := ∃ x y, P x y ∧ A x a ∧ A y b

/-- What each run satisfies by correctness, from its entry state, carries over. -/
theorem ghost_step {P A B : State → State → Prop} {c : Prog isa}
    (hct : RelCT isa (Ghost P A) c fun _ _ => True)
    (hw : ∀ x y a b, P x y → A x a → A y b → WP isa c a (B x) ∧ WP isa c b (B y)) :
    RelCT isa (Ghost P A) c (Ghost P B) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := hct _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨x, y, hxy, a₁, a₂⟩ := hp
  obtain ⟨⟨_, u₁, x₁, y₁⟩, ⟨_, u₂, x₂, y₂⟩⟩ := hw x y s₁ s₂ hxy a₁ a₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
  exact ⟨ht, x, y, hxy, y₁, y₂⟩

/-! ## Two runs -/

/-- Two runs with the layout `L`, inputs related by `I`, each satisfying `Φ`. -/
def Two (I : Lay → Mem → Mem → Prop) (Φ : Lay → Mem → State → Prop) (a b : State) : Prop :=
  ∃ (L : Lay) (g₁ g₂ : Reg → BitVec 64) (mx₁ mx₂ : BitVec 32) (m₁ m₂ : Mem), L.Ok ∧ I L m₁ m₂ ∧
    Ctx L g₁ mx₁ m₁ a ∧ Ctx L g₂ mx₂ m₂ b ∧ Φ L m₁ a ∧ Φ L m₂ b

section
variable {I : Lay → Mem → Mem → Prop}

theorem Two.rsp {Φ : Lay → Mem → State → Prop} {a b : State} (h : Two I Φ a b) : a.gpr .rsp = b.gpr .rsp :=
  let ⟨_, _, _, _, _, _, _, _, _, c₁, c₂, _, _⟩ := h; c₁.rsp.trans c₂.rsp.symm

theorem two_wp {c : Prog isa} {Φ Ψ : Lay → Mem → State → Prop}
    (hct : RelCT isa (Two I Φ) c fun _ _ => True)
    (hw : ∀ (L : Lay) g mx m₀ (t : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      WP isa c t fun t' => Ctx L g mx m₀ t' ∧ Ψ L m₀ t') :
    RelCT isa (Two I Φ) c (Two I Ψ) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := hct _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, hL, hi, c₁, c₂, f₁, f₂⟩ := hp
  obtain ⟨_, u₁, x₁, y₁⟩ := hw L g₁ mx₁ m₁ s₁ hL c₁ f₁
  obtain ⟨_, u₂, x₂, y₂⟩ := hw L g₂ mx₂ m₂ s₂ hL c₂ f₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
  exact ⟨ht, L, g₁, g₂, mx₁, mx₂, m₁, m₂, hL, hi, y₁.1, y₂.1, y₁.2, y₂.2⟩

/-- What the moves of the arguments `as` leave. -/
abbrev Moved (as : List Arg) (t t1 : State) : Prop :=
  (ArgsIn as t t1 ∧ t1.mem = t.mem ∧ t1.mxcsr = t.mxcsr) ∧ Keep argRegs t t1

/-- A call after the moves of its arguments, of verified code whose public
data agree in both runs. -/
theorem call_tr {Φ : Lay → Mem → State → Prop} {as : List Arg} (hok : as.all Arg.ok = true) {n : String}
    {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (rd wr : Lay → List Region)
    (hpre : ∀ (L : Lay) g mx m₀ (t t1 : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t → Moved as t t1 →
      k.pre (t1.callEntry.withRegions (rd L) (wr L)))
    (hpub : ∀ (L : Lay) g₁ g₂ mx₁ mx₂ m₁ m₂ (a b a1 b1 : State), L.Ok → I L m₁ m₂ → Ctx L g₁ mx₁ m₁ a →
      Ctx L g₂ mx₂ m₂ b → Φ L m₁ a → Φ L m₂ b → Moved as a a1 → Moved as b b1 → a1.syms = a.syms →
      b1.syms = b.syms → k.pub (a1.callEntry.withRegions (rd L) (wr L)) (b1.callEntry.withRegions (rd L) (wr L)))
    (hcov : ∀ (L : Lay) g mx m₀ (t : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      (∀ r ∈ rd L, ∃ R ∈ L.rd ++ L.FR :: L.wr, Within r R) ∧ (∀ r ∈ wr L, ∃ R ∈ L.wr, Within r R)) :
    RelCT isa (Two I Φ) (callA n c as) fun _ _ => True := by
  refine RelCT.seq (RelCT.postDep (Q := fun a1 b1 => ∃ a b, Two I Φ a b ∧ (Moved as a a1 ∧ a1.syms = a.syms) ∧
      (Moved as b b1 ∧ b1.syms = b.syms))
    (F := fun a a1 => Moved as a a1 ∧ a1.syms = a.syms)
    (block_rsp_tr (setArgs_spOnly as) fun _ _ h => h.rsp)
    (fun x y ⟨_, _, _, _, _, _, _, _, _, c₁, c₂, _, _⟩ =>
      ⟨VG.X86_64.WP.mono_syms (setArgs_ok as hok x c₁.frOk) fun _ h hy => ⟨h, hy⟩,
        VG.X86_64.WP.mono_syms (setArgs_ok as hok y c₂.frOk) fun _ h hy => ⟨h, hy⟩⟩)
    fun x y x1 y1 hp f₁ f₂ => ⟨x, y, hp, f₁, f₂⟩) ?_
  refine RelCT.callEx hv hct fun a1 b1 ⟨a, b, hp, ⟨f₁, y₁⟩, ⟨f₂, y₂⟩⟩ => ?_
  obtain ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, hL, hi, c₁, c₂, φ₁, φ₂⟩ := hp
  obtain ⟨hr, hw⟩ := hcov L g₁ mx₁ m₁ a hL c₁ φ₁
  have cov : ∀ {t t1 : State} {g mx m₀}, Ctx L g mx m₀ t → Moved as t t1 →
      Covers (rd L ++ wr L) (t1.rd ++ t1.wr) ∧ Covers (wr L) t1.wr := fun hc f => by
    rw [f.2.2.1, f.2.2.2, hc.rd, hc.wr]
    refine ⟨covers_of_within fun r hr' => ?_, covers_of_within fun r hr' => ?_⟩
    · rcases List.mem_append.mp hr' with h' | h'
      · exact hr r h'
      · obtain ⟨R, hR, hW⟩ := hw r h'
        exact ⟨R, by simp [hR], hW⟩
    · obtain ⟨R, hR, hW⟩ := hw r hr'
      exact ⟨R, List.mem_cons_of_mem _ hR, hW⟩
  exact ⟨rd L, wr L, rd L, wr L, hpre L g₁ mx₁ m₁ a a1 hL c₁ φ₁ f₁, hpre L g₂ mx₂ m₂ b b1 hL c₂ φ₂ f₂,
    hpub L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL hi c₁ c₂ φ₁ φ₂ f₁ f₂ y₁ y₂, (cov c₁ f₁).1, (cov c₁ f₁).2,
    (cov c₂ f₂).1, (cov c₂ f₂).2,
    by rw [f₁.2.gpr (by decide), f₂.2.gpr (by decide), c₁.rsp, c₂.rsp]⟩

/-! ## Calls with a key -/

/-- What the moves of the arguments `as`, then the load of the key's flag `v` into `d`, leave. -/
structure MovedK (as : List Arg) (d : Reg) (v : BitVec 64) (t t1 : State) : Prop where
  args : ArgsIn as t t1
  val : t1.gpr d = v
  mem : t1.mem = t.mem
  mx : t1.mxcsr = t.mxcsr
  keep : Keep argRegs t t1

theorem MovedK.ctx {L : Lay} {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {as : List Arg} {d : Reg}
    {v : BitVec 64} {t t1 : State} (h : MovedK as d v t t1) (hc : Ctx L g mx m₀ t) : Ctx L g mx m₀ t1 :=
  hc.regs h.keep.2.1 h.keep.2.2 h.mem h.mx fun r hr => h.keep.gpr (argRegs_cs r hr)

/-- The bytes of the key are what they were on entry. -/
theorem Ctx.key_bytes {L : Lay} (hL : L.Ok) {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t : State}
    (hc : Ctx L g mx m₀ t) : bytesAt t.mem L.key L.keyLen = bytesAt m₀ L.key L.keyLen :=
  hc.bytesAt_eq hL.xKey hL.kKey (by have := hL.nKey; omega_using [this])

/-- The bytes of the key on entry to a call. -/
theorem Ctx.key_ce {L : Lay} (hL : L.Ok) {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t : State}
    (hc : Ctx L g mx m₀ t) : bytesAt t.callEntry.mem L.key L.keyLen = bytesAt m₀ L.key L.keyLen :=
  (hc.ce_bytesAt (hL.stk_r hL.kKey (by omega_using [])) (by have := hL.nKey; omega_using [this])).trans (hc.key_bytes hL)

section
variable {p : Params} {len : Nat} {key : KeyForm} {d : Reg} {as : List Arg}

/-- The moves of the arguments, then the load of the flag, of a key of the form `key`. -/
theorem setKey_ok (hok : (.slot fKey :: as : List Arg).all Arg.ok = true) (hd : d ∈ argRegs)
    (hda : ∀ da ∈ argRegs6.zip (.slot fKey :: as), da.1 ≠ d) {L : Lay} (hL : L.Ok) (hk : L.keyLen = keySize p len key)
    {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t : State} (hc : Ctx L g mx m₀ t) :
    WP isa (.block (setArgs (.slot fKey :: as))) t fun t0 =>
      (Moved (.slot fKey :: as) t t0 ∧ t0.syms = t.syms) ∧ WP isa (.block (flagAt d .rdi len key)) t0 fun t1 =>
        MovedK (.slot fKey :: as) d (keyFlag len key m₀ L.key) t t1 ∧ t1.syms = t.syms := by
  refine WP.mono_syms (setArgs_ok _ hok t hc.frOk) fun t0 h hy => ⟨⟨h, hy⟩, ?_⟩
  obtain ⟨⟨hA, hm, hx⟩, k⟩ := h
  have hc0 : Ctx L g mx m₀ t0 := hc.regs k.2.1 k.2.2 hm hx fun r hr => k.gpr (argRegs_cs r hr)
  have e1 : t0.gpr .rdi = L.key := by
    rw [hA (.rdi, .slot fKey) (by simp [argRegs6]), hc.slot, fKey, hc.pKey]
  have ef : keyFlag len key t0.mem L.key = keyFlag len key m₀ L.key := keyFlag_congr (p := p) (hk ▸ hc0.key_bytes hL)
  refine WP.mono (flagAt_ok d (len := len) key t0 fun hf => ?_) fun t1 h1 => ?_
  · subst hf
    have hn := hL.nKey
    rw [hk] at hn
    refine ⟨L.KEY, ?_, ?_⟩
    · rw [hc0.rd]; exact List.mem_append_left _ hL.inKey
    · rw [e1, Lay.KEY, hk]; exact flag_contains hn
  · refine ⟨⟨fun da hda' => (h1.gpr _ (hda da hda')).trans (hA da hda'), by rw [h1.val, e1, ef], h1.mem.trans hm,
      h1.mx.trans hx, ⟨fun r hr => (h1.gpr r fun e => hr (e ▸ hd)).trans (k.gpr hr), h1.rd.trans k.2.1,
        h1.wr.trans k.2.2⟩⟩, h1.sy.trans hy⟩

/-- What `callK`'s call `cl` needs: from a relation `P` that equates the flag, `cl n c` runs `.call n c` from
the same states but for the status flags, where `Z` of the flag holds, or leaks the same without it. -/
abbrev FlagCall (d : Reg) (cl : String → Prog isa → Prog isa) (Z : BitVec 64 → Prop) : Prop :=
  ∀ {n : String} {c : Prog isa} {P : State → State → Prop}, (∀ x y, P x y → x.gpr d = y.gpr d) →
    RelCT isa (fun x y => ∃ a b, P a b ∧ VG.Proof.MlDsa.X86_64.Moved d (a.gpr d) a x ∧ VG.Proof.MlDsa.X86_64.Moved d (b.gpr d) b y ∧
      Z (a.gpr d) ∧ Z (b.gpr d)) (.call n c) (fun _ _ => True) → RelCT isa P (cl n c) fun _ _ => True

theorem flagCall_call (d : Reg) : FlagCall d .call fun _ => True := fun _ h =>
  RelCT.mono h (fun x y hp => ⟨x, y, hp, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩) fun _ _ h => h

theorem flagCall_flag (key : KeyForm) : FlagCall .r9 (callFlag key) fun f => key = .matrix → f ≠ 0 := fun h9 h =>
  callFlag_tr h9 (RelCT.mono h (fun _ _ ⟨a, b, hp, mx, my, hz⟩ => ⟨a, b, hp, mx, my, fun hk => (hz hk).1, fun hk => (hz hk).2⟩)
    fun _ _ h => h)

theorem MovedK.flags {as : List Arg} {d : Reg} {v : BitVec 64} {t t1 t2 : State} (h : MovedK as d v t t1)
    (h' : VG.Proof.MlDsa.X86_64.Moved d (t1.gpr d) t1 t2) : MovedK as d v t t2 := by
  have e : ∀ r, t2.gpr r = t1.gpr r := fun r => by
    by_cases hr : r = d
    · subst hr; exact h'.val
    · exact h'.gpr r hr
  exact ⟨fun da hda => (e _).trans (h.args da hda), (e d).trans h.val, h'.mem.trans h.mem, h'.mx.trans h.mx,
    ⟨fun r hr => (e r).trans (h.keep.gpr hr), h'.rd.trans h.keep.2.1, h'.wr.trans h.keep.2.2⟩⟩

/-- `call_tr`, for a call with a key of the form `key`: of the key it reads what its flag says. -/
theorem callK_tr {cl : String → Prog isa → Prog isa} {Z : BitVec 64 → Prop} (hcl : FlagCall d cl Z) {Φ : Lay → Mem → State → Prop} (hok : (.slot fKey :: as : List Arg).all Arg.ok = true)
    (hd : d ∈ argRegs) (hdi : d ≠ .rdi) (hda : ∀ da ∈ argRegs6.zip (.slot fKey :: as), da.1 ≠ d) {n : String}
    {c : Prog isa} {k : Contract isa} (hk : ∀ L m t, Φ L m t → L.keyLen = keySize p len key)
    (hfl : ∀ L m₁ m₂, I L m₁ m₂ → keyFlag len key m₁ L.key = keyFlag len key m₂ L.key)
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (rd wr : Lay → Mem → List Region)
    (hpre : ∀ (L : Lay) g mx m₀ (t t1 : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      MovedK (.slot fKey :: as) d (keyFlag len key m₀ L.key) t t1 → Z (keyFlag len key m₀ L.key) → k.pre (t1.callEntry.withRegions (rd L m₀) (wr L m₀)))
    (hpub : ∀ (L : Lay) g₁ g₂ mx₁ mx₂ m₁ m₂ (a b a1 b1 : State), L.Ok → I L m₁ m₂ → Ctx L g₁ mx₁ m₁ a →
      Ctx L g₂ mx₂ m₂ b → Φ L m₁ a → Φ L m₂ b → MovedK (.slot fKey :: as) d (keyFlag len key m₁ L.key) a a1 →
      MovedK (.slot fKey :: as) d (keyFlag len key m₂ L.key) b b1 → a1.syms = a.syms → b1.syms = b.syms →
      k.pub (a1.callEntry.withRegions (rd L m₁) (wr L m₁)) (b1.callEntry.withRegions (rd L m₂) (wr L m₂)))
    (hcov : ∀ (L : Lay) g mx m₀ (t : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      (∀ r ∈ rd L m₀, ∃ R ∈ L.rd ++ L.FR :: L.wr, Within r R) ∧ (Z (keyFlag len key m₀ L.key) → ∀ r ∈ wr L m₀, ∃ R ∈ L.wr, Within r R)) :
    RelCT isa (Two I Φ) (callK n c (.slot fKey :: as) d len key cl) fun _ _ => True := by
  let as' : List Arg := .slot fKey :: as
  let A : Lay → Mem → State → State → Prop := fun L m a a0 =>
    (Moved as' a a0 ∧ a0.syms = a.syms) ∧ WP isa (.block (flagAt d .rdi len key)) a0 fun a1 =>
      MovedK as' d (keyFlag len key m L.key) a a1 ∧ a1.syms = a.syms
  let B : Lay → Mem → State → State → Prop := fun L m a a1 =>
    MovedK as' d (keyFlag len key m L.key) a a1 ∧ a1.syms = a.syms
  let R : (Lay → Mem → State → State → Prop) → State → State → Prop := fun F x y =>
    ∃ (L : Lay) (g₁ g₂ : Reg → BitVec 64) (mx₁ mx₂ : BitVec 32) (m₁ m₂ : Mem) (a b : State), (L.Ok ∧ I L m₁ m₂ ∧
      Ctx L g₁ mx₁ m₁ a ∧ Ctx L g₂ mx₂ m₂ b ∧ Φ L m₁ a ∧ Φ L m₂ b) ∧ F L m₁ a x ∧ F L m₂ b y
  have h1 : RelCT isa (Two I Φ) (.block (setArgs as')) (R A) := by
    intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
    obtain ⟨ht, -⟩ := block_rsp_tr (setArgs_spOnly as') (fun _ _ h => Two.rsp h) _ _ _ _ _ _ hp e₁ e₂
    obtain ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, hL, hi, c₁, c₂, f₁, f₂⟩ := hp
    obtain ⟨_, _, x₁, y₁⟩ := setKey_ok hok hd hda hL (hk _ _ _ f₁) c₁
    obtain ⟨_, _, x₂, y₂⟩ := setKey_ok hok hd hda hL (hk _ _ _ f₂) c₂
    obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
    exact ⟨ht, L, g₁, g₂, mx₁, mx₂, m₁, m₂, _, _, ⟨hL, hi, c₁, c₂, f₁, f₂⟩, y₁, y₂⟩
  have h2 : RelCT isa (R A) (.block (flagAt d .rdi len key)) (R B) := by
    intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
    obtain ⟨ht, -⟩ := flagAt_tr hdi (P := R A) (fun x y ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, a, b, ⟨_, _, c₁, c₂, _, _⟩,
        ⟨⟨f₁, _⟩, _⟩, ⟨⟨f₂, _⟩, _⟩⟩ => by
      rw [f₁.1.1 (.rdi, .slot fKey) (by simp [as', argRegs6]), f₂.1.1 (.rdi, .slot fKey) (by simp [as', argRegs6]),
        c₁.slot, c₂.slot, fKey, c₁.pKey, c₂.pKey]) _ _ _ _ _ _ hp e₁ e₂
    obtain ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, a, b, h, ⟨_, _, _, x₁, y₁⟩, ⟨_, _, _, x₂, y₂⟩⟩ := hp
    obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
    exact ⟨ht, L, g₁, g₂, mx₁, mx₂, m₁, m₂, a, b, h, y₁, y₂⟩
  refine RelCT.seq h1 (RelCT.seq h2 (hcl (fun a1 b1 ⟨L, _, _, _, _, m₁, m₂, _, _, h, f₁, f₂⟩ => by
    rw [f₁.1.val, f₂.1.val]; exact hfl L m₁ m₂ h.2.1) (RelCT.callEx hv hct fun a1 b1 hp => ?_)))
  obtain ⟨a2, b2, ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, a, b, ⟨hL, hi, c₁, c₂, φ₁, φ₂⟩, ⟨f₁, y₁⟩, ⟨f₂, y₂⟩⟩, x₁, x₂, z₁, z₂⟩ := hp
  rw [f₁.val] at z₁
  rw [f₂.val] at z₂
  replace f₁ := f₁.flags x₁
  replace f₂ := f₂.flags x₂
  replace y₁ := x₁.sy.trans y₁
  replace y₂ := x₂.sy.trans y₂
  have cov : ∀ {t t1 : State} {g mx m₀}, Ctx L g mx m₀ t → Φ L m₀ t → Z (keyFlag len key m₀ L.key) →
      MovedK as' d (keyFlag len key m₀ L.key) t t1 →
      Covers (rd L m₀ ++ wr L m₀) (t1.rd ++ t1.wr) ∧ Covers (wr L m₀) t1.wr := fun hc φ hz f => by
    obtain ⟨hr, hw⟩ := hcov L _ _ _ _ hL hc φ
    replace hw := hw hz
    rw [f.keep.2.1, f.keep.2.2, hc.rd, hc.wr]
    refine ⟨covers_of_within fun r hr' => ?_, covers_of_within fun r hr' => ?_⟩
    · rcases List.mem_append.mp hr' with h' | h'
      · exact hr r h'
      · obtain ⟨R, hR, hW⟩ := hw r h'
        exact ⟨R, by simp [hR], hW⟩
    · obtain ⟨R, hR, hW⟩ := hw r hr'
      exact ⟨R, List.mem_cons_of_mem _ hR, hW⟩
  exact ⟨rd L m₁, wr L m₁, rd L m₂, wr L m₂, hpre L g₁ mx₁ m₁ a a1 hL c₁ φ₁ f₁ z₁, hpre L g₂ mx₂ m₂ b b1 hL c₂ φ₂ f₂ z₂,
    hpub L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL hi c₁ c₂ φ₁ φ₂ f₁ f₂ y₁ y₂, (cov c₁ φ₁ z₁ f₁).1, (cov c₁ φ₁ z₁ f₁).2,
    (cov c₂ φ₂ z₂ f₂).1, (cov c₂ φ₂ z₂ f₂).2,
    by rw [f₁.keep.gpr (by decide), f₂.keep.gpr (by decide), c₁.rsp, c₂.rsp]⟩

end

end

end VG.Proof.MlDsa.X86_64.Message
