module

public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Go's frames in place of any other function's (AArch64)

Code verified for a function is verified with Go's frames (`toGo`): each of its
runs is one of the code without them, with another stack pointer, which finds
other bytes below it (`Ghost`). The data of a function's frames is at the same
addresses in the two. What Go's code leaves below its stack pointer is public:
saved return addresses and frame pointers, and zeros where it kept data, so the
proof keeps what the bytes there hold (`GoSt.known`, `GoEnd.known`), and the
frame of data a function opens has nothing in it that depends on a secret.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub

/-! ## The states of the two codes -/

/-- `τ`, a state of Go's code, as the other code has it: with the stack pointer `p`,
the frame pointer `g`, the bytes `α` says, other unknowns, and the regions `w` it
may write. -/
def State.sr (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) (w : List Region) : State :=
  { τ.src p g α U with wr := w }

theorem eq_sr {σ τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} {w : List Region} (h₁ : σ.sp = p)
    (h₂ : σ.gpr .x29 = g) (h₃ : σ.unknowns = U) (h₄ : σ.mem = ov α τ.mem) (h₅ : ∀ r, r ≠ .x29 → σ.gpr r = τ.gpr r)
    (h₆ : σ.wr = w) (h₇ : { σ with sp := τ.sp, gpr := τ.gpr, mem := τ.mem, unknowns := τ.unknowns, wr := τ.wr } = τ) :
    σ = τ.sr p g α U w := by
  subst h₆
  have := eq_src (σ := { σ with wr := τ.wr }) (τ := τ) h₁ h₂ h₃ h₄ h₅ h₇
  rw [State.sr, ← this]

/-- `s` with `y` in the link register. -/
def State.lr (s : State) (y : BitVec 64) : State := { s with gpr := fun r => if r = .x30 then y else s.gpr r }

/-- `α` says the bytes from `lo` to below `p`, and no others. -/
def Tl (lo : Nat) (p : Addr) (α : Ghost) : Prop := ∀ x, α x ≠ none ↔ lo ≤ x.toNat ∧ x.toNat < p.toNat

theorem Tl.none {lo : Nat} {p : Addr} {α : Ghost} (h : Tl lo p α) {x : Addr} (hx : ¬ (lo ≤ x.toNat ∧ x.toNat < p.toNat)) :
    α x = none := by
  by_contra hn; exact hx ((h x).mp hn)

theorem Tl.some {lo : Nat} {p : Addr} {α : Ghost} (h : Tl lo p α) {x : Addr} (h₁ : lo ≤ x.toNat) (h₂ : x.toNat < p.toNat) :
    ∃ v, α x = Option.some v := Option.ne_none_iff_exists'.mp ((h x).mpr ⟨h₁, h₂⟩)

/-- Two memories are the same to `α` if they differ only where it says the bytes. -/
theorem Tl.ov_congr {lo : Nat} {p : Addr} {α : Ghost} (h : Tl lo p α) {m m' : Mem}
    (hm : ∀ x, ¬ (lo ≤ x.toNat ∧ x.toNat < p.toNat) → m x = m' x) : ov α m = ov α m' := by
  funext x
  by_cases hx : lo ≤ x.toNat ∧ x.toNat < p.toNat
  · obtain ⟨v, hv⟩ := h.some hx.1 hx.2; simp only [ov, hv, Option.getD_some]
  · rw [ov_eq (h.none hx), ov_eq (h.none hx), hm x hx]

/-- What a state `τ` of Go's code is, with the stack pointer `a`, where the other
code's is `p`, may write the regions `w`, and has `lo` as the end of its stack: what
is below `a`, and with `d` in `R`, where its data is to be, is `m₀`'s. -/
structure GoSt (lo : Nat) (a p : Addr) (d : Bool) (R : Region) (f : BitVec 64) (W : Nat → BitVec 64) (m₀ : Mem)
    (w : List Region) (τ : State) : Prop where
  sp : τ.sp = a
  fp : τ.gpr .x29 = f
  un : τ.unknowns = W
  known : ∀ x : Addr, lo ≤ x.toNat → x.toNat < a.toNat → τ.mem x = m₀ x
  room : d = true → Covers [R] τ.wr ∧ ∀ x : Addr, R.Contains x 1 → (a.toNat ≤ x.toNat ∧ x.toNat < p.toNat) ∧ τ.mem x = m₀ x
  clr : ∀ q ∈ τ.rd ++ w, ∀ x, q.Contains x 1 → ¬ (lo ≤ x.toNat ∧ x.toNat < p.toNat)
  low : ∀ q ∈ τ.rd ++ τ.wr, ∀ x, q.Contains x 1 → ¬ (lo ≤ x.toNat ∧ x.toNat < min (a.toNat + 8) p.toNat)
  cov : Covers w τ.wr

/-- What Go's code leaves, from `τ`, in `τ'`. With `z`, the bytes of `R` are known too. -/
structure GoEnd (lo : Nat) (a p : Addr) (z d : Bool) (R : Region) (f : BitVec 64) (W : Nat → BitVec 64) (m₁ : Mem)
    (τ τ' : State) : Prop where
  fp : τ'.gpr .x29 = f
  un : τ'.unknowns = W
  known : ∀ x : Addr, lo ≤ x.toNat → x.toNat < a.toNat → τ'.mem x = m₁ x
  room : z = true → ∀ x, R.Contains x 1 → τ'.mem x = m₁ x
  same : ∀ x : Addr, a.toNat ≤ x.toNat → x.toNat < p.toNat → ¬ (d = true ∧ R.Contains x 1) → τ'.mem x = τ.mem x

/-- What the runs of `c` from `σ₀` with the trace `t` say of `c'`, the same with Go's
frames, from the stack pointer `a`: it has one trace `t'`, and uses `n` unknowns; for
unknowns `W` it leaves `m₁` below its stack pointer, and there are unknowns and bytes with which `c` runs as `c'` does with
`W`, but for the bytes `β` and the unknowns `V` that it is to end with. The data of
`c` that is not in use yet is in `R`, if it has any (`d`). -/
def SimB (d : Bool) (R : Region) (c c' : Prog isa) (σ₀ : State) (t : List Leak) (lo : Nat) (a : Addr) : Prop :=
  ∃ t' n, ∀ (f : BitVec 64) (m₀ : Mem) (W : Nat → BitVec 64), ∃ m₁, ∀ (g : BitVec 64) (V : Nat → BitVec 64) (β : Ghost), Tl lo σ₀.sp β →
    ∃ U α, Tl lo σ₀.sp α ∧ ∀ τ w σ', GoSt lo a σ₀.sp d R f W m₀ w τ → (∀ n ∈ inames c, σ₀.syms n = τ.syms n) →
      Exec isa c (τ.sr σ₀.sp g α U w) t σ' →
      ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.sr σ₀.sp g β V w ∧
        GoEnd lo a σ₀.sp false d R f (fun m => W (m + n)) m₁ τ τ'

/-- `SimB` for the code of a function, or what is in its frame, which starts with the
return address `r`: the link registers it ends with may differ, but with `e`, Go's code
returns with `r`. -/
def SimX (e z d : Bool) (R : Region) (c c' : Prog isa) (σ₀ : State) (t : List Leak) (lo : Nat) (a : Addr) : Prop :=
  ∃ t' n, ∀ (f r : BitVec 64) (m₀ : Mem) (W : Nat → BitVec 64), ∃ m₁, ∀ (g : BitVec 64) (V : Nat → BitVec 64) (β : Ghost), Tl lo σ₀.sp β →
    ∃ U α, Tl lo σ₀.sp α ∧ ∀ τ w σ', GoSt lo a σ₀.sp d R f W m₀ w τ → τ.gpr .x30 = r →
      (∀ n ∈ inames c, σ₀.syms n = τ.syms n) → Exec isa c (τ.sr σ₀.sp g α U w) t σ' →
      ∃ τ' y, Exec isa c' τ t' τ' ∧ σ' = (τ'.sr σ₀.sp g β V w).lr y ∧ (e = true → τ'.gpr .x30 = r) ∧
        GoEnd lo a σ₀.sp z d R f (fun m => W (m + n)) m₁ τ τ'

theorem State.lr_self (s : State) : s.lr (s.gpr .x30) = s := by
  have : (fun r => if r = Reg.x30 then s.gpr .x30 else s.gpr r) = s.gpr := by
    funext r; by_cases h : r = .x30
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  simp only [State.lr, this]

theorem SimB.toX {d : Bool} {R : Region} {c c' : Prog isa} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : SimB d R c c' σ₀ t lo a) : SimX false false d R c c' σ₀ t lo a := by
  obtain ⟨t', n, h⟩ := h
  refine ⟨t', n, fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs _ hy e => ?_⟩
  obtain ⟨τ', e', hσ, he⟩ := h τ w σ' hs hy e
  exact ⟨τ', _, e', hσ.trans (State.lr_self _).symm, nofun, he⟩

/-- Code without data, where another has some. -/
theorem SimB.mono {d : Bool} {R : Region} {c c' : Prog isa} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : SimB false R c c' σ₀ t lo a) : SimB d R c c' σ₀ t lo a := by
  obtain ⟨t', n, h⟩ := h
  refine ⟨t', n, fun f m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs hy e => ?_⟩
  obtain ⟨τ', e', hσ, he⟩ := h τ w σ' ⟨hs.sp, hs.fp, hs.un, hs.known, nofun, hs.clr, hs.low, hs.cov⟩ hy e
  exact ⟨τ', e', hσ, he.fp, he.un, he.known, nofun, fun x h₁ h₂ _ => he.same x h₁ h₂ fun h => nomatch h.1⟩

/-! ## Blocks -/

theorem slotI_cases {i : Instr} (h : slotI i = true) : (∃ t off, i = .ldrSp t off ∧ t.isFp = false ∧ off < 16384) ∨
    (∃ t off, i = .strSp t off ∧ t.isFp = false ∧ off < 16384) ∨ (∃ t off, i = .addSp t off ∧ t.isFp = false ∧ off < 2048) ∨
    (plainI i = true ∧ ∀ δ, slot δ i = i) := by
  cases i
  case addSp t off =>
    simp only [slotI, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h; exact .inr (.inr (.inl ⟨_, _, rfl, h⟩))
  case ldrSp t off =>
    simp only [slotI, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h; exact .inl ⟨_, _, rfl, h⟩
  case strSp t off =>
    simp only [slotI, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h; exact .inr (.inl ⟨_, _, rfl, h⟩)
  all_goals exact .inr (.inr (.inr ⟨h, fun _ => rfl⟩))

/-- A load or store at the stack pointer, from one `δ` bytes below. -/
theorem exec_slot {i : Instr} (h : slotI i = true) {δ : Nat} (hδ : δ < 2048) (h8 : δ % 8 = 0) {a f : BitVec 64}
    {u : Nat → BitVec 64} {s : State} (hs : s.sp = a + BitVec.ofNat 64 δ) :
    exec (slot δ i) (s.tw a f u) = (exec i s).map (·.tw a f u) ∧ addrs (slot δ i) (s.tw a f u) = addrs i s := by
  have ha : ∀ off, a + BitVec.ofNat 64 (off + δ) = s.sp + BitVec.ofNat 64 off := fun off => by
    rw [hs, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off)]
  have hc : ∀ off, off < 16384 → (((off + δ) % 8 = 0 ∧ off + δ < 32768) ↔ (off % 8 = 0 ∧ off < 32768)) := fun off ho => by
    omega_using [ho, hδ, h8]
  rcases slotI_cases h with ⟨t, off, rfl, ht, ho⟩ | ⟨t, off, rfl, ht, ho⟩ | ⟨t, off, rfl, ht, ho⟩ | ⟨hp, hi⟩
  · refine ⟨?_, by simp only [slot, addrs, State.tw, ha]⟩
    simp only [slot, reduceExec]
    rw [show (s.tw a f u).sp = a from rfl, ha, load_tw]
    by_cases h₂ : off % 8 = 0 ∧ off < 32768
    · rw [ite_eq_left ((hc off ho).mpr h₂), ite_eq_left h₂]
      generalize s.load _ _ = o
      cases o with
      | none => rfl
      | some v => simp only [Option.map_some, write_tw ht]
    · rw [ite_eq_right (fun h => h₂ ((hc off ho).mp h)), ite_eq_right h₂]; rfl
  · refine ⟨?_, by simp only [slot, addrs, State.tw, ha]⟩
    simp only [slot, reduceExec]
    rw [show (s.tw a f u).sp = a from rfl, ha]
    by_cases h₂ : off % 8 = 0 ∧ off < 32768
    · rw [ite_eq_left ((hc off ho).mpr h₂), ite_eq_left h₂, read_tw ht, store_tw]
    · rw [ite_eq_right (fun h => h₂ ((hc off ho).mp h)), ite_eq_right h₂]; rfl
  · refine ⟨?_, rfl⟩
    simp only [slot, reduceExec]
    rw [show (s.tw a f u).sp = a from rfl, ha, ite_eq_left (by omega_using [ho, hδ]), ite_eq_left (by omega_using [ho])]
    simp only [Option.map_some, write_tw ht]
  · rw [hi]; exact ⟨exec_tw hp s, addrs_tw hp s⟩

theorem execBlock_slot {δ : Nat} (hδ : δ < 2048) (h8 : δ % 8 = 0) {a f : BitVec 64} {u : Nat → BitVec 64} :
    ∀ {is : List Instr} {s s' : State} {t : List Leak}, is.all slotI = true → s.sp = a + BitVec.ofNat 64 δ →
      execBlock isa is s = some (s', t) → execBlock isa (is.map (slot δ)) (s.tw a f u) = some (s'.tw a f u, t)
  | [], _, _, _, _, _, h => by
    simp only [List.map_nil, execBlock, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1 ▸ rfl, h.2⟩
  | i :: is, s, s', t, hp, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨h₁, h₂⟩ := exec_slot hp.1 hδ h8 (f := f) (u := u) hs
    simp only [List.map_cons, execBlock] at h ⊢
    simp only [isa, h₁, h₂] at h ⊢
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨q, t₁⟩, h₁, h₂⟩ := h
      cases h₂
      exact ⟨_, execBlock_slot hδ h8 hp.2 ((exec_sp e).trans hs) h₁, rfl⟩

theorem slotI_fp {i : Instr} (h : slotI i = true) : i.usesFp = false := by
  rcases slotI_cases h with ⟨t, off, rfl, ht, -⟩ | ⟨t, off, rfl, ht, -⟩ | ⟨t, off, rfl, ht, -⟩ | ⟨h, -⟩
  · exact ht
  · rfl
  · exact ht
  · exact plain_fp h

theorem sp_off {a p : Addr} {δ : Nat} (h : a.toNat + δ = p.toNat) : p = a + BitVec.ofNat 64 δ := by
  have := p.isLt
  bv_omega

theorem SimB.block {is : List Instr} {R : Region} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr} {δ : Nat}
    (hp : is.all slotI = true) (hδ : δ < 2048) (h8 : δ % 8 = 0) (ha : a.toNat + δ = σ₀.sp.toNat) (hlo : lo ≤ a.toNat) :
    SimB false R (.block is) (.block (is.map (slot δ))) σ₀ t lo a := by
  refine ⟨t, 0, fun f m₀ W => ⟨m₀, fun g V β hβ => ⟨V, β, hβ, fun τ w σ' hs _ e => ?_⟩⟩⟩
  obtain ⟨p, hp₀⟩ : ∃ p, p = σ₀.sp := ⟨_, rfl⟩
  rw [← hp₀] at hs hβ e ha ⊢
  cases e with
  | block h =>
  have hU : Unreached (fun x => β x ≠ none) 0 (τ.sr p g β V w) :=
    ⟨fun r hr x hx hn => hs.clr r hr x hx ((hβ x).mp hn), Nat.zero_le _,
      fun x hx => by simp only [Region.Contains] at hx; omega_using [hx]⟩
  obtain ⟨m, e, k⟩ := execBlock_unreached h hU (m := τ.mem) fun x hx => ov_eq (Classical.not_not.mp hx)
  obtain ⟨hr, hw, hsp, hf⟩ := execBlock_regions h
  have hfp : ∀ i ∈ is, isa.KeepsFp i := fun i hi => keepsFp (slotI_fp (List.all_eq_true.mp hp i hi))
  have hx : σ'.gpr .x29 = g := (execBlock_fp hfp h).trans (by simp only [State.sr, State.src, State.tw, State.gh, ite_true])
  have hu : σ'.unknowns = V := (execBlock_unknowns h h).2.1
  have hm : ∀ x : Addr, lo ≤ x.toNat → x.toNat < p.toNat → m x = τ.mem x := fun x h₁ h₂ =>
    (execBlock_regions e).2.2.2 x fun q hq hx => hs.clr q (List.mem_append_right _ hq) x hx ⟨h₁, h₂⟩
  have e := execBlock_slot hδ h8 (a := a) (f := f) (u := W) hp (sp_off ha) e
  have e := Exec.widen (Exec.block (M := isa) e) (rd := τ.rd) (wr := τ.wr) (Covers.append (Covers.refl _) hs.cov) hs.cov
  have hback : (((τ.sr p g β V w).withMem τ.mem).tw a f W).withRegions τ.rd τ.wr = τ := by
    have : (fun r => if r = Reg.x29 then f else if r = Reg.x29 then g else τ.gpr r) = τ.gpr := by
      funext r; by_cases h : r = .x29
      · rw [ite_eq_left h, h, hs.fp]
      · rw [ite_eq_right h, ite_eq_right h]
    simp only [State.sr, State.src, State.withMem, State.withRegions, State.tw, State.gh, this, ← hs.sp, ← hs.un]
  rw [hback] at e
  refine ⟨_, e, eq_sr hsp hx hu (funext fun x => ?_) (fun r hr => ?_) hw (by rw [← show _ = τ.rd from hr]; rfl),
    ⟨by simp only [State.withRegions, State.tw, ite_true], rfl, fun x h₁ h₂ => ?_, nofun, fun x h₁ h₂ _ => ?_⟩⟩
  · by_cases h' : lo ≤ x.toNat ∧ x.toNat < p.toNat
    · obtain ⟨v, hv⟩ := hβ.some h'.1 h'.2
      rw [hf x fun q hq hx => hs.clr q (List.mem_append_right _ hq) x hx h']
      simp only [State.sr, State.src, State.gh, ov, hv, Option.getD_some]
    · rw [ov_eq (hβ.none h')]; exact k x fun hn => h' ((hβ x).mp hn)
  · simp only [State.withRegions, State.tw, hr, ite_false]; rfl
  · refine (hm x h₁ ?_).trans (hs.known x h₁ h₂)
    omega_using [ha, h₂]
  · exact hm x (Nat.le_trans hlo h₁) h₂

/-! ## Code in a function's frame -/

theorem GoSt.mono {lo : Nat} {a p : Addr} {d d' : Bool} {R : Region} {f : BitVec 64} {W : Nat → BitVec 64} {m₀ : Mem}
    {w : List Region} {τ : State} (h : GoSt lo a p d R f W m₀ w τ) (hd : d' = true → d = true) : GoSt lo a p d' R f W m₀ w τ :=
  ⟨h.sp, h.fp, h.un, h.known, fun h' => h.room (hd h'), h.clr, h.low, h.cov⟩

/-- What is known of the memory once code has run that leaves the data of what follows alone. -/
def nextMem (lo : Nat) (a : Addr) (m₁ m₀ : Mem) : Mem := fun x => if lo ≤ x.toNat ∧ x.toNat < a.toNat then m₁ x else m₀ x

theorem GoEnd.next {lo : Nat} {a p : Addr} {z d d' : Bool} {R : Region} {f : BitVec 64} {W W' : Nat → BitVec 64} {m₀ m₁ : Mem}
    {w : List Region} {τ τ' : State} {c : Prog isa} {t : List Leak} (h : GoEnd lo a p z d R f W' m₁ τ τ')
    (hs : GoSt lo a p d' R f W m₀ w τ) (hd : d' = true → d = false) (e : Exec isa c τ t τ') :
    GoSt lo a p d' R f W' (nextMem lo a m₁ m₀) w τ' := by
  obtain ⟨h₁, h₂, h₃⟩ := Exec.rdwr e
  refine ⟨h₃.trans hs.sp, h.fp, h.un, fun x hx hx' => ?_, fun h' => ?_, by rw [h₁]; exact hs.clr, by rw [h₁, h₂]; exact hs.low,
    by rw [h₂]; exact hs.cov⟩
  · rw [h.known x hx hx', nextMem, ite_eq_left ⟨hx, hx'⟩]
  · obtain ⟨hc, hr⟩ := hs.room h'
    refine ⟨by rw [h₂]; exact hc, fun x hx => ?_⟩
    obtain ⟨hx', hm⟩ := hr x hx
    refine ⟨hx', ?_⟩
    rw [h.same x hx'.1 hx'.2 (fun h => by rw [hd h'] at h; exact nomatch h.1), hm, nextMem,
      ite_eq_right fun h => Nat.not_lt.mpr hx'.1 h.2]

theorem GoEnd.trans {lo : Nat} {a p : Addr} {z z' d d' : Bool} {R : Region} {f : BitVec 64} {W W' : Nat → BitVec 64} {m₁ m₂ : Mem}
    {τ τ₁ τ₂ : State} (h : GoEnd lo a p z d R f W m₁ τ τ₁) (h' : GoEnd lo a p z' d' R f W' m₂ τ₁ τ₂) :
    GoEnd lo a p z' (d || d') R f W' m₂ τ τ₂ :=
  ⟨h'.fp, h'.un, h'.known, h'.room, fun x h₁ h₂ h₃ =>
    (h'.same x h₁ h₂ fun h => h₃ ⟨by rw [h.1, Bool.or_true], h.2⟩).trans
      (h.same x h₁ h₂ fun h => h₃ ⟨by rw [h.1, Bool.true_or], h.2⟩)⟩

theorem GoEnd.unk {lo : Nat} {a p : Addr} {z d : Bool} {R : Region} {f : BitVec 64} {W W' : Nat → BitVec 64} {m₁ : Mem}
    {τ τ₁ : State} (h : GoEnd lo a p z d R f W m₁ τ τ₁) (hW : W = W') : GoEnd lo a p z d R f W' m₁ τ τ₁ := hW ▸ h

theorem SimB.seq {da db : Bool} {R : Region} {a b a' b' : Prog isa} {s s₁ : State} {t₁ t₂ : List Leak} {lo : Nat} {q : Addr}
    (x₁ : Exec isa a s t₁ s₁) (hd : da = false ∨ db = false) (ih₁ : SimB da R a a' s t₁ lo q) (ih₂ : SimB db R b b' s₁ t₂ lo q) :
    SimB (da || db) R (.seq a b) (.seq a' b') s (t₁ ++ t₂) lo q := by
  have hsp := (Exec.rdwr x₁).2.2
  have hsy := Exec.syms x₁
  unfold SimB at ih₂
  rw [hsp, hsy] at ih₂
  obtain ⟨t₁', k₁, ih₁⟩ := ih₁
  obtain ⟨t₂', k₂, ih₂⟩ := ih₂
  refine ⟨t₁' ++ t₂', k₁ + k₂, fun f m₀ W => ?_⟩
  obtain ⟨m₁, ih₁⟩ := ih₁ f m₀ W
  obtain ⟨m₂, ih₂⟩ := ih₂ f (nextMem lo q m₁ m₀) fun m => W (m + k₁)
  refine ⟨m₂, fun g V β hβ => ?_⟩
  obtain ⟨U₂, α₂, hα₂, ih₂⟩ := ih₂ g V β hβ
  obtain ⟨U₁, α₁, hα₁, ih₁⟩ := ih₁ g U₂ α₂ hα₂
  refine ⟨U₁, α₁, hα₁, fun τ w σ' hs h₅ e => ?_⟩
  simp only [inames, List.mem_append] at h₅
  obtain ⟨u₁, u₂, m, ht, y₁, y₂⟩ := seq_inv e
  obtain rfl := Exec.trace_prefix x₁ t₂ u₂ y₁ (fun n hn => h₅ n (.inl hn)) rfl ht
  obtain rfl := List.append_cancel_left ht
  obtain ⟨τ₁, z₁, rfl, p₁⟩ := ih₁ τ w _ (hs.mono fun h => by rw [h, Bool.true_or]) (fun n hn => h₅ n (.inl hn)) y₁
  obtain ⟨τ₂, z₂, h₆, p₂⟩ := ih₂ τ₁ w _ (p₁.next (hs.mono fun h => by rw [h, Bool.or_true])
    (fun h => hd.resolve_right (by rw [h]; exact nofun)) z₁)
    (fun n hn => (h₅ n (.inr hn)).trans (congrFun (Exec.syms z₁) n).symm) y₂
  exact ⟨τ₂, .seq z₁ z₂, h₆, (p₁.trans p₂).unk (funext fun m => congrArg W (by omega_using []))⟩

theorem eval_sr {c : Cond} {τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} {w : List Region}
    (h : plainC c = true) : eval c (τ.sr p g α U w) = eval c τ := by
  have : eval c (τ.sr p g α U w) = eval c (τ.src p g α U) := by cases c <;> rfl
  exact this.trans (eval_src (.inl h))

theorem SimB.iteT {d : Bool} {R : Region} {c : Cond} {a b a' b' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {q : Addr}
    (hp : plainC c = true) (ih : SimB d R a a' s t lo q) : SimB d R (.ite c a b) (.ite c a' b') s (.branch true :: t) lo q := by
  obtain ⟨t', k, ih⟩ := ih
  refine ⟨.branch true :: t', k, fun f m₀ W => ?_⟩
  obtain ⟨m₁, ih⟩ := ih f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
  simp only [inames, List.mem_append] at h₅
  obtain ⟨v, u, ht, hc', y⟩ := ite_inv e
  cases ht
  obtain ⟨τ', z, h₆⟩ := ih τ w _ hs (fun n hn => h₅ n (.inl hn)) y
  exact ⟨τ', .iteT ((eval_sr hp).symm.trans hc') z, h₆⟩

theorem SimB.iteF {d : Bool} {R : Region} {c : Cond} {a b a' b' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {q : Addr}
    (hp : plainC c = true) (ih : SimB d R b b' s t lo q) : SimB d R (.ite c a b) (.ite c a' b') s (.branch false :: t) lo q := by
  obtain ⟨t', k, ih⟩ := ih
  refine ⟨.branch false :: t', k, fun f m₀ W => ?_⟩
  obtain ⟨m₁, ih⟩ := ih f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
  simp only [inames, List.mem_append] at h₅
  obtain ⟨v, u, ht, hc', y⟩ := ite_inv e
  cases ht
  obtain ⟨τ', z, h₆⟩ := ih τ w _ hs (fun n hn => h₅ n (.inr hn)) y
  exact ⟨τ', .iteF ((eval_sr hp).symm.trans hc') z, h₆⟩

theorem SimB.loop {c : Cond} {b b' : Prog isa} {R : Region} {lo : Nat} {q p : Addr} (hp : plainC c = true)
    (ih : ∀ {s s' t}, Exec isa b s t s' → s.sp = p → SimB false R b b' s t lo q) {l : Prog isa} {s s' : State} {t : List Leak}
    (e₀ : Exec isa l s t s') : l = .loop b c → s.sp = p → SimB false R (.loop b c) (.loop b' c) s t lo q := by
  induction e₀ with
  | @loopExit _ _ s s' t x hc _ =>
    rintro ⟨⟩ hsp
    obtain ⟨t', k, ih⟩ := ih x hsp
    refine ⟨t' ++ [.branch false], k, fun f m₀ W => ?_⟩
    obtain ⟨m₁, ih⟩ := ih f m₀ W
    refine ⟨m₁, fun g V β hβ => ?_⟩
    obtain ⟨U, α, hα, ih⟩ := ih g V β hβ
    refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
    simp only [inames] at h₅
    obtain ⟨u, m, y, ⟨ht, hc', rfl⟩ | ⟨u₂, ht, -, -⟩⟩ := loop_inv e
    · obtain rfl := Exec.trace_prefix x _ _ y h₅ rfl ht
      obtain ⟨τ', z, rfl, h₆⟩ := ih τ w _ hs h₅ y
      exact ⟨τ', .loopExit z ((eval_sr hp).symm.trans hc'), rfl, h₆⟩
    · obtain rfl := Exec.trace_prefix x _ _ y h₅ rfl ht
      cases List.append_cancel_left ht
  | @loopNext _ _ s₁ s₂ s₃ t₁ t₂ x₁ hc x₂ _ ih₂ =>
    rintro ⟨⟩ hsp₀
    have hsp := (Exec.rdwr x₁).2.2
    have hsy := Exec.syms x₁
    have ih₂ := ih₂ rfl (hsp.trans hsp₀)
    unfold SimB at ih₂
    rw [hsp, hsy] at ih₂
    obtain ⟨t₂', k₂, ih₂⟩ := ih₂
    obtain ⟨t₁', k₁, ih₁⟩ := ih x₁ hsp₀
    refine ⟨t₁' ++ .branch true :: t₂', k₁ + k₂, fun f m₀ W => ?_⟩
    obtain ⟨m₁, ih₁⟩ := ih₁ f m₀ W
    obtain ⟨m₂, ih₂⟩ := ih₂ f (nextMem lo q m₁ m₀) fun m => W (m + k₁)
    refine ⟨m₂, fun g V β hβ => ?_⟩
    obtain ⟨U₂, α₂, hα₂, ih₂⟩ := ih₂ g V β hβ
    obtain ⟨U₁, α₁, hα₁, ih₁⟩ := ih₁ g U₂ α₂ hα₂
    refine ⟨U₁, α₁, hα₁, fun τ w σ' hs h₅ e => ?_⟩
    simp only [inames] at h₅ ih₂
    obtain ⟨u, m, y, ⟨ht, -, -⟩ | ⟨u₂, ht, hc', y₂⟩⟩ := loop_inv e
    · obtain rfl := Exec.trace_prefix x₁ _ _ y h₅ rfl ht
      cases List.append_cancel_left ht
    · obtain rfl := Exec.trace_prefix x₁ _ _ y h₅ rfl ht
      cases List.append_cancel_left ht
      obtain ⟨τ₁, z₁, rfl, p₁⟩ := ih₁ τ w _ hs h₅ y
      obtain ⟨τ₂, z₂, h₆, p₂⟩ := ih₂ τ₁ w _ (p₁.next hs (fun h => nomatch h) z₁)
        (fun n hn => (h₅ n hn).trans (congrFun (Exec.syms z₁) n).symm) y₂
      exact ⟨τ₂, .loopNext z₁ ((eval_sr hp).symm.trans hc') z₂, h₆, (p₁.trans p₂).unk (funext fun m => congrArg W (by omega_using []))⟩
  | _ => exact nofun

/-! ## A frame of data -/

/-- `mixU` leaves in a released frame the bytes `β` says, and what `W` does where it says none. -/
theorem lose_mixU {β : Ghost} {m : Mem} {a : Addr} {n : Nat} {W V : Nat → BitVec 64} (hn : n % 8 = 0)
    (x : Addr) : lose m a n (mixU β a n W V) x = if (x - a).toNat < n then (β x).getD (lose m a n W x) else m x := by
  by_cases hx : (x - a).toNat < n
  · have hq : 2 * ((x - a).toNat / 8) + 1 < n / 4 := by omega_using [hx, hn]
    have he : a + BitVec.ofNat 64 (8 * ((x - a).toNat / 8)) + BitVec.ofNat 64 ((x - a).toNat % 8) = x := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have h8 : (x - a).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [ite_eq_left hx]
    simp only [lose, hx, ite_true, mixU, Nat.lt_of_succ_lt hq, hq, Nat.mul_mod_right,
      show (2 * ((x - a).toNat / 8) + 1) % 2 = 1 by omega_using [], Nat.one_ne_zero, ite_false,
      Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
      show (2 * ((x - a).toNat / 8) + 1) / 2 = (x - a).toNat / 8 by omega_using []]
    rw [Mem.extractLsb'_read _ _ h8, Mem.extractLsb'_read _ _ h8, he]
    cases e : β x with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]
    | some b =>
      simp only [Option.isSome_some, ite_true, Option.getD_some]
      exact ite_eq_right (by decide)
  · rw [ite_eq_right hx]; simp only [lose, hx, ite_false]

/-- A frame of `n` bytes of data, which Go's code has in its function's frame already. -/
theorem SimB.data {n : Nat} {b b' : Prog isa} {d' : Bool} {R R' : Region} {s s' : State} {t : List Leak} {lo : Nat} {a p : Addr}
    (hsp : s.sp = p) (ha : a.toNat + n ≤ p.toNat) (hlo : lo ≤ a.toNat)
    (hR : ∀ x : Addr, p.toNat - n ≤ x.toNat → x.toNat < p.toNat → R.Contains x 1)
    (hR₁ : ∀ x : Addr, R'.Contains x 1 → R.Contains x 1 ∧ x.toNat < p.toNat - n)
    (hc : d' = true → Covers [R'] [R]) (hc₁ : Covers [⟨p - BitVec.ofNat 64 n, n⟩] [R])
    (ih : ∀ {s s' t}, Exec isa b s t s' → s.sp = p - BitVec.ofNat 64 n → SimB d' R' b b' s t lo a)
    (e₀ : Exec isa (.frame (.alloc n) b (.free n)) s t s') : SimB true R (.frame (.alloc n) b (.free n)) b' s t lo a := by
  obtain ⟨s₁, t₁, s₂, rfl, hp, x₀, -⟩ := frame_inv e₀
  simp only [isa, push] at hp
  split at hp <;> [rename_i hn; cases hp]
  cases hp
  rw [hsp] at hn x₀
  have h8 : n % 8 = 0 := by omega_using [hn.2.2.1]
  have hsz := p.isLt
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = p - BitVec.ofNat 64 n := ⟨_, rfl⟩
  have hp₂ : p₁.toNat = p.toNat - n := by rw [hp₁]; exact toNat_sub_ofNat' hn.2.2.2
  have ih := ih x₀ rfl
  unfold SimB at ih
  rw [← hp₁] at x₀ ih hc₁
  have hF : ∀ x : Addr, (x - p₁).toNat < n ↔ p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat := fun x => by
    have := hn.2.2.2; bv_omega
  obtain ⟨t', k, ih⟩ := ih
  refine ⟨t', k, fun f m₀ W => ?_⟩
  rw [hsp]
  obtain ⟨m₁, ih⟩ := ih f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih g (mixU β p₁ n V V) (β.below p₁) fun x => by
    show β.below p₁ x ≠ none ↔ lo ≤ x.toNat ∧ x.toNat < p₁.toNat
    unfold Ghost.below
    by_cases h : x.toNat < p₁.toNat
    · rw [ite_eq_left h, hβ x]
      exact ⟨fun h' => ⟨h'.1, h⟩, fun h' => ⟨h'.1, by omega_using [h, hp₂]⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.2 h⟩
  have hα : Tl lo p₁ α := hα
  have ih : ∀ τ w σ', GoSt lo a p₁ d' R' f W m₀ w τ → (∀ m ∈ inames b, s.syms m = τ.syms m) → Exec isa b (τ.sr p₁ g α U w) t₁ σ' →
      ∃ τ', Exec isa b' τ t' τ' ∧ σ' = τ'.sr p₁ g (β.below p₁) (mixU β p₁ n V V) w ∧
        GoEnd lo a p₁ false d' R' f (fun m => W (m + k)) m₁ τ τ' := ih
  refine ⟨U, fun x => if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x, fun x => ?_, fun τ w σ' hs h₅ e => ?_⟩
  · by_cases h : p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat
    · simp only [h, and_self, ite_true]
      exact ⟨fun _ => ⟨by omega_using [h, hp₂, ha, hlo], trivial⟩, fun _ => Option.some_ne_none _⟩
    · simp only [h, ite_false]
      exact (hα x).trans ⟨fun h' => ⟨h'.1, by omega_using [h', hp₂]⟩, fun h' => ⟨h'.1, by omega_using [h, h']⟩⟩
  obtain ⟨hcv, hrm⟩ := hs.room rfl
  obtain ⟨s₁, t₂, u, ht, hp, y, hq⟩ := frame_inv e
  simp only [addrs, List.map_nil, List.nil_append, List.append_nil] at ht
  subst ht
  simp only [isa, push] at hp
  split at hp <;> [skip; cases hp]
  cases hp
  have hin : ({ τ.sr p g (fun x => if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x) U w with
      sp := (τ.sr p g (fun x => if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x) U w).sp - BitVec.ofNat 64 n
      wr := ⟨(τ.sr p g (fun x => if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x) U w).sp - BitVec.ofNat 64 n, n⟩ ::
        (τ.sr p g (fun x => if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x) U w).wr } : State) =
      τ.sr p₁ g α U (⟨p₁, n⟩ :: w) := by
    refine eq_sr hp₁.symm (by simp only [State.sr, State.src, State.tw, State.gh, ite_true]) rfl (funext fun x => ?_)
      (fun r hr => by simp only [State.sr, State.src, State.tw, State.gh, hr, ite_false]) (by rw [hp₁]; rfl) rfl
    show (if p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat then some (m₀ x) else α x).getD (τ.mem x) = (α x).getD (τ.mem x)
    by_cases h : p₁.toNat ≤ x.toNat ∧ x.toNat < p.toNat
    · rw [ite_eq_left h, hα.none (by omega_using [h]), (hrm x (hR x (by omega_using [h, hp₂]) h.2)).2]; rfl
    · rw [ite_eq_right h]
  rw [hin] at y hq
  obtain ⟨τ', z, rfl, h₆⟩ := ih τ (⟨p₁, n⟩ :: w) _ ⟨hs.sp, hs.fp, hs.un, hs.known,
      fun h => ⟨(hc h).trans hcv, fun x hx => by
        obtain ⟨h₁, h₂⟩ := hR₁ x hx
        exact ⟨⟨(hrm x h₁).1.1, by rw [hp₂]; exact h₂⟩, (hrm x h₁).2⟩⟩,
      fun q hq x hx hx' => by
        rcases List.mem_append.mp hq with hq | hq
        · exact hs.clr q (List.mem_append_left _ hq) x hx ⟨hx'.1, by omega_using [hx', hp₂]⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · have : (x - p₁).toNat < n := by simp only [Region.Contains] at hx; omega_using [hx]
          have := (hF x).mp this
          omega_using [this, hx']
        · exact hs.clr q (List.mem_append_right _ hq) x hx ⟨hx'.1, by omega_using [hx', hp₂]⟩,
      (fun q hq x hx hx' => hs.low q hq x hx ⟨hx'.1, by omega_using [hx'.2, hp₂]⟩), Covers.cons (hc₁.trans hcv) hs.cov⟩ h₅ y
  refine ⟨τ', z, ?_, h₆.fp, h₆.un, h₆.known, nofun, fun x h₁ h₂ h₃ => h₆.same x h₁ ?_ fun h => h₃ ⟨rfl, (hR₁ x h.2).1⟩⟩
  · simp only [isa, pop] at hq
    split at hq <;> [skip; cases hq]
    cases hq
    refine eq_sr ?_ (by simp only [State.sr, State.src, State.tw, State.gh, ite_true]) (mixU_tail β p₁ n V V) (funext fun x => ?_)
      (fun r hr => by simp only [State.sr, State.src, State.tw, State.gh, hr, ite_false]) rfl rfl
    · show p₁ + BitVec.ofNat 64 n = p
      rw [hp₁]; exact BitVec.sub_add_cancel _ _
    · show lose (ov (β.below p₁) τ'.mem) p₁ n (mixU β p₁ n V V) x = ov β τ'.mem x
      rw [lose_mixU h8]
      by_cases h : (x - p₁).toNat < n
      · rw [ite_eq_left h]
        have h' := (hF x).mp h
        obtain ⟨v, hv⟩ := hβ.some (x := x) (by omega_using [h', hp₂, ha, hlo]) h'.2
        simp only [ov, hv, Option.getD_some]
      · rw [ite_eq_right h]
        by_cases h' : x.toNat < p₁.toNat
        · simp only [ov, Ghost.below, h', ite_true]
        · simp only [ov, Ghost.below, h', ite_false]
          rw [hβ.none (by have := mt (hF x).mpr h; omega_using [this, h'])]
  · by_contra h
    exact h₃ ⟨rfl, hR x (by omega_using [h, hp₂]) h₂⟩

/-! ## The frame records of the other code -/

theorem eq_srl {σ τ : State} {p g y : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} {w : List Region} (h₁ : σ.sp = p)
    (h₂ : σ.gpr .x29 = g) (h₃ : σ.unknowns = U) (h₄ : σ.mem = ov α τ.mem) (h₅ : ∀ r, r ≠ .x29 → r ≠ .x30 → σ.gpr r = τ.gpr r)
    (h₆ : σ.wr = w) (h₇ : { σ with sp := τ.sp, gpr := τ.gpr, mem := τ.mem, unknowns := τ.unknowns, wr := τ.wr } = τ)
    (h₈ : σ.gpr .x30 = y) : σ = (τ.sr p g α U w).lr y := by
  have h := eq_sr (σ := σ) (τ := { τ with gpr := fun r => if r = .x30 then y else τ.gpr r }) h₁ h₂ h₃ h₄ (fun r hr => by
    by_cases h : r = .x30
    · simp only [h, ite_true]; exact h₈
    · simp only [h, ite_false]; exact h₅ r hr h) h₆ (by
      have := congrArg (fun s : State => { s with gpr := fun r => if r = Reg.x30 then y else τ.gpr r }) h₇
      exact this)
  rw [h]
  simp only [State.sr, State.src, State.tw, State.gh, State.lr]
  congr 1
  funext r
  by_cases h : r = .x30
  · simp only [h, reduceCtorEq, ite_true, ite_false]
  · simp only [h, ite_false]

/-- The other code's frame record, whose bytes Go's code leaves alone. -/
theorem SimX.peel {e z d : Bool} {R : Region} {c c' : Prog isa} {s s' : State} {t : List Leak} {lo : Nat} {a : Addr}
    (hlo : lo ≤ a.toNat) (ha : a.toNat + 16 ≤ s.sp.toNat)
    (hR : d = true → ∀ x : Addr, R.Contains x 1 → x.toNat < s.sp.toNat - 16)
    (ih : ∀ {s₁ s' t}, Exec isa c s₁ t s' → s₁.sp = s.sp - BitVec.ofNat 64 16 → SimX e z d R c c' s₁ t lo a)
    (e₀ : Exec isa (framed c) s t s') : SimX e z d R (framed c) c' s t lo a := by
  obtain ⟨h16, t₁, u₀, rfl, x₀⟩ := framed_code e₀
  have hsz := s.sp.isLt
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = s.sp := ⟨_, rfl⟩
  obtain ⟨p, hp'⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 16 := ⟨_, rfl⟩
  have hp₁ : p.toNat = p₀.toNat - 16 := by rw [hp', hp₀]; exact toNat_sub_ofNat' h16
  obtain ⟨s₁, hs₁, hsp, hsy⟩ : ∃ s₁, s₁ = ((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr) ∧
      s₁.sp = p ∧ s₁.syms = s.syms := ⟨_, rfl, hp'.symm, rfl⟩
  rw [← hs₁] at x₀
  obtain ⟨t', k, ih⟩ := ih x₀ (hsp.trans hp')
  rw [hsp, hsy] at ih
  rw [← hp₀] at ha h16 hsz hR
  refine ⟨t', k, fun f r m₀ W => ?_⟩
  rw [← hp₀]
  obtain ⟨m₁, ih⟩ := ih f r m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih p (mixU β p 16 V V) (β.below p) fun x => by
    unfold Ghost.below
    by_cases h : x.toNat < p.toNat
    · rw [ite_eq_left h, hβ x]
      exact ⟨fun h' => ⟨h'.1, h⟩, fun h' => ⟨h'.1, by omega_using [h, hp₁]⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.2 h⟩
  have hrec : ∀ x : Addr, (Region.mk p 16).Contains x 1 ↔ p.toNat ≤ x.toNat ∧ x.toNat < p₀.toNat := fun x => by
    simp only [Region.Contains]; bv_omega
  refine ⟨U, fun x => if p.toNat ≤ x.toNat ∧ x.toNat < p₀.toNat then some 0 else α x, fun x => ?_, fun τ w σ' hs hx₀ h₅ he => ?_⟩
  · by_cases h : p.toNat ≤ x.toNat ∧ x.toNat < p₀.toNat
    · simp only [h, and_self, ite_true]
      exact ⟨fun _ => ⟨by omega_using [h, hp₁, ha, hlo], trivial⟩, fun _ => Option.some_ne_none _⟩
    · simp only [h, ite_false]
      exact (hα x).trans ⟨fun h' => ⟨h'.1, by omega_using [h', hp₁]⟩, fun h' => ⟨h'.1, by omega_using [h, h']⟩⟩
  generalize hγ : (fun x : Addr => if p.toNat ≤ x.toNat ∧ x.toNat < p₀.toNat then some (0 : BitVec 8) else α x) = γ at he
  -- The run of the code in the frame.
  have hreg : ∀ q ∈ τ.rd ++ w, ∀ x, q.Contains x 1 → ¬ (Region.mk p 16).Contains x 1 := fun q hq x hx hx' => by
    have := (hrec x).mp hx'
    exact hs.clr q hq x hx ⟨by omega_using [this, hp₁, ha, hlo], this.2⟩
  have hrp : p₀ - BitVec.ofNat 64 16 = p := by rw [hp', hp₀]
  obtain ⟨t₂, u, m, ht, x, rfl, hm⟩ := framed_inv (s := τ.sr p₀ g γ U w) (fun q hq x hx hx' => hreg q hq x hx' (by
    rw [← hrp]; exact hx)) he
  simp only [List.append_assoc] at ht
  obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
  obtain ⟨rfl, -⟩ := List.append_inj' ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
  have hA : Above (fun x => (Region.mk p 16).Contains x 1) (inner (τ.sr p₀ g γ U w)) := ⟨hreg, fun x hx => by
      show (p₀ - BitVec.ofNat 64 16).toNat ≤ _
      rw [hrp]; exact ((hrec x).mp hx).1⟩
  obtain ⟨m₂, x, a₁, -⟩ := Exec.above x hA (m := ov α τ.mem) fun x hx => by
    show ov γ τ.mem x = _
    simp only [ov, ← hγ, mt (hrec x).mpr hx, ite_false]
  obtain ⟨-, -, -, a₂⟩ := Exec.above x (m := ov α τ.mem) ⟨hA.regions, hA.sp⟩ fun _ _ => rfl
  have hin : (inner (τ.sr p₀ g γ U w)).withMem (ov α τ.mem) = τ.sr p p α U w := by
    refine eq_sr hrp ?_ rfl rfl (fun r hr => ?_) rfl rfl
    · simp only [State.withMem, inner, ite_true]; exact hrp
    · simp only [State.withMem, inner, State.sr, State.src, State.tw, State.gh, hr, ite_false]
  rw [hin] at x
  obtain ⟨u', y, e', hu, h30, h₆⟩ := ih τ w _ ⟨hs.sp, hs.fp, hs.un, hs.known, fun h => ⟨(hs.room h).1, fun x hx => by
        obtain ⟨h₁, h₂⟩ := (hs.room h).2 x hx
        exact ⟨⟨h₁.1, by rw [hp₁]; exact hR h x hx⟩, h₂⟩⟩, fun q hq x hx hx' => hs.clr q hq x hx ⟨hx'.1, by omega_using [hx'.2, hp₁]⟩, (fun q hq x hx hx' => hs.low q hq x hx ⟨hx'.1, by omega_using [hx'.2, hp₁]⟩), hs.cov⟩ hx₀ h₅ x
  have hug : ∀ q, q ≠ .x29 → q ≠ .x30 → u.gpr q = u'.gpr q := fun q hq hq' => by
    have := congrArg (·.gpr q) hu
    simpa only [State.withMem, State.lr, State.sr, State.src, State.tw, State.gh, hq, hq', ite_false] using this
  have huU : u.unknowns = mixU β p 16 V V := congrArg (·.unknowns) hu
  have huw : u.wr = w := congrArg (·.wr) hu
  have hum : ∀ x, m₂ x = ov (β.below p) u'.mem x := fun x => congrFun (congrArg (·.mem) hu) x
  refine ⟨u', r, e', eq_srl rfl ?_ ?_ (funext fun x => ?_) (fun q hq hq' => ?_) rfl ?_ ?_, h30, h₆.fp, h₆.un, h₆.known, h₆.room,
    fun x h₁ h₂ h₃ => ?_⟩
  · simp only [framedEnd, reduceCtorEq, ite_false, ite_true, State.sr, State.src, State.tw, State.gh]
  · show (fun n => u.unknowns (n + 4)) = V
    rw [huU]; exact mixU_tail β p 16 V V
  · show m x = ov β u'.mem x
    rw [hm x]
    have hr₀ : (record (τ.sr p₀ g γ U w)).Contains x 1 ↔ (Region.mk p 16).Contains x 1 := by rw [← hrp]; rfl
    by_cases hr : (Region.mk p 16).Contains x 1
    · have hx' := (hrec x).mp hr
      obtain ⟨b, hb⟩ := hβ.some (x := x) (by omega_using [hx', hp₁, ha, hlo]) hx'.2
      rw [ite_eq_left (hr₀.mpr hr), huU, show (τ.sr p₀ g γ U w).sp - BitVec.ofNat 64 16 = p from hrp, lose_mixU (by decide),
        ite_eq_left (show (x - p).toNat < 16 by simp only [Region.Contains] at hr; omega_using [hr])]
      simp only [ov, hb, Option.getD_some]
    · rw [ite_eq_right (mt hr₀.mp hr), a₁ x hr, hum]
      by_cases hl : x.toNat < p.toNat
      · simp only [ov, Ghost.below, hl, ite_true]
      · simp only [ov, Ghost.below, hl, ite_false]
        rw [hβ.none (by have := mt (hrec x).mpr hr; omega_using [this, hl])]
  · simp only [framedEnd, hq, hq', ite_false]; exact hug q hq hq'
  · have : u = { (u'.sr p p (β.below p) (mixU β p 16 V V) w).lr y with mem := u.mem } := by
      rw [← hu]; rfl
    rw [this]
    simp only [framedEnd, State.lr, State.sr, State.src, State.tw, State.gh]
    rw [← show u'.rd = τ.rd from (Exec.rdwr e').1]
  · simp only [framedEnd, ite_true, State.sr, State.src, State.tw, State.gh, reduceCtorEq, ite_false]; exact hx₀
  · by_cases hl : x.toNat < p.toNat
    · exact h₆.same x h₁ hl h₃
    · have h₄ := a₂ x ((hrec x).mpr ⟨by omega_using [hl], h₂⟩)
      have h₅ := hum x
      simp only [ov, Ghost.below, hl, ite_false, Option.getD_none] at h₅
      rw [← h₅]
      refine h₄.trans ?_
      show ov α τ.mem x = _
      exact ov_eq (hα.none fun h => hl h.2)

/-! ## What a function of Go's leaves of its data -/

theorem zeros_run : ∀ {ks : List Nat} {τ : State}, (∀ k ∈ ks, k % 8 = 0 ∧ k < 32768 ∧ InRegions τ.wr (τ.sp + BitVec.ofNat 64 k) 8) →
    τ.gpr .x30 = 0 → ∃ m, execBlock isa (ks.map (.strSp .x30)) τ =
      some ({ τ with mem := m }, ks.map fun k => .addr (τ.sp + BitVec.ofNat 64 k)) ∧
      ∀ x, ((∃ k ∈ ks, (x - (τ.sp + BitVec.ofNat 64 k)).toNat < 8) → m x = 0) ∧
        ((∀ k ∈ ks, ¬ (x - (τ.sp + BitVec.ofNat 64 k)).toNat < 8) → m x = τ.mem x)
  | [], τ, _, _ => ⟨τ.mem, rfl, fun _ => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ => rfl⟩⟩
  | k :: ks, τ, hk, h0 => by
    obtain ⟨h₁, h₂, h₃⟩ := hk k (List.mem_cons_self ..)
    have e₀ : exec (.strSp .x30 k) τ = some { τ with mem := τ.mem.write (τ.sp + BitVec.ofNat 64 k) 8 0 } := by
      simp only [reduceExec]
      rw [ite_eq_left ⟨h₁, h₂⟩, show (τ.read .x .x30).setWidth 64 = 0 by simp only [State.read, h0]; rfl]
      exact ite_eq_left h₃
    obtain ⟨m, e, hm⟩ := zeros_run (ks := ks) (τ := { τ with mem := τ.mem.write (τ.sp + BitVec.ofNat 64 k) 8 0 })
      (fun j hj => hk j (List.mem_cons_of_mem _ hj)) h0
    refine ⟨m, ?_, fun x => ⟨fun ⟨j, hj, hx⟩ => ?_, fun h => ?_⟩⟩
    · rw [List.map_cons, execBlock]
      simp only [isa, e₀] at e ⊢
      rw [e]; rfl
    · by_cases h : ∃ k ∈ ks, (x - (τ.sp + BitVec.ofNat 64 k)).toNat < 8
      · exact (hm x).1 h
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [(hm x).2 fun k hk hx => h ⟨k, hk, hx⟩]
          show Mem.write _ _ _ _ x = 0
          simp only [Mem.write, hx, ite_true]
          exact BitVec.extractLsb'_zero ..
        · exact absurd ⟨j, hj, hx⟩ h
    · rw [(hm x).2 fun j hj => h j (List.mem_cons_of_mem _ hj)]
      exact ite_eq_right (h k (List.mem_cons_self ..))

theorem zeroAt_run {o n : Nat} {τ : State} (ho : o % 8 = 0) (hn : o + 8 * n < 32768) (hs : τ.sp.toNat + (o + 8 * n) < 2 ^ 64)
    (hw : Covers [⟨τ.sp + BitVec.ofNat 64 o, 8 * n⟩] τ.wr) :
    ∃ m, execBlock isa (zeroAt o n) τ = some ({ τ with gpr := fun r => if r = .x30 then 0 else τ.gpr r, mem := m },
        (List.range n).map fun i => .addr (τ.sp + BitVec.ofNat 64 (o + 8 * i))) ∧
      ∀ x, m x = if (x - (τ.sp + BitVec.ofNat 64 o)).toNat < 8 * n then 0 else τ.mem x := by
  obtain ⟨m, e, hm⟩ := zeros_run (ks := (List.range n).map fun i => o + 8 * i)
    (τ := { τ with gpr := fun r => if r = .x30 then 0 else τ.gpr r }) (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      have hi := List.mem_range.mp hi
      refine ⟨by omega_using [ho], by omega_using [hi, hn], hw _ _ ⟨_, List.mem_cons_self .., ?_⟩⟩
      simp only [Region.Contains]
      show (τ.sp + _ - _).toNat + 8 ≤ _
      bv_omega) (by simp only [ite_true])
  refine ⟨m, ?_, fun x => ?_⟩
  · rw [zeroAt, execBlock]
    have e₀ : isa.exec (.movz .x .x30 0 0) τ = some { τ with gpr := fun r => if r = .x30 then 0 else τ.gpr r } := by
      simp only [isa, reduceExec, show 16 * 0 < Size.x.bits by decide, ite_true]
      rfl
    rw [e₀]
    rw [List.map_map, List.map_map] at e
    show Option.map _ (execBlock isa (List.map (Instr.strSp .x30 ∘ fun i => o + 8 * i) (List.range n)) _) = _
    rw [e]; rfl
  · have hx : (∃ k ∈ (List.range n).map fun i => o + 8 * i, (x - (τ.sp + BitVec.ofNat 64 k)).toNat < 8) ↔
        (x - (τ.sp + BitVec.ofNat 64 o)).toNat < 8 * n := by
      constructor
      · rintro ⟨k, hk, hx⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
        have hi := List.mem_range.mp hi
        bv_omega
      · intro hx
        refine ⟨_, List.mem_map.mpr ⟨(x - (τ.sp + BitVec.ofNat 64 o)).toNat / 8, List.mem_range.mpr (by omega_using [hx]), rfl⟩, ?_⟩
        have : 8 * ((x - (τ.sp + BitVec.ofNat 64 o)).toNat / 8) ≤ (x - (τ.sp + BitVec.ofNat 64 o)).toNat ∧
          (x - (τ.sp + BitVec.ofNat 64 o)).toNat < 8 * ((x - (τ.sp + BitVec.ofNat 64 o)).toNat / 8) + 8 := by omega_using []
        generalize (x - (τ.sp + BitVec.ofNat 64 o)).toNat / 8 = q at this
        bv_omega
    by_cases h : (x - (τ.sp + BitVec.ofNat 64 o)).toNat < 8 * n
    · rw [ite_eq_left h]; exact (hm x).1 (hx.mpr h)
    · rw [ite_eq_right h]; exact (hm x).2 fun k hk h' => h (hx.mp ⟨k, hk, h'⟩)

/-- Go's code zeroes its data at its end. -/
theorem SimX.zeros {e : Bool} {c c' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {a : Addr} {o n : Nat}
    (hlo : lo ≤ a.toNat) (ho : o % 8 = 0) (hn : o + 8 * n < 32768) (hs : a.toNat + (o + 8 * n) < 2 ^ 64)
    (h : SimX e false true ⟨a + BitVec.ofNat 64 o, 8 * n⟩ c c' s t lo a) :
    SimX false true true ⟨a + BitVec.ofNat 64 o, 8 * n⟩ c (.seq c' (.block (zeroAt o n))) s t lo a := by
  obtain ⟨t', k, h⟩ := h
  refine ⟨t' ++ (List.range n).map fun i => .addr (a + BitVec.ofNat 64 (o + 8 * i)), k, fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f r m₀ W
  refine ⟨fun x => if a.toNat ≤ x.toNat then 0 else m₁ x, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs' hr h₅ he => ?_⟩
  obtain ⟨τ', y, e', rfl, -, h₆⟩ := h τ w σ' hs' hr h₅ he
  obtain ⟨r₁, r₂, r₃⟩ := Exec.rdwr e'
  obtain ⟨hcv, hrm⟩ := hs'.room rfl
  have hsp : τ'.sp = a := r₃.trans hs'.sp
  obtain ⟨m, e₂, hm⟩ := zeroAt_run (τ := τ') (o := o) (n := n) ho hn (by rw [hsp]; exact hs) (by rw [hsp, r₂]; exact hcv)
  rw [hsp] at e₂ hm
  have hR : ∀ x : Addr, (x - (a + BitVec.ofNat 64 o)).toNat < 8 * n ↔ (Region.mk (a + BitVec.ofNat 64 o) (8 * n)).Contains x 1 := fun x =>
    Iff.rfl
  refine ⟨_, y, .seq e' (.block e₂), eq_srl ?_ ?_ rfl ?_ (fun q hq hq' => ?_) rfl rfl ?_, nofun, ?_, h₆.un, fun x h₁ h₂ => ?_,
    fun _ x hx => ?_, fun x h₁ h₂ h₃ => ?_⟩
  · rfl
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, reduceCtorEq, ite_false, ite_true]
  · refine hβ.ov_congr fun x hx => ?_
    show τ'.mem x = m x
    rw [hm, ite_eq_right fun h => hx ?_]
    have := (hrm x ((hR x).mp h)).1
    exact ⟨Nat.le_trans hlo this.1, this.2⟩
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, hq, hq', ite_false]
  · simp only [State.lr, ite_true]
  · simp only [reduceCtorEq, ite_false]; exact h₆.fp
  · show m x = _
    rw [hm, ite_eq_right fun h => absurd (hrm x ((hR x).mp h)).1.1 (Nat.not_le.mpr h₂), ite_eq_right (Nat.not_le.mpr h₂)]
    exact h₆.known x h₁ h₂
  · show m x = _
    rw [hm, ite_eq_left ((hR x).mpr hx), ite_eq_left (hrm x hx).1.1]
  · show m x = _
    rw [hm, ite_eq_right fun h => h₃ ⟨rfl, (hR x).mp h⟩]
    exact h₆.same x h₁ h₂ h₃

/-! ## Go's frames -/

theorem lose_at {m m' : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : m x = m' x) : lose m a n u x = lose m' a n u x := by
  simp only [lose, h]

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : ¬ (x - a).toNat < n) : lose m a n u x = m x := by
  simp only [lose, h, ite_false]

/-- The state in which code runs once Go's assembler has saved the frame pointer. -/
def fpInner (s : State) : State :=
  { s with gpr := fun r => if r = .x29 then s.sp - 8 else s.gpr r
           mem := s.mem.write (s.sp - 8) 8 (s.gpr .x29), wr := ⟨s.sp, 0⟩ :: s.wr }

/-- And what it is once it has loaded it back. -/
def fpOuter (s u : State) : State :=
  { u with gpr := fun r => if r = .x29 then s.gpr .x29 else u.gpr r
           mem := lose u.mem (s.sp - 8) 8 u.unknowns, wr := s.wr, unknowns := fun m => u.unknowns (m + 2) }

/-- `c`, once Go's assembler has saved the frame pointer. -/
def fpFrame (c : Prog isa) : Prog isa := .frame .sturFp (.seq (.block [.subSp .x29 8]) c) .ldurFp

theorem fp_run {b : Prog isa} {s u : State} {t : List Leak} (h8 : 8 ≤ s.sp.toNat)
    (hk : u.mem.read (s.sp - 8) 8 = s.gpr .x29) (e : Exec isa b (fpInner s) t u) :
    Exec isa (fpFrame b) s (.addr (s.sp - 8) :: (t ++ ([.addr (s.sp - 8)] : List Leak))) (fpOuter s u) := by
  obtain ⟨hr, hw, hs⟩ := Exec.rdwr e
  have hs : u.sp = s.sp := hs
  have hw : u.wr = ⟨s.sp, 0⟩ :: s.wr := hw
  have h₁ : isa.push .sturFp s = some { s with mem := s.mem.write (s.sp - 8) 8 (s.gpr .x29), wr := ⟨s.sp, 0⟩ :: s.wr } := ite_eq_left h8
  have hblk : Exec isa (.block [.subSp .x29 8]) { s with mem := s.mem.write (s.sp - 8) 8 (s.gpr .x29), wr := ⟨s.sp, 0⟩ :: s.wr } []
      (fpInner s) :=
    .block (by
      simp only [execBlock, isa, reduceExec, show (8 : Nat) < 4096 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, BitVec.setWidth_eq]
      rfl)
  have h₂ : isa.pop .ldurFp { s with mem := s.mem.write (s.sp - 8) 8 (s.gpr .x29), wr := ⟨s.sp, 0⟩ :: s.wr } u = some (fpOuter s u) := by
    refine (ite_eq_left ⟨hs, hw, rfl⟩).trans ?_
    simp only [fpOuter, hs, hw, hk, State.write, BitVec.setWidth_eq, List.tail_cons]
  have x := Exec.frame h₁ (Exec.seq hblk e) h₂
  rw [show isa.addrs .sturFp s = [s.sp - 8] from rfl, show isa.addrs .ldurFp u = [s.sp - 8] from by rw [← hs]; rfl] at x
  exact x

/-- The frame pointer of a function of Go's, in the word below its stack pointer. -/
theorem SimX.fp {e z d : Bool} {R : Region} {c c' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {a : Addr}
    (hlo : lo + 8 ≤ a.toNat) (ha : a.toNat ≤ s.sp.toNat) (hz : z = true → d = true) (ht : tight c' = true)
    (h : SimX e z d R c c' s t lo a) :
    SimX e z d R c (fpFrame c') s t lo a := by
  obtain ⟨t', k, h⟩ := h
  refine ⟨.addr (a - 8) :: (t' ++ [.addr (a - 8)]), k + 2, fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h (a - 8) r (m₀.write (a - 8) 8 f) W
  refine ⟨lose m₁ (a - 8) 8 fun m => W (m + k), fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs hr h₅ he => ?_⟩
  have hX : ∀ x : Addr, (x - (a - 8)).toNat < 8 ↔ a.toNat ≤ x.toNat + 8 ∧ x.toNat < a.toNat := fun x => by bv_omega
  have hin : τ.sr s.sp g α U w = (fpInner τ).sr s.sp g α U w := by
    refine eq_sr rfl (by simp only [State.sr, State.src, State.tw, State.gh, ite_true]) rfl ?_ (fun q hq => ?_) rfl rfl
    · refine hα.ov_congr fun x hx => ?_
      show _ = (τ.mem.write (τ.sp - 8) 8 _) x
      rw [hs.sp]
      exact (ite_eq_right fun h => hx (by have := (hX x).mp h; omega_using [this, hlo, ha])).symm
    · simp only [State.sr, State.src, State.tw, State.gh, fpInner, hq, ite_false]
  rw [hin] at he
  have hw : ∀ (m : Mem) (v : BitVec 64) (x : Addr), a.toNat ≤ x.toNat → (m.write (a - 8) 8 v) x = m x := fun m v x hx =>
    ite_eq_right fun h => by have := ((hX x).mp h).2; omega_using [this, hx]
  obtain ⟨u, y, e', rfl, h30, h₆⟩ := h (fpInner τ) w σ' ⟨hs.sp, by simp only [fpInner, ite_true, hs.sp], hs.un, fun x h₁ h₂ => by
      simp only [fpInner, hs.sp, hs.fp, Mem.write, hs.known x h₁ h₂],
    fun hd => ⟨(hs.room hd).1.trans (Covers.of_mem fun q hq => List.mem_cons_of_mem _ hq), fun x hx => by
      obtain ⟨h₁, h₂⟩ := (hs.room hd).2 x hx
      refine ⟨h₁, ?_⟩
      rw [hw _ _ x h₁.1, ← h₂]
      show (τ.mem.write (τ.sp - 8) 8 _) x = _
      rw [hs.sp, hw _ _ x h₁.1]⟩, hs.clr,
    fun q hq x hx => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hs.low q (List.mem_append_left _ hq) x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Region.Contains] at hx; omega_using [hx]
      · exact hs.low q (List.mem_append_right _ hq) x hx,
    hs.cov.trans (Covers.of_mem fun q hq => List.mem_cons_of_mem _ hq)⟩ (by simp only [fpInner, reduceCtorEq, ite_false]; exact hr) h₅ he
  -- The code leaves the word alone.
  have hk : ∀ x, (x - (a - 8)).toNat < 8 → u.mem x = (fpInner τ).mem x := by
    have hA : Near (fun x => (x - (a - 8)).toNat < 8) (fpInner τ) := by
      refine ⟨fun q hq x hx hx' => ?_, fun x hx => by show τ.sp.toNat ≤ _; rw [hs.sp]; exact ((hX x).mp hx).1⟩
      have hx' := (hX x).mp hx'
      rcases List.mem_append.mp hq with hq | hq
      · exact hs.low q (List.mem_append_left _ hq) x hx (by omega_using [hx', hlo, ha])
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Region.Contains] at hx; omega_using [hx]
      · exact hs.low q (List.mem_append_right _ hq) x hx (by omega_using [hx', hlo, ha])
    obtain ⟨m, e₂, -, k⟩ := Exec.near e' ht hA (m := (fpInner τ).mem) fun _ _ => rfl
    have := congrArg (·.mem) (Exec.det e' e₂).2
    exact fun x hx => (congrFun this x).trans (k x hx)
  have hread : u.mem.read (τ.sp - 8) 8 = τ.gpr .x29 := by
    rw [hs.sp]
    refine Mem.read_eq_of_bytes fun i hi => ?_
    have h₁ : (a - 8 + BitVec.ofNat 64 i - (a - 8)).toNat = i := Mem.sub_ofNat_toNat _ (by omega_using [hi])
    rw [hk _ (by rw [h₁]; exact hi)]
    show (τ.mem.write (τ.sp - 8) 8 _) _ = _
    rw [hs.sp]
    simp only [Mem.write]
    rw [h₁, ite_eq_left hi]
  have x := fp_run (s := τ) (by rw [hs.sp]; omega_using [hlo]) hread e'
  rw [hs.sp] at x
  have hout : ∀ x : Addr, ¬ (lo ≤ x.toNat ∧ x.toNat < a.toNat) → (fpOuter τ u).mem x = u.mem x := fun x hx => by
    show lose _ (τ.sp - 8) 8 _ x = _
    rw [hs.sp]
    exact lose_out fun h => hx (by have := (hX x).mp h; omega_using [this, hlo])
  refine ⟨_, y, x, eq_srl rfl ?_ rfl ?_ (fun q hq hq' => ?_) rfl rfl ?_, fun h => ?_, ?_, ?_, fun x h₁ h₂ => ?_, fun hz' x hx => ?_, fun x h₁ h₂ h₃ => ?_⟩
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, reduceCtorEq, ite_false, ite_true]
  · exact hβ.ov_congr fun x hx => (hout x fun h => hx ⟨h.1, by omega_using [h, ha]⟩).symm
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, fpOuter, hq, hq', ite_false]
  · simp only [State.lr, ite_true]
  · simp only [fpOuter, reduceCtorEq, ite_false]; exact h30 h
  · simp only [fpOuter, ite_true]; exact hs.fp
  · funext m
    show u.unknowns (m + 2) = _
    rw [h₆.un]; exact congrArg W (by omega_using [])
  · show lose u.mem (τ.sp - 8) 8 u.unknowns x = _
    rw [hs.sp, h₆.un]; exact lose_at (h₆.known x h₁ h₂)
  · have h' : ¬ (lo ≤ x.toNat ∧ x.toNat < a.toNat) := fun h => Nat.not_le.mpr h.2 ((hs.room (hz hz')).2 x hx).1.1
    rw [hout x h', h₆.room hz' x hx]
    exact (lose_out fun h => h' (by have := (hX x).mp h; omega_using [this, hlo])).symm
  · rw [hout x fun h => by omega_using [h, h₁], h₆.same x h₁ h₂ h₃]
    show (τ.mem.write (τ.sp - 8) 8 _) x = _
    rw [hs.sp, hw _ _ x h₁]

/-- What a frame `strLrPre n` has the state `s` be. -/
def lrInner (n : Nat) (s : State) : State :=
  { s with sp := s.sp - BitVec.ofNat 64 n, mem := s.mem.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30)
           wr := ⟨s.sp - BitVec.ofNat 64 n + 8, n - 16⟩ :: s.wr }

/-- And what it is once the frame is closed in `u`. -/
def lrOuter (n : Nat) (s u : State) : State :=
  { u with gpr := fun r => if r = .x30 then u.mem.read (s.sp - BitVec.ofNat 64 n) 8 else u.gpr r
           sp := s.sp, wr := s.wr, mem := lose u.mem (s.sp - BitVec.ofNat 64 n) (n - 8) u.unknowns
           unknowns := fun m => u.unknowns (m + n / 4) }

/-- The conditions on the size of a frame. -/
abbrev LrOk (n : Nat) (s : State) : Prop := 16 ≤ n ∧ n ≤ 240 ∧ n % 16 = 0 ∧ n ≤ s.sp.toNat

theorem lr_run {n : Nat} {b : Prog isa} {s u : State} {t : List Leak} (hc : LrOk n s) (e : Exec isa b (lrInner n s) t u) :
    Exec isa (.frame (.strLrPre n) b (.ldrLrPost n)) s
      (.addr (s.sp - BitVec.ofNat 64 n) :: (t ++ ([.addr (s.sp - BitVec.ofNat 64 n)] : List Leak))) (lrOuter n s u) := by
  obtain ⟨hr, hw, hs⟩ := Exec.rdwr e
  have hs : u.sp = s.sp - BitVec.ofNat 64 n := hs
  have hw : u.wr = ⟨s.sp - BitVec.ofNat 64 n + 8, n - 16⟩ :: s.wr := hw
  have h₁ : isa.push (.strLrPre n) s = some (lrInner n s) := ite_eq_left hc
  have h₂ : isa.pop (.ldrLrPost n) (lrInner n s) u = some (lrOuter n s u) := by
    refine (ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, hs, hw, rfl⟩).trans ?_
    simp only [lrOuter, hs, hw, State.write, BitVec.setWidth_eq, BitVec.sub_add_cancel, List.tail_cons]
  have := Exec.frame h₁ e h₂
  simpa only [isa, addrs, hs, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using this

/-- The return address of a function of Go's, below its data, and the caller's frame pointer above: the caller's stack
pointer is `a₀`. The function has zeroed its data. -/
theorem SimX.lr {e z d d' : Bool} {R R' : Region} {n : Nat} {c c' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {a a₀ : Addr}
    (hn : 16 ≤ n ∧ n ≤ 240 ∧ n % 16 = 0) (hlo : lo ≤ a.toNat) (ha : a.toNat + n = a₀.toNat) (hp : a₀.toNat ≤ s.sp.toNat)
    (hz : d = true → z = true ∧ Covers [R] [⟨a + 8, n - 16⟩] ∧ ∀ x : Addr, R.Contains x 1 → a.toNat + 8 ≤ x.toNat ∧ x.toNat < a₀.toNat)
    (h : SimX e z d R c c' s t lo a) :
    SimX true false d' R' c (.frame (.strLrPre n) c' (.ldrLrPost n)) s t lo a₀ := by
  obtain ⟨t', k, h⟩ := h
  have hsz := a₀.isLt
  have ha' : a₀ - BitVec.ofNat 64 n = a := by bv_omega
  have hX : ∀ x : Addr, (x - a).toNat < 8 ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := fun x => by
    have := hn.1; bv_omega
  have hF : ∀ x : Addr, (x - a).toNat < n - 8 → a.toNat ≤ x.toNat ∧ x.toNat < a₀.toNat := fun x hx => by
    have := hn.1; have := hn.2.1; bv_omega
  refine ⟨.addr a :: (t' ++ [.addr a]), k + n / 4, fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f r m₀ W
  refine ⟨lose (fun x => if x.toNat < a.toNat ∨ (d = true ∧ R.Contains x 1) then m₁ x else (m₀.write a 8 r) x) a (n - 8) fun m => W (m + k),
    fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs hr h₅ he => ?_⟩
  have hin : τ.sr s.sp g α U w = (lrInner n τ).sr s.sp g α U w := by
    refine eq_sr rfl (by simp only [State.sr, State.src, State.tw, State.gh, ite_true]) rfl ?_ (fun q hq => ?_) rfl rfl
    · refine hα.ov_congr fun x hx => ?_
      show _ = (τ.mem.write (τ.sp - _) 8 _) x
      rw [hs.sp, ha']
      exact (ite_eq_right fun h => hx (by have := (hX x).mp h; omega_using [this, hlo, ha, hp, hn])).symm
    · simp only [State.sr, State.src, State.tw, State.gh, lrInner, hq, ite_false]
  rw [hin] at he
  have hw : ∀ (m : Mem) (v : BitVec 64) (x : Addr), ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) → (m.write a 8 v) x = m x :=
    fun m v x hx => ite_eq_right fun h => hx ((hX x).mp h)
  have hwr : (lrInner n τ).wr = ⟨a + 8, n - 16⟩ :: τ.wr := by simp only [lrInner, hs.sp, ha']
  have hmem : (lrInner n τ).mem = τ.mem.write a 8 r := by simp only [lrInner, hs.sp, ha', hr]
  obtain ⟨u, y, e', rfl, h30, h₆⟩ := h (lrInner n τ) w σ' ⟨by simp only [lrInner, hs.sp, ha'], hs.fp, hs.un, fun x h₁ h₂ => by
      rw [hmem, hw _ _ x fun h => Nat.not_lt.mpr h.1 h₂]; exact hs.known x h₁ (by omega_using [h₂, ha]),
    fun hd => by
      obtain ⟨-, h₁, h₂⟩ := hz hd
      refine ⟨by rw [hwr]; exact h₁.trans (Covers.of_mem fun q hq => by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self ..), fun x hx => ?_⟩
      have h₃ := h₂ x hx
      refine ⟨⟨by omega_using [h₃], by omega_using [h₃, hp]⟩, ?_⟩
      rw [hmem, hw _ _ x fun h => by omega_using [h, h₃]]
      exact hs.known x (by omega_using [h₃, hlo]) h₃.2, hs.clr,
    fun q hq x hx hx' => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hs.low q (List.mem_append_left _ hq) x hx ⟨hx'.1, by omega_using [hx', ha]⟩
      rw [hwr] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Region.Contains] at hx
        have := hn.1; have := hn.2.1; have := hx'.2; bv_omega
      · exact hs.low q (List.mem_append_right _ hq) x hx ⟨hx'.1, by omega_using [hx', ha]⟩,
    by rw [hwr]; exact hs.cov.trans (Covers.of_mem fun q hq => List.mem_cons_of_mem _ hq)⟩ hr h₅ he
  have hR : ∀ x : Addr, d = true ∧ R.Contains x 1 → ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) := fun x h => by
    have := (hz h.1).2.2 x h.2; omega_using [this]
  -- The return address is where it was.
  have hread : u.mem.read a 8 = r := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    have h₁ : (a + BitVec.ofNat 64 i - a).toNat = i := Mem.sub_ofNat_toNat _ (by omega_using [hi])
    have h₂ := (hX (a + BitVec.ofNat 64 i)).mp (by rw [h₁]; exact hi)
    rw [h₆.same _ h₂.1 (by omega_using [h₂, ha, hp, hn]) fun h => hR _ h h₂, hmem]
    simp only [Mem.write]
    rw [h₁, ite_eq_left hi]
  have x := lr_run (s := τ) (n := n) ⟨hn.1, hn.2.1, hn.2.2, by rw [hs.sp]; omega_using [ha]⟩ e'
  rw [hs.sp, ha'] at x
  have hom : (lrOuter n τ u).mem = lose u.mem a (n - 8) u.unknowns := by simp only [lrOuter, hs.sp, ha']
  have hout : ∀ x : Addr, ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a₀.toNat) → (lrOuter n τ u).mem x = u.mem x := fun x hx => by
    rw [hom]; exact lose_out fun h => hx (hF x h)
  refine ⟨_, y, x, eq_srl rfl ?_ ?_ ?_ (fun q hq hq' => ?_) rfl rfl ?_, fun h => ?_, ?_, ?_, fun x h₁ h₂ => ?_, nofun, fun x h₁ h₂ _ => ?_⟩
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, reduceCtorEq, ite_false, ite_true]
  · rfl
  · exact hβ.ov_congr fun x hx => (hout x fun h => hx ⟨by omega_using [h, hlo], by omega_using [h, hp]⟩).symm
  · simp only [State.lr, State.sr, State.src, State.tw, State.gh, lrOuter, hq, hq', ite_false]
  · simp only [State.lr, ite_true]
  · simp only [lrOuter, ite_true, hs.sp, ha']; exact hread
  · simp only [lrOuter, reduceCtorEq, ite_false]; exact h₆.fp
  · funext m
    show u.unknowns (m + n / 4) = _
    rw [h₆.un]; exact congrArg W (by omega_using [])
  · rw [hom, h₆.un]
    refine lose_at ?_
    by_cases hx : x.toNat < a.toNat
    · rw [ite_eq_left (.inl hx)]; exact h₆.known x h₁ hx
    by_cases hx' : d = true ∧ R.Contains x 1
    · rw [ite_eq_left (.inr hx')]; exact h₆.room (hz hx'.1).1 x hx'.2
    · rw [ite_eq_right fun h => h.elim hx hx', h₆.same x (by omega_using [hx]) (by omega_using [h₂, hp]) hx', hmem]
      simp only [Mem.write, hs.known x h₁ h₂]
  · rw [hout x fun h => Nat.not_lt.mpr h₁ h.2, h₆.same x (by omega_using [h₁, ha]) h₂ fun h => Nat.not_lt.mpr h₁ ((hz h.1).2.2 x h.2).2, hmem]
    exact hw _ _ x fun h => by omega_using [h, h₁, ha, hn]

/-! ## A block with data in a frame of its own -/

theorem slotI_of_leaf {n : Nat} (hn : n ≤ 16384) : ∀ {is : List Instr} {S : List Nat}, (∀ o ∈ S, o < 16384) →
    leafBlock n S is = true → is.all slotI = true
  | [], _, _, _ => rfl
  | i :: is, S, hS, h => by
    rw [List.all_cons, Bool.and_eq_true]
    rcases leafBlock_cons h with ⟨r, off, rfl, hf, ho, hl⟩ | ⟨r, off, rfl, hf, ho, hl⟩ | ⟨hi, hl⟩
    · refine ⟨by simp only [slotI, hf, Bool.not_false, Bool.true_and, decide_eq_true_eq]; omega_using [ho, hn],
        slotI_of_leaf hn (fun o ho' => ?_) hl⟩
      split at ho'
      · exact hS o ho'
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · omega_using [ho, hn]
        · exact hS o ho'
    · exact ⟨by simp only [slotI, hf, Bool.not_false, Bool.true_and, decide_eq_true_eq]; exact hS off ho, slotI_of_leaf hn hS hl⟩
    · refine ⟨?_, slotI_of_leaf hn hS hl⟩
      have := regI_plain hi
      cases i <;> first | exact this | cases this

/-- The block, whose data Go's code keeps elsewhere. -/
theorem SimB.leaf {n : Nat} {is : List Instr} {s s' : State} {t : List Leak} {lo : Nat} {a : Addr} (hl : leafBlock n [] is = true)
    (hn : n ≤ 16384) (hlo : lo ≤ a.toNat) (ha : a.toNat + 8 + n ≤ s.sp.toNat)
    (e₀ : Exec isa (.frame (.alloc n) (.block is) (.free n)) s t s') :
    SimB true ⟨a + BitVec.ofNat 64 8, n⟩ (.frame (.alloc n) (.block is) (.free n)) (.block (is.map (slot 8))) s t lo a := by
  have hsz := s.sp.isLt
  refine ⟨leafTr (a + BitVec.ofNat 64 8) is t, 0, fun f m₀ W => ⟨m₀, fun g V β hβ =>
    ⟨mixU β (s.sp - BitVec.ofNat 64 n) n V V, β, hβ, fun τ w σ' hs _ e => ?_⟩⟩⟩
  obtain ⟨s₁, t₁, s₂, rfl, hp, x, hq⟩ := frame_inv e
  simp only [isa, push] at hp
  split at hp <;> [rename_i hc; cases hp]
  cases hp
  have hc' : 0 < n ∧ n ≤ frameMax ∧ n % 16 = 0 ∧ n ≤ s.sp.toNat := hc
  obtain ⟨p, hp⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 n := ⟨_, rfl⟩
  have hp₁ : p.toNat = s.sp.toNat - n := by rw [hp]; exact toNat_sub_ofNat' hc'.2.2.2
  obtain ⟨q, hq'⟩ : ∃ q, q = a + BitVec.ofNat 64 8 := ⟨_, rfl⟩
  have hq₁ : q.toNat = a.toNat + 8 := by rw [hq']; bv_omega
  have hcp : ∀ x : Addr, (x - p).toNat < n ↔ s.sp.toNat - n ≤ x.toNat ∧ x.toNat < s.sp.toNat := fun x => by bv_omega
  have hcq : ∀ x : Addr, (x - q).toNat < n ↔ a.toNat + 8 ≤ x.toNat ∧ x.toNat < a.toNat + 8 + n := fun x => by bv_omega
  rw [← hq'] at hs ⊢
  obtain ⟨hcv, -⟩ := hs.room rfl
  cases x with
  | block x =>
  rw [← hp] at x hq
  rw [show (τ.sr s.sp g β (mixU β p n V V) w).sp - BitVec.ofNat 64 n = p from hp.symm] at x hq
  obtain ⟨τ₂, m₂, x', rfl, k₁, k₂, k₃, k₄, k₅, k₆⟩ := leaf_src (n := n) (p := p) (a := q)
    (g := g) (U := mixU β p n V V) (w := ⟨p, n⟩ :: w) (m := ov β τ.mem)
    (τ := { τ with sp := q, wr := [⟨q, n⟩] })
    (by rw [hp₁]; omega_using [hsz, hc']) (by rw [hq₁]; omega_using [hsz, ha]) (List.mem_cons_self ..) hl rfl (List.mem_cons_self ..)
    (fun _ h => by cases h) x
  have e₂ := execBlock_slot (δ := 8) (by decide) (by decide) (a := a) (f := f) (u := W) (slotI_of_leaf hn (fun _ h => by cases h) hl) hq' x'
  have e₂ := Exec.widen (Exec.block (M := isa) e₂) (rd := τ.rd) (wr := τ.wr) (Covers.append (Covers.refl _) hcv) hcv
  have hback : (({ τ with sp := q, wr := [⟨q, n⟩] } : State).tw a f W).withRegions τ.rd τ.wr = τ := by
    have : (fun r => if r = Reg.x29 then f else τ.gpr r) = τ.gpr := by
      funext r; by_cases h : r = .x29
      · rw [ite_eq_left h, h, hs.fp]
      · rw [ite_eq_right h]
    simp only [State.withRegions, State.tw, this, ← hs.sp, ← hs.un]
  rw [hback] at e₂
  simp only [isa, pop] at hq
  split at hq <;> [skip; cases hq]
  cases hq
  simp only [addrs, List.map_nil, List.nil_append, List.append_nil]
  refine ⟨_, e₂, ?_, ?_, rfl, fun x h₁ h₂ => ?_, nofun, fun x h₁ h₂ h₃ => ?_⟩
  · refine eq_sr ?_ ?_ ?_ (funext fun x => ?_) (fun r hr => ?_) rfl ?_
    · show p + _ = _
      rw [hp]; exact BitVec.sub_add_cancel _ _
    · simp only [State.lf, State.tw, ite_true]
    · exact mixU_tail β _ n V V
    · show lose m₂ p n (mixU β p n V V) x = ov β τ₂.mem x
      rw [lose_mixU (by omega_using [hc'])]
      by_cases hx : lo ≤ x.toNat ∧ x.toNat < s.sp.toNat
      · obtain ⟨v, hv⟩ := hβ.some hx.1 hx.2
        by_cases hx' : (x - p).toNat < n
        · rw [ite_eq_left hx']; simp only [ov, hv, Option.getD_some]
        · rw [ite_eq_right hx', k₅ x hx']; simp only [ov, hv, Option.getD_some]
      · have hx' : ¬ (x - p).toNat < n := fun h => hx (by have := (hcp x).mp h; omega_using [this, ha, hlo])
        have hx'' : ¬ (x - q).toNat < n := fun h => hx (by have := (hcq x).mp h; omega_using [this, ha, hlo])
        rw [ite_eq_right hx', k₅ x hx', ov_eq (hβ.none hx), ov_eq (hβ.none hx), k₆ x hx'']
    · simp only [State.lf, State.withRegions, State.tw, hr, ite_false]
    · rw [← show τ₂.rd = τ.rd from (execBlock_regions x').1]; rfl
  · simp only [State.withRegions, State.tw, ite_true]
  · exact (k₆ x fun h => by have := (hcq x).mp h; omega_using [this, h₂]).trans (hs.known x h₁ h₂)
  · exact k₆ x fun h => h₃ ⟨rfl, h⟩

/-! ## Calls -/

theorem call_sr {τ σ₁ : State} {p g : BitVec 64} {α : Ghost} {W U : Nat → BitVec 64} {w : List Region} (hW : τ.unknowns = W)
    (h : isa.call (τ.sr p g α (preCall W U) w) = some σ₁) :
    ∃ τ₁, isa.call τ = some τ₁ ∧ σ₁ = τ₁.sr p g α U w ∧ τ₁.unknowns = (fun n => W (n + 4)) ∧ τ₁.sp = τ.sp ∧
      τ₁.gpr .x29 = τ.gpr .x29 ∧ τ₁.gpr .x30 = W 0 ∧ τ₁.rd = τ.rd ∧ τ₁.wr = τ.wr ∧ τ₁.syms = τ.syms ∧ τ₁.mem = τ.mem := by
  obtain ⟨σ, hσ⟩ : ∃ σ, isa.call (τ.src p g α (preCall W U)) = some σ := ⟨_, rfl⟩
  obtain ⟨τ₁, c₁, rfl, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := call_src hW hσ
  refine ⟨τ₁, c₁, ?_, c₃, c₄, c₅, c₆, c₇, c₈, c₉, by cases c₁; rfl⟩
  have : isa.call (τ.sr p g α (preCall W U) w) = (isa.call (τ.src p g α (preCall W U))).map fun s => { s with wr := w } := rfl
  rw [this, hσ] at h
  exact (Option.some.inj h).symm

/-- A function called, from its call instruction to its return. -/
theorem SimX.fn {z d' : Bool} {R' R : Region} {b b' : Prog isa} {σ₀ σ₁₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : SimX true z false R' b b' σ₁₀ t lo a) (hsp : σ₁₀.sp = σ₀.sp) (hsy : σ₁₀.syms = σ₀.syms) :
    ∃ t' n, ∀ (f : BitVec 64) (m₀ : Mem) (W : Nat → BitVec 64), ∃ m₁, ∀ (g : BitVec 64) (V : Nat → BitVec 64) (β : Ghost), Tl lo σ₀.sp β →
      ∃ U α, Tl lo σ₀.sp α ∧ ∀ τ w σ₁ σ₂ σ', GoSt lo a σ₀.sp d' R f W m₀ w τ → (∀ n ∈ inames b, σ₀.syms n = τ.syms n) →
        isa.call (τ.sr σ₀.sp g α U w) = some σ₁ → Exec isa b σ₁ t σ₂ → isa.ret σ₁ σ₂ = some σ' →
        ∃ τ₁ τ₂ τ', isa.call τ = some τ₁ ∧ Exec isa b' τ₁ t' τ₂ ∧ isa.ret τ₁ τ₂ = some τ' ∧ σ' = τ'.sr σ₀.sp g β V w ∧
          GoEnd lo a σ₀.sp false d' R f (fun m => W (m + n)) m₁ τ τ' := by
  have h30 : ∀ (s : State) p g α U w, (s.sr p g α U w).gpr .x30 = s.gpr .x30 := fun s p g α U _ => src_x30 s p g α U
  unfold SimX at h
  rw [hsp, hsy] at h
  obtain ⟨t', k, h⟩ := h
  refine ⟨t', k + 4, fun f m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f (W 0) m₀ fun n => W (n + 4)
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨preCall W U, α, hα, fun τ w σ₁ σ₂ σ' hs h₅ hc he hr => ?_⟩
  obtain ⟨τ₁, c₁, rfl, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀⟩ := call_sr hs.un hc
  obtain ⟨hx, hr⟩ := Option.ite_none_right_eq_some.mp hr
  cases hr
  obtain ⟨τ', y, e, rfl, h₃₀, h₆⟩ := h τ₁ w σ₂ ⟨c₄.trans hs.sp, c₅.trans hs.fp, c₃, fun x h₁ h₂ => by rw [c₁₀]; exact hs.known x h₁ h₂,
    (fun h => nomatch h), by rw [c₇]; exact hs.clr, by rw [c₇, c₈]; exact hs.low, by rw [c₈]; exact hs.cov⟩ c₆ (by rw [c₉]; exact h₅) he
  rw [h30] at hx
  have hy : y = τ'.gpr .x30 := by
    have h₁ : ((τ'.sr σ₀.sp g β V w).lr y).gpr .x30 = y := by simp only [State.lr, ite_true]
    rw [h₁] at hx
    exact hx.trans (c₆.trans (h₃₀ rfl).symm)
  refine ⟨τ₁, τ', τ', c₁, e, ite_eq_left ((h₃₀ rfl).trans c₆.symm), ?_, h₆.fp, h₆.un.trans (funext fun m => by rw [Nat.add_assoc]), h₆.known,
    nofun, fun x h₁ h₂ _ => ?_⟩
  · rw [hy, ← h30 τ' σ₀.sp g β V w]; exact State.lr_self _
  · rw [← c₁₀]; exact h₆.same x h₁ h₂ fun h => nomatch h.1

theorem SimB.call {z : Bool} {R' R : Region} {n : String} {b b' : Prog isa} {s s₁ s₂ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (hc : isa.call s = some s₁) (ih : SimX true z false R' b b' s₁ t lo a) : SimB false R (.call n b) (.call n b') s
      ((isa.callAddrs s).map .addr ++ t ++ (isa.retAddrs s₂).map .addr) lo a := by
  obtain ⟨t', k, h⟩ := ih.fn (call_eq hc).2.2.1 (call_syms hc)
  refine ⟨[] ++ t' ++ [], k, fun f m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
  generalize ht : List.map Leak.addr (isa.callAddrs s) ++ t ++ List.map Leak.addr (isa.retAddrs s₂) = t₀ at e
  cases e with
  | call hc' y hq' =>
    have ht' : t ++ [] = _ ++ [] := ht
    rw [List.append_nil, List.append_nil] at ht'
    subst ht'
    obtain ⟨τ₁, τ₂, τ', z₁, z₂, z₃, h₆⟩ := h τ w _ _ _ hs h₅ hc' y hq'
    exact ⟨τ', .call z₁ z₂ z₃, h₆⟩

theorem icall_sr {i : Instr} (hp : plainT i = true) {τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} {w : List Region} :
    isa.icall i (τ.sr p g α U w) = isa.icall i τ := by
  cases i <;> first | (cases hp; done) | exact icall_src (p := p) (g := g) (α := α) (U := U) (.inl hp)

theorem SimB.icall {z : Bool} {R' R : Region} {d : Bool} {i : Instr} {n : String} {b b' nx nx' : Prog isa} {s s₁ s₂ : State} {t : List Leak}
    {lo : Nat} {a : Addr} (hp : plainT i = true)
    (hi : isa.icall i s = some (isa.fnAddr s n)) (hc : isa.call s = some s₁) (ih : SimX true z false R' b b' s₁ t lo a) :
    SimB d R (.icall i n b nx) (.icall i n b' nx') s ((isa.addrs i s).map .addr ++ .addr (isa.fnAddr s n) ::
      ((isa.callAddrs s).map .addr ++ t ++ (isa.retAddrs s₂).map .addr)) lo a := by
  obtain ⟨r₀, rfl⟩ := blr_of_icall hi
  obtain ⟨t', k, h⟩ := ih.fn (d' := d) (R := R) (call_eq hc).2.2.1 (call_syms hc)
  refine ⟨.addr (isa.fnAddr s n) :: ([] ++ t' ++ []), k, fun f m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
  have hn : isa.fnAddr s n = isa.fnAddr τ n := h₅ n (List.mem_cons_self ..)
  obtain ⟨v, u, hi', ht, hcase⟩ := icall_inv e
  rw [icall_sr hp] at hi'
  have hv : isa.fnAddr s n = v := by cases ht; rfl
  have ht : [] ++ t ++ [] = u := by cases ht; rfl
  rw [List.nil_append, List.append_nil] at ht
  subst ht hv
  rcases hcase with ⟨-, σ₁, σ₂, hc', y, hq'⟩ | ⟨hne, -⟩
  · obtain ⟨τ₁, τ₂, τ', z₁, z₂, z₃, h₆⟩ := h τ w _ _ _ hs
      (fun m hm => h₅ m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))) hc' y hq'
    refine ⟨τ', ?_, h₆⟩
    rw [hn]
    rw [hn] at hi'
    exact .icall hi' z₁ z₂ z₃
  · exact absurd hn hne

theorem SimB.icallNext {R : Region} {d : Bool} {i : Instr} {n n₂ : String} {b b' b₂ x₂ nx' : Prog isa} {s s' : State} {t : List Leak} {a₀ : Addr}
    {lo : Nat} {a : Addr} (hp : plainT i = true) (hi : isa.icall i s = some a₀) (hne : a₀ ≠ isa.fnAddr s n)
    (hnx : ∃ n₂' b₂' x₂', nx' = .icall i n₂' b₂' x₂') (x : Exec isa (.icall i n₂ b₂ x₂) s t s')
    (ih : SimB d R (.icall i n₂ b₂ x₂) nx' s t lo a) :
    SimB d R (.icall i n b (.icall i n₂ b₂ x₂)) (.icall i n b' nx') s t lo a := by
  obtain ⟨n₂', b₂', x₂', rfl⟩ := hnx
  obtain ⟨r₀, rfl⟩ := blr_of_icall hi
  obtain ⟨t', k, ih⟩ := ih
  refine ⟨t', k, fun f m₀ W => ?_⟩
  obtain ⟨m₁, ih⟩ := ih f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, ih⟩ := ih g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs h₅ e => ?_⟩
  have hn : isa.fnAddr s n = isa.fnAddr τ n := h₅ n (List.mem_cons_self ..)
  obtain ⟨v₀, u₀, hi₀, ht₀, -⟩ := icall_inv x
  rw [hi] at hi₀; cases hi₀
  obtain ⟨v, u, hi', ht, hcase⟩ := icall_inv e
  rw [icall_sr hp] at hi'
  rw [ht₀] at ht
  obtain rfl : a₀ = v := by cases ht; rfl
  rcases hcase with ⟨hv, -⟩ | ⟨-, -, -, -, -, y⟩
  · exact absurd (hv.trans hn.symm) hne
  · obtain ⟨τ', z, h₆⟩ := ih τ w _ hs
      (fun m hm => h₅ m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) y
    exact ⟨τ', .icallNext hi' (by rw [← hn]; exact hne) z, h₆⟩

/-! ## The whole of the code -/

/-- What `toGo` makes of a function called. -/
def goFn : Prog isa → Prog isa
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16) => goData (dataOf b) (toGo (dataOf b) b)
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16) => goFrame 16 (toGo 0 b)
  | .frame (.alloc m) (.block is) (.free _) => goLeaf m is
  | b => if writesLr b then .frame (.strLrPre 16) (toGo 16 b) (.ldrLrPost 16) else toGo 0 b

/-- And what `goOk` asks of it. -/
def goFnOk : Prog isa → Bool
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16) =>
    dataOf b % 16 == 0 && decide (dataOf b ≤ 208) && goOk (dataOf b) b
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16) => dataOf b == 0 && goOk 0 b
  | .frame (.alloc m) (.block is) (.free m') => leafOk (.frame (.alloc m) (.block is) (.free m')) && decide (m ≤ 224)
  | b => dataOf b == 0 && !calls b && goOk 0 b

/-- The functions `goFnOk` is true of, and what `goFn` makes of each. -/
inductive GoFn : Prog isa → Prog isa → Prop
  | two {b : Prog isa} (h₁ : dataOf b % 16 = 0) (h₂ : dataOf b ≤ 208) (h₃ : goOk (dataOf b) b = true) :
    GoFn (framed (framed b)) (goData (dataOf b) (toGo (dataOf b) b))
  | one {b : Prog isa} (h₁ : dataOf b = 0) (h₂ : goOk 0 b = true) : GoFn (framed b) (goFrame 16 (toGo 0 b))
  | leaf {m : Nat} {is : List Instr} (h₁ : leafBlock m [] is = true) (h₂ : m ≤ 224) :
    GoFn (.frame (.alloc m) (.block is) (.free m)) (goLeaf m is)
  | plain {b : Prog isa} (h₁ : dataOf b = 0) (h₂ : calls b = false) (h₃ : goOk 0 b = true) :
    GoFn b (if writesLr b then .frame (.strLrPre 16) (toGo 16 b) (.ldrLrPost 16) else toGo 0 b)

theorem goFnShape {b : Prog isa} (h : goFnOk b = true) : GoFn b (goFn b) := by
  unfold goFnOk at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact .two h.1.1 h.1.2 h.2
  · rename_i hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [goFn]
    · exact .one h.1 h.2
    · exact hn
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, leafOk] at h
    obtain ⟨⟨⟨rfl, -⟩, h₁⟩, h₂⟩ := h
    exact .leaf h₁ h₂
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rw [goFn]
    · exact .plain h.1.1 h.1.2 h.2
    all_goals assumption

theorem toGo_call (k : Nat) (n : String) (b : Prog isa) : toGo k (.call n b) = .call n (goFn b) := by
  unfold goFn
  split
  · rw [toGo]
  · rw [toGo]; with_reducible assumption
  · rw [toGo]
  · rw [toGo] <;> with_reducible assumption

theorem toGo_icall (k : Nat) (i : Instr) (n : String) (b nx : Prog isa) :
    toGo k (.icall i n b nx) = .icall i n (goFn b) (toGo k nx) := by
  unfold goFn
  split
  · rw [toGo]
  · rw [toGo]; with_reducible assumption
  · rw [toGo]
  · rw [toGo] <;> with_reducible assumption

theorem goOk_call (k : Nat) (n : String) (b : Prog isa) : goOk k (.call n b) = (k == 0 && goFnOk b) := by
  unfold goFnOk
  split
  · rw [goOk]; simp only [Bool.and_assoc]
  · rw [goOk]; simp only [Bool.and_assoc]; assumption
  · rw [goOk]; simp only [Bool.and_assoc]
  · rw [goOk]; simp only [Bool.and_assoc]
    all_goals assumption

theorem goOk_icall (k : Nat) (i : Instr) (n : String) (b nx : Prog isa) :
    goOk k (.icall i n b nx) = (k == 0 && goFnOk b && plainT i && goOk k nx) := by
  unfold goFnOk
  split
  · rw [goOk]; simp only [Bool.and_assoc]
  · rw [goOk]; simp only [Bool.and_assoc]; assumption
  · rw [goOk]; simp only [Bool.and_assoc]
  · rw [goOk]; simp only [Bool.and_assoc]
    all_goals assumption

theorem goOk_shift : ∀ {c : Prog isa} (k : Nat), goOk 0 c = true → calls c = false → dataOf c = 0 → goOk k c = true
  | .block _, _, h, _, _ => h
  | .seq a b, k, h, hc, hd => by
    simp only [goOk, Bool.and_eq_true] at h ⊢
    simp only [calls, Bool.or_eq_false_iff] at hc
    simp only [dataOf] at hd
    exact ⟨⟨goOk_shift k h.1.1 hc.1 (by omega_using [hd]), goOk_shift k h.1.2 hc.2 (by omega_using [hd])⟩, h.2⟩
  | .ite c a b, k, h, hc, hd => by
    simp only [goOk, Bool.and_eq_true] at h ⊢
    simp only [calls, Bool.or_eq_false_iff] at hc
    simp only [dataOf] at hd
    exact ⟨⟨h.1.1, goOk_shift k h.1.2 hc.1 (by omega_using [hd])⟩, goOk_shift k h.2 hc.2 (by omega_using [hd])⟩
  | .loop b c, k, h, hc, hd => by
    simp only [goOk, Bool.and_eq_true] at h ⊢
    simp only [calls] at hc
    simp only [dataOf] at hd
    exact ⟨⟨h.1.1, goOk_shift k h.1.2 hc hd⟩, h.2⟩
  | .call .., _, _, hc, _ => nomatch hc
  | .icall .., _, _, hc, _ => nomatch hc
  | .frame i b j, k, h, hc, hd => by
    unfold goOk at h
    split at h <;> first
      | (rename_i e; cases e; done)
      | skip
    · rename_i n b₁ m e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp only [calls] at hc
      simp only [dataOf] at hd
      obtain ⟨⟨⟨rfl, -⟩, h₁⟩, h₂⟩ := h
      obtain rfl : n = 0 := by omega_using [h₁]
      simp only [goOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨trivial, trivial⟩, Nat.zero_le _⟩, goOk_shift _ h₂ hc (by omega_using [hd])⟩
    · cases h

/-- Code without data that calls nothing and leaves the link register alone. -/
theorem Exec.keepsLr {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    goOk 0 c = true → calls c = false → writesLr c = false → s'.gpr .x30 = s.gpr .x30 := by
  induction e with
  | @block is _ _ _ h =>
    intro _ _ hw
    refine Exec.gpr (c := .block is) (r := .x30) (fun i hi => ?_) (.block h) (.inl rfl)
    simp only [writesLr, List.any_eq_false] at hw
    exact Bool.eq_false_iff.mpr (hw i hi)
  | seq _ _ ih₁ ih₂ =>
    intro h hc hw
    simp only [goOk, Bool.and_eq_true] at h
    simp only [calls, writesLr, Bool.or_eq_false_iff] at hc hw
    exact (ih₂ h.1.2 hc.2 hw.2).trans (ih₁ h.1.1 hc.1 hw.1)
  | iteT _ _ ih =>
    intro h hc hw
    simp only [goOk, Bool.and_eq_true] at h
    simp only [calls, writesLr, Bool.or_eq_false_iff] at hc hw
    exact ih h.1.2 hc.1 hw.1
  | iteF _ _ ih =>
    intro h hc hw
    simp only [goOk, Bool.and_eq_true] at h
    simp only [calls, writesLr, Bool.or_eq_false_iff] at hc hw
    exact ih h.2 hc.2 hw.2
  | loopExit _ _ ih =>
    intro h hc hw
    simp only [goOk, Bool.and_eq_true] at h
    exact ih h.1.2 hc hw
  | loopNext _ _ _ ih₁ ih₂ =>
    intro h hc hw
    have h' := h
    simp only [goOk, Bool.and_eq_true] at h'
    exact (ih₂ h hc hw).trans (ih₁ h'.1.2 hc hw)
  | call => exact fun _ hc => nomatch hc
  | icall => exact fun _ hc => nomatch hc
  | icallNext => exact fun _ hc => nomatch hc
  | @frame i j b _ _ _ _ _ hp _ _ _ =>
    intro h
    unfold goOk at h
    split at h <;> first
      | (rename_i e; cases e; done)
      | skip
    · rename_i n b₁ m e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp only [isa, push] at hp
      split at hp <;> [rename_i hn; cases hp]
      have := hn.1; have := h.1.2; omega
    · cases h

theorem toGo_tight : ∀ {c : Prog isa} {k : Nat}, goOk k c = true → tight (toGo k c) = true
  | .block _, _, _ => rfl
  | .seq a b, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [toGo, tight, toGo_tight h.1.1, toGo_tight h.1.2, Bool.and_self]
  | .ite c a b, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [toGo, tight, toGo_tight h.1.2, toGo_tight h.2, Bool.and_self]
  | .loop b c, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [toGo, tight, toGo_tight h.1.2]
  | .frame i b j, k, h => by
    unfold goOk at h
    split at h <;> first
      | (rename_i e; cases e; done)
      | skip
    · rename_i n b₁ m e
      cases e
      simp only [Bool.and_eq_true] at h
      simp only [toGo, toGo_tight h.2]
    · cases h
  | .call n b, k, h => by
    rw [goOk_call, Bool.and_eq_true] at h
    rw [toGo_call]
    exact fn b h.2
  | .icall i n b nx, k, h => by
    rw [goOk_icall] at h
    simp only [Bool.and_eq_true] at h
    rw [toGo_icall]
    show (tight (goFn b) && tight (toGo k nx)) = true
    rw [fn b h.1.1.2, toGo_tight h.2]; rfl
where
  fn (b : Prog isa) (h : goFnOk b = true) : tight (goFn b) = true := by
    match b, goFn b, goFnShape h with
    | _, _, .two _ _ _ => rfl
    | _, _, .one _ _ => rfl
    | _, _, .leaf _ _ => rfl
    | b, _, .plain _ _ h₃ =>
      split
      · rfl
      · exact toGo_tight h₃

/-- A function's one frame, in Go's code, which keeps no data in it. -/
theorem SimX.frame {e : Bool} {R R' : Region} {d' : Bool} {c c' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {a a₀ : Addr}
    (hlo : lo + 8 ≤ a.toNat) (ha : a.toNat + 16 = a₀.toNat) (hp : a₀.toNat ≤ s.sp.toNat) (ht : tight c' = true)
    (h : SimX e false false R c c' s t lo a) : SimX true false d' R' c (goFrame 16 c') s t lo a₀ :=
  .lr (d := false) (by decide) (by omega_using [hlo]) ha hp nofun (.fp (z := false) hlo (by omega_using [ha, hp]) (fun h => nomatch h) ht h)

/-- And one with `n` bytes of data. -/
theorem SimX.frameData {R' : Region} {d' : Bool} {n : Nat} {c c' : Prog isa} {s : State} {t : List Leak} {lo : Nat} {a a₀ : Addr}
    (hn : n % 16 = 0) (h208 : n ≤ 208) (hlo : lo + 8 ≤ a.toNat) (ha : a.toNat + (n + 32) = a₀.toNat) (hp : a₀.toNat ≤ s.sp.toNat)
    (ht : tight c' = true) (h : SimX false false true ⟨a + BitVec.ofNat 64 16, n⟩ c c' s t lo a) :
    SimX true false d' R' c (goData n c') s t lo a₀ := by
  have hsz := a₀.isLt
  have h8 : 8 * (n / 8) = n := by omega_using [hn]
  have hz : SimX false true true ⟨a + BitVec.ofNat 64 16, 8 * (n / 8)⟩ c (.seq c' (.block (zeroAt 16 (n / 8)))) s t lo a :=
    .zeros (by omega_using [hlo]) (by decide) (by omega_using [h8, h208]) (by omega_using [h8, ha, hsz]) (by rw [h8]; exact h)
  rw [h8] at hz
  refine .lr (d := true) (by omega_using [hn, h208]) (by omega_using [hlo]) ha hp (fun _ => ⟨rfl, ?_, fun x hx => ?_⟩)
    (.fp hlo (by omega_using [ha, hp]) (fun _ => rfl) (by simp only [tight, ht, Bool.and_self]) hz)
  · refine Covers.of_sub fun r hr => ⟨_, List.mem_singleton_self _, 8, ?_⟩
    cases List.mem_singleton.mp hr
    exact ⟨by simp only [BitVec.add_assoc]; rfl, by show 8 + n ≤ n + 32 - 16; omega⟩
  · have hx : (x - (a + BitVec.ofNat 64 16)).toNat + 1 ≤ n := hx
    bv_omega

/-- What Go's code never has to fear of the code it stands for: that it writes the link
register, which Go's returns by. -/
theorem SimB.keepsLr {d : Bool} {R : Region} {c c' : Prog isa} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h₁ : goOk 0 c = true) (h₂ : calls c = false) (h₃ : writesLr c = false)
    (h : SimB d R c c' σ₀ t lo a) : SimX true false d R c c' σ₀ t lo a := by
  obtain ⟨t', n, h⟩ := h
  refine ⟨t', n, fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f m₀ W
  refine ⟨m₁, fun g V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h g V β hβ
  refine ⟨U, α, hα, fun τ w σ' hs hr hy e => ?_⟩
  obtain ⟨τ', e', hσ, he⟩ := h τ w σ' hs hy e
  refine ⟨τ', _, e', hσ.trans (State.lr_self _).symm, fun _ => ?_, he⟩
  have := VG.AArch64.Exec.keepsLr e h₁ h₂ h₃
  rw [hσ] at this
  exact this.trans hr

/-- The data of a function is in its frames. -/
theorem dataOf_le : ∀ {c : Prog isa} {k : Nat}, goOk k c = true → dataOf c ≤ 16 * c.aarch64Depth
  | .block _, _, _ => Nat.zero_le _
  | .seq x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    have h₁ := dataOf_le h.1.1
    have h₂ := dataOf_le h.1.2
    simp only [dataOf, Code.aarch64Depth]
    omega_using [h₁, h₂]
  | .ite _ x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    have h₁ := dataOf_le h.1.2
    have h₂ := dataOf_le h.2
    simp only [dataOf, Code.aarch64Depth]
    omega_using [h₁, h₂]
  | .loop b _, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    exact dataOf_le (c := b) (k := k) h.1.2
  | .call .., _, _ | .icall .., _, _ => Nat.zero_le _
  | .frame i b j, k, h => by
    unfold goOk at h
    split at h <;> rename_i e <;> cases e
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := dataOf_le (c := b) h.2
      simp only [dataOf, Code.aarch64Depth, Instr.frameUnits]
      omega_using [this, h.1.1.2]
    · cases h

/-- What the runs of `c` say of `toGo k c`, whose frames take 16 bytes more than those of `c` at most: those that hold
a return address below the data of a function that calls none. -/
def GoSim (c : Prog isa) : Prop := ∀ k : Nat, goOk k c = true → k % 8 = 0 → k ≤ 1024 → ∀ {lo : Nat} {a : Addr} {s s' : State} {t : List Leak},
  a.toNat + (16 + k) = s.sp.toNat → lo + 16 * c.aarch64Depth + 16 ≤ a.toNat + k → lo ≤ a.toNat → Exec isa c s t s' →
  SimB (dataOf c != 0) ⟨s.sp - BitVec.ofNat 64 k, k⟩ c (toGo k c) s t lo a

theorem GoSim.run {c : Prog isa} (h : GoSim c) {k : Nat} (hk : goOk k c = true) (h8 : k % 8 = 0) (h4 : k ≤ 1024)
    {lo : Nat} {a : Addr} {s s' : State} {t : List Leak} (ha : a.toNat + (16 + k) = s.sp.toNat)
    (hlo : lo + 16 * c.aarch64Depth + 16 ≤ a.toNat + k) (hl : lo ≤ a.toNat) (e : Exec isa c s t s') :
    SimB true ⟨a + BitVec.ofNat 64 16, k⟩ c (toGo k c) s t lo a := by
  have h := h k hk h8 h4 ha hlo hl e
  have : s.sp - BitVec.ofNat 64 k = a + BitVec.ofNat 64 16 := by have := s.sp.isLt; bv_omega
  rw [this] at h
  cases hd : dataOf c != 0 <;> rw [hd] at h
  · exact h.mono
  · exact h

theorem goFn_sim {b b' : Prog isa} (h : GoFn b b') (ih : ∀ b₁, sizeOf b₁ ≤ sizeOf b → GoSim b₁) {lo : Nat} {a : Addr} {s s' : State}
    {t : List Leak} (ha : a.toNat + 16 = s.sp.toNat) (hlo : lo + 16 * b.aarch64Depth + 16 ≤ a.toNat) (e : Exec isa b s t s') :
    ∃ R, SimX true false false R b b' s t lo a := by
  have hsz := s.sp.isLt
  have h16 : (s.sp - BitVec.ofNat 64 16).toNat = a.toNat := by
    rw [toNat_sub_ofNat' (by omega_using [ha])]; omega_using [ha]
  cases h with
  | @two b h₁ h₂ h₃ =>
    refine ⟨⟨0, 0⟩, .peel (by omega_using [hlo]) (by omega_using [ha]) nofun (fun {s₁ s₁' t₁} e₁ hs₁ => ?_) e⟩
    have hD := dataOf_le h₃
    rw [depth_framed, depth_framed] at hlo
    have ha₁ : (a - BitVec.ofNat 64 (dataOf b + 32)).toNat = a.toNat - (dataOf b + 32) := toNat_sub_ofNat' (by omega_using [hlo, hD])
    generalize a - BitVec.ofNat 64 (dataOf b + 32) = a₁ at ha₁
    have hs : s₁.sp.toNat = a.toNat := by rw [hs₁, h16]
    refine .frameData h₁ h₂ (a := a₁) (by omega_using [ha₁, hlo, hD]) (by omega_using [ha₁, hlo, hD]) (Nat.le_of_eq hs.symm) (toGo_tight h₃)
      (.peel (by omega_using [ha₁, hlo, hD]) (by omega_using [ha₁, hlo, hD, hs]) (fun _ x hx => ?_) (fun e₂ hs₂ => ?_) e₁)
    · have hx : (x - (a₁ + BitVec.ofNat 64 16)).toNat + 1 ≤ dataOf b := hx
      rw [hs]
      have := a.isLt; bv_omega
    · refine (GoSim.run (ih b (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega)) h₃ (by omega_using [h₁]) (by omega_using [h₂])
        ?_ (by omega_using [ha₁, hlo, hD]) (by omega_using [ha₁, hlo, hD]) e₂).toX
      rw [hs₂, toNat_sub_ofNat' (by omega_using [ha₁, hlo, hD, hs])]
      omega_using [ha₁, hlo, hD, hs]
  | @one b h₁ h₂ =>
    refine ⟨⟨0, 0⟩, .peel (by omega_using [hlo]) (by omega_using [ha]) nofun (fun {s₁ s₁' t₁} e₁ hs₁ => ?_) e⟩
    rw [depth_framed] at hlo
    have ha₁ : (a - BitVec.ofNat 64 16).toNat = a.toNat - 16 := toNat_sub_ofNat' (by omega_using [hlo])
    generalize a - BitVec.ofNat 64 16 = a₁ at ha₁
    have hs : s₁.sp.toNat = a.toNat := by rw [hs₁, h16]
    have := ih b (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) 0 h₂ rfl (Nat.zero_le _) (a := a₁) (lo := lo)
      (by omega_using [ha₁, hlo, hs]) (by omega_using [ha₁, hlo]) (by omega_using [ha₁, hlo]) e₁
    rw [show (dataOf b != 0) = false by rw [h₁]; rfl] at this
    exact .frame (a := a₁) (by omega_using [ha₁, hlo]) (by omega_using [ha₁, hlo]) (Nat.le_of_eq hs.symm) (toGo_tight h₂) this.toX
  | @leaf m is h₁ h₂ =>
    have hm : m % 16 = 0 := by
      obtain ⟨s₁, t₁, s₂, -, hp, -, -⟩ := frame_inv e
      simp only [isa, push] at hp
      split at hp <;> [rename_i hc; cases hp]
      exact hc.2.2.1
    simp only [Code.aarch64Depth, Instr.frameUnits, Nat.zero_add] at hlo
    have h₄ : 16 * (m / 16) = m := by omega_using [hm]
    have h8 : 8 * (m / 8) = m := by omega_using [hm]
    have ha₁ : (a - BitVec.ofNat 64 (m + 16)).toNat = a.toNat - (m + 16) := toNat_sub_ofNat' (by omega_using [hlo, h₄])
    generalize a - BitVec.ofNat 64 (m + 16) = a₁ at ha₁
    have hz := SimX.zeros (n := m / 8) (o := 8) (a := a₁) (lo := lo) (by omega_using [ha₁, hlo, h₄]) (by decide) (by omega_using [h8, h₂])
      (by omega_using [h8, ha₁, hlo, h₄, ha, hsz])
      (by rw [h8]; exact (SimB.leaf h₁ (by omega_using [h₂]) (by omega_using [ha₁, hlo, h₄]) (by omega_using [ha₁, hlo, h₄, ha]) e).toX)
    rw [h8] at hz
    refine ⟨⟨0, 0⟩, .lr (d := true) (a := a₁) (by omega_using [hm, h₂]) (by omega_using [ha₁, hlo, h₄]) (by omega_using [ha₁, hlo, h₄])
      (by omega_using [ha]) (fun _ => ⟨rfl, .refl _, fun x hx => ?_⟩) hz⟩
    have hx : (x - (a₁ + BitVec.ofNat 64 8)).toNat + 1 ≤ m := hx
    have := a.isLt
    bv_omega
  | plain h₁ h₂ h₃ =>
    by_cases hw : writesLr b = true
    · rw [ite_eq_left hw]
      have ha₁ : (a - BitVec.ofNat 64 16).toNat = a.toNat - 16 := toNat_sub_ofNat' (by omega_using [hlo])
      generalize a - BitVec.ofNat 64 16 = a₁ at ha₁
      have := ih b (Nat.le_refl _) 16 (goOk_shift 16 h₃ h₂ h₁) rfl (by decide) (a := a₁) (lo := lo)
        (by omega_using [ha₁, hlo, ha]) (by omega_using [ha₁, hlo]) (by omega_using [ha₁, hlo]) e
      rw [show (dataOf b != 0) = false by rw [h₁]; rfl] at this
      exact ⟨⟨0, 0⟩, .lr (d := false) (a := a₁) (by decide) (by omega_using [ha₁, hlo]) (by omega_using [ha₁, hlo]) (by omega_using [ha]) nofun this.toX⟩
    · rw [ite_eq_right hw]
      have := ih b (Nat.le_refl _) 0 h₃ rfl (Nat.zero_le _) (a := a) (lo := lo) ha (by omega_using [hlo]) (by omega_using [hlo]) e
      rw [show (dataOf b != 0) = false by rw [h₁]; rfl] at this
      exact ⟨_, this.keepsLr h₃ h₂ (Bool.eq_false_iff.mpr hw)⟩

theorem data_or {x y : Nat} (h : x = 0 ∨ y = 0) : (max x y != 0) = ((x != 0) || (y != 0)) := by
  rcases h with rfl | rfl
  · rw [Nat.zero_max]; rfl
  · rw [Nat.max_zero, show ((0 : Nat) != 0) = false from rfl, Bool.or_false]

theorem SimB.max {x y : Nat} {R : Region} {c c' : Prog isa} {σ₀ : State} {t : List Leak} {lo : Nat} {a : Addr}
    (h : SimB (x != 0) R c c' σ₀ t lo a) (hxy : x ≤ y) : SimB (y != 0) R c c' σ₀ t lo a := by
  by_cases hx : x = 0
  · subst hx; exact SimB.mono h
  · have hy : y ≠ 0 := by omega_using [hx, hxy]
    rw [show (x != 0) = true from bne_iff_ne.mpr hx] at h
    rw [show (y != 0) = true from bne_iff_ne.mpr hy]
    exact h

theorem goSim : ∀ c : Prog isa, GoSim c
  | .block is => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    exact .block h (by omega_using [h4]) (by omega_using [h8]) ha (by omega_using [hl])
  | .seq x y => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    simp only [goOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Code.aarch64Depth] at hlo
    cases e with
    | seq e₁ e₂ =>
      have hsp := (Exec.rdwr e₁).2.2
      have ih₁ := goSim x k h.1.1 h8 h4 ha (lo := lo) (by omega_using [hlo]) hl e₁
      have ih₂ := goSim y k h.1.2 h8 h4 (by rw [hsp]; exact ha) (lo := lo) (by omega_using [hlo]) hl e₂
      rw [hsp] at ih₂
      simp only [dataOf, toGo]
      rw [data_or h.2]
      exact .seq e₁ (h.2.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)) ih₁ ih₂
  | .ite c x y => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.aarch64Depth] at hlo
    cases e with
    | iteT _ e => exact .iteT h.1.1 ((goSim x k h.1.2 h8 h4 ha (by omega_using [hlo]) hl e).max (Nat.le_max_left ..))
    | iteF _ e => exact .iteF h.1.1 ((goSim y k h.2 h8 h4 ha (by omega_using [hlo]) hl e).max (Nat.le_max_right ..))
  | .loop b c => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    simp only [goOk, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Code.aarch64Depth] at hlo
    have hd : (dataOf b != 0) = false := by rw [h.2]; rfl
    show SimB (dataOf b != 0) _ _ _ _ _ _ _
    rw [hd]
    refine .loop h.1.1 (fun {s₁ s₁' t₁} e₁ hs₁ => ?_) e rfl rfl
    have := goSim b k h.1.2 h8 h4 (by rw [hs₁]; exact ha) hlo hl e₁
    rwa [hd, hs₁] at this
  | .frame i b j => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    unfold goOk at h
    split at h <;> first
      | (rename_i e; cases e; done)
      | skip
    · rename_i k _ _ n b₁ m he
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, -⟩, h₁⟩, h₂⟩ := h
      have hn : 0 < n ∧ n % 16 = 0 := by
        obtain ⟨s₁, t₁, s₂, -, hp, -, -⟩ := frame_inv e
        simp only [isa, push] at hp
        split at hp <;> [rename_i hc; cases hp]
        exact ⟨hc.1, hc.2.2.1⟩
      simp only [Code.aarch64Depth, Instr.frameUnits] at hlo
      have hsz := s.sp.isLt
      show SimB (n + dataOf b != 0) _ _ (toGo (k - n) b) _ _ _ _
      rw [show (n + dataOf b != 0) = true from bne_iff_ne.mpr (by omega_using [hn.1])]
      have hc : s.sp - BitVec.ofNat 64 n - BitVec.ofNat 64 (k - n) = s.sp - BitVec.ofNat 64 k := by bv_omega
      refine .data (R' := ⟨s.sp - BitVec.ofNat 64 k, k - n⟩) (d' := dataOf b != 0) rfl (by omega_using [ha, h₁]) (by omega_using [hl]) (fun x hx hx' => ?_)
        (fun x hx => ?_) (fun _ => .of_sub fun r hr => ⟨_, List.mem_singleton_self _, 0, ?_⟩) (.of_sub fun r hr => ⟨_, List.mem_singleton_self _, k - n, ?_⟩)
        (fun {s₁ s₁' t₁} e₁ hs₁ => ?_) e
      · show (x - (s.sp - BitVec.ofNat 64 k)).toNat + 1 ≤ k
        bv_omega
      · have hx : (x - (s.sp - BitVec.ofNat 64 k)).toNat + 1 ≤ k - n := hx
        refine ⟨?_, by bv_omega⟩
        show (x - (s.sp - BitVec.ofNat 64 k)).toNat + 1 ≤ k
        omega_using [hx]
      · cases List.mem_singleton.mp hr
        exact ⟨(BitVec.add_zero _).symm, by show 0 + (k - n) ≤ k; omega⟩
      · cases List.mem_singleton.mp hr
        exact ⟨by show s.sp - BitVec.ofNat 64 n = s.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 (k - n); bv_omega, by show k - n + n ≤ k; omega⟩
      · have := goSim b (k - n) h₂ (by omega_using [h8, hn.2, h₁]) (by omega_using [h4]) (a := a) (lo := lo)
          (by rw [hs₁, toNat_sub_ofNat' (by omega_using [ha, h₁])]; omega_using [ha, h₁]) (by omega_using [hlo, hn.2, h₁]) hl e₁
        rwa [hs₁, hc] at this
    · cases h
  | .call n b => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    rw [goOk_call, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [toGo_call]
    simp only [Code.aarch64Depth] at hlo
    cases e with
    | call hc e hr =>
      obtain ⟨R, h⟩ := goFn_sim (goFnShape h) (fun b₁ _ => goSim b₁) (lo := lo) (a := a) (by rw [(call_eq hc).2.2.1]; exact ha) hlo e
      exact .call hc h
  | .icall i n b nx => fun k h h8 h4 {lo a s s' t} ha hlo hl e => by
    rw [goOk_icall] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h₁⟩, h₂⟩, h₃⟩ := h
    rw [toGo_icall]
    simp only [Code.aarch64Depth] at hlo
    cases e with
    | icall hi hc e hr =>
      obtain ⟨R, h⟩ := goFn_sim (goFnShape h₁) (fun b₁ _ => goSim b₁) (lo := lo) (a := a) (by rw [(call_eq hc).2.2.1]; exact ha)
        (by omega_using [hlo]) e
      exact .icall h₂ hi hc h
    | @icallNext _ _ _ n₂ b₂ x₂ _ _ _ _ hi hne e =>
      exact .icallNext h₂ hi hne ⟨_, _, _, toGo_icall ..⟩ e (goSim (.icall i n₂ b₂ x₂) 0 h₃ h8 h4 ha (by omega_using [hlo]) hl e)
termination_by c => sizeOf c

end VG.AArch64
