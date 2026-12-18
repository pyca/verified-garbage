module

-- separate module: what the proofs of forsPk and xmssPk share

public import VerifiedGarbage.Proof.SlhDsa.Arm.Contracts
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Proof.Framework.Arm.Keep
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: what the proofs of verification's functions share

The proofs of `forsPk` and `xmssPk` (`Impl/SlhDsa/Arm/Verify.lean`) use:

* the parameter sets they are proven for (`VSet`), and the facts of them
  the proofs use (`VP`);
* two runs, each with its own invariants (`relSeq`, `relLoop`), a loop of one
  run (`wpLoop`), and a block that accesses no memory, which leaks nothing
  (`relNoMem`);
* parts of `scratch` (`in_scr`, `disj_scr`), bytes in pieces (`bytesAt_add`,
  `bytesAt_flat`, `chunk_bytesAt`, `drop_take_bytes`), and `Env` across a
  frame within `changes` (`env_changes`);
* a call of `thash4` on one lane (`tcall_wp`, `tcall_ct`): its arguments, and
  what the call gives and changes (`tch`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyBase

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall thashArgs)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.X25519.Arm (Rest)

/-! ## The parameter sets -/

/-- The parameter sets of the ARMv7 code. -/
abbrev VSet (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- What the proofs use of a parameter set. -/
structure VP (p : Params) : Prop where
  n : p.n = 16 ∨ p.n = 32
  len : p.len = 2 * p.n + 3
  lgw : p.lgw = 4
  fam : FamOk p
  a1 : 1 ≤ p.a
  a : p.a ≤ 14
  k1 : 1 ≤ p.k
  k : p.k ≤ 33
  md : p.mdLen = (p.k * p.a + 7) / 8
  ka : p.k * 2 ^ p.a ≤ 2 ^ 32
  hp1 : 1 ≤ p.hp
  hp : p.hp ≤ 9
  ah : p.a = 12 ∨ p.a = 6 ∨ p.a = 14

theorem VP.of {p : Params} (h : VSet p) : VP p := by
  have hf : Proof.SlhDsa.Fam7 p := by
    rcases h with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨?_, ?_, ?_, FamOk.of_fam7 hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases h with rfl | rfl | rfl | rfl <;> decide

variable {p : Params}

theorem VP.n32 (h : VP p) : p.n ≤ 32 := by rcases h.n with e | e <;> rw [e] <;> decide
theorem VP.n16 (h : VP p) : 16 ≤ p.n := by rcases h.n with e | e <;> rw [e] <;> decide
theorem VP.n4 (h : VP p) : p.n % 4 = 0 := by rcases h.n with e | e <;> rw [e] <;> decide
theorem VP.nn (h : VP p) : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by rcases h.n with e | e <;> simp [e]
theorem VP.nw (h : VP p) : 4 * (p.n / 4) = p.n := by rcases h.n with e | e <;> rw [e]
theorem VP.ka' (h : VP p) : p.k * 2 ^ p.a < 2 ^ 32 + 1 := Nat.lt_succ_of_le h.ka

/-! ## Two runs -/

/-- `c₁` then `c₂`, from states each satisfying a predicate of its own. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- A loop whose runs each keep an invariant of their own, at the same
measure, the condition after each pass being a function `cont` of it. -/
theorem relLoop {body : Prog isa} {c : Cond} {I₁ I₂ : Nat → State → Prop} {Q₁ Q₂ : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (hct : ∀ m, RelCT isa (fun a b => I₁ m a ∧ I₂ m b) body fun _ _ => True)
    (h₁ : ∀ m s, I₁ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₁ s') ∧ (cont m = true → g m < m ∧ I₁ (g m) s'))
    (h₂ : ∀ m s, I₂ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₂ s') ∧ (cont m = true → g m < m ∧ I₂ (g m) s'))
    (n : Nat) : RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body c) fun a b => Q₁ a ∧ Q₂ b :=
  RelCT.loop (fun m a b => I₁ m a ∧ I₂ m b) (fun m => RelCT.mono
    (RelCT.wp (hct m) fun a b h => ⟨h₁ m a h.1, h₂ m b h.2⟩) (fun _ _ h => h)
    fun a b ⟨_, ha, hb⟩ => ⟨by rw [ha.1, hb.1], fun hf => by
      rw [ha.1, Option.some.injEq] at hf; exact ⟨ha.2.1 hf, hb.2.1 hf⟩, fun ht => by
      rw [ha.1, Option.some.injEq] at ht; exact ⟨g m, (ha.2.2 ht).1, (ha.2.2 ht).2, (hb.2.2 ht).2⟩⟩) n

/-- The loop of such a run. -/
theorem wpLoop {body : Prog isa} {c : Cond} {I : Nat → State → Prop} {Q : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (h : ∀ m s, I m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q s') ∧ (cont m = true → g m < m ∧ I (g m) s'))
    (n : Nat) {s : State} (hs : I n s) : WP isa (.loop body c) s Q :=
  WP.loop (M := isa) I (fun m s hI => WP.mono (h m s hI) fun s' ⟨he, hq, hi⟩ => by
    cases hc : cont m
    · exact .inl ⟨by rw [he, hc], hq hc⟩
    · exact .inr ⟨by rw [he, hc], g m, (hi hc).1, (hi hc).2⟩) n s hs

/-- Two postconditions of the same code, which runs one way. -/
theorem WP.and {c : Prog isa} {s : State} {P Q : State → Prop} (h₁ : WP isa c s P) (h₂ : WP isa c s Q) :
    WP isa c s fun x => P x ∧ Q x := by
  obtain ⟨t, s', e, hp⟩ := h₁
  obtain ⟨t', s'', e', hq⟩ := h₂
  obtain ⟨rfl, rfl⟩ := Exec.det e e'
  exact ⟨t, s', e, hp, hq⟩

/-- `c₁` then `c₂` in two runs, from each run's correctness (`WP` of both):
after `c₁`, code without calls that writes only `ws`, each run is in a state
`c₂` takes to its postcondition, which differs from one of the start only in
`ws` (`Rest`). -/
theorem relSeqK {A₁ A₂ : State → Prop} {c₁ c₂ : Prog isa} {Q₁ Q₂ : State → Prop} {R : State → State → Prop}
    (ws : List Reg) (hk : writesOnly ws c₁ = true) (hn : c₁.noCalls = true)
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa (.seq c₁ c₂) a Q₁) (h₂ : ∀ b, A₂ b → WP isa (.seq c₁ c₂) b Q₂)
    (hr : RelCT isa (fun x y => (∃ a, A₁ a ∧ Rest ws a x ∧ WP isa c₂ x Q₁) ∧
      (∃ b, A₂ b ∧ Rest ws b y ∧ WP isa c₂ y Q₂)) c₂ R) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) R :=
  relSeq hct (fun a ha => WP.mono (WP.keep ws (WP.seq_iff.mp (h₁ a ha)) hk hn) fun _ ⟨hw, hr⟩ => ⟨a, ha, hr, hw⟩)
    (fun b hb => WP.mono (WP.keep ws (WP.seq_iff.mp (h₂ b hb)) hk hn) fun _ ⟨hw, hr⟩ => ⟨b, hb, hr, hw⟩) hr

/-- `c₁` then `c₂` in two runs, from each run's correctness, with a fact
`K` of each run's state after `c₁`. -/
theorem relSeqT {A₁ A₂ : State → Prop} {c₁ c₂ : Prog isa} {Q₁ Q₂ : State → Prop} {R : State → State → Prop}
    {K₁ K₂ : State → State → Prop} (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa (.seq c₁ c₂) a Q₁) (h₂ : ∀ b, A₂ b → WP isa (.seq c₁ c₂) b Q₂)
    (k₁ : ∀ a, A₁ a → WP isa c₁ a (K₁ a)) (k₂ : ∀ b, A₂ b → WP isa c₁ b (K₂ b))
    (hr : RelCT isa (fun x y => (∃ a, A₁ a ∧ K₁ a x ∧ WP isa c₂ x Q₁) ∧ (∃ b, A₂ b ∧ K₂ b y ∧ WP isa c₂ y Q₂))
      c₂ R) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) R :=
  relSeq hct (fun a ha => WP.mono (WP.and (WP.seq_iff.mp (h₁ a ha)) (k₁ a ha)) fun _ ⟨hw, hk⟩ => ⟨a, ha, hk, hw⟩)
    (fun b hb => WP.mono (WP.and (WP.seq_iff.mp (h₂ b hb)) (k₂ b hb)) fun _ ⟨hw, hk⟩ => ⟨b, hb, hk, hw⟩) hr

/-- A block that accesses no memory leaks nothing. -/
theorem execBlock_noMem {is : List Instr} (h : ∀ i ∈ is, ∀ s, addrs i s = []) :
    ∀ {s s' : State} {t : List Leak}, execBlock isa is s = some (s', t) → t = [] := by
  induction is with
  | nil => intro s s' t e; simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e; exact e.2.symm
  | cons i is ih =>
    intro s s' t e
    simp only [execBlock] at e
    split at e
    · cases e
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨s₂, t₂⟩, h₂, -, rfl⟩ := e
      rw [h i List.mem_cons_self s,
        ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) h₂]
      rfl

theorem relNoMem {is : List Instr} (h : ∀ i ∈ is, ∀ s, addrs i s = []) {P : State → State → Prop} :
    RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  rw [execBlock_noMem h e₁, execBlock_noMem h e₂]
  exact ⟨rfl, trivial⟩

theorem noMem_append {l₁ l₂ : List Instr} (h₁ : ∀ i ∈ l₁, ∀ s, addrs i s = []) (h₂ : ∀ i ∈ l₂, ∀ s, addrs i s = []) :
    ∀ i ∈ l₁ ++ l₂, ∀ s, addrs i s = [] := fun i hi =>
  (List.mem_append.mp hi).elim (h₁ i) (h₂ i)

theorem noMem_movI (d : Reg) (v : Nat) : ∀ i ∈ Impl.SlhDsa.Arm.movI d v, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.movI] at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl
  · split at hi
    · simp only [List.mem_singleton] at hi; subst hi; rfl
    · simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · rfl
      · split at hi
        · exact absurd hi List.not_mem_nil
        · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_lea (d b : Reg) (off : Nat) : ∀ i ∈ Impl.SlhDsa.Arm.lea d b off, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.lea] at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl
  · split at hi
    · simp only [List.mem_singleton] at hi; subst hi; rfl
    · rcases List.mem_append.mp hi with hi | hi
      · exact noMem_movI _ _ i hi s
      · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_args (o st len c : Nat) : ∀ i ∈ thashArgs o st len c, ∀ s, addrs i s = [] := by
  simp only [thashArgs]
  refine noMem_append (noMem_append (noMem_append (noMem_lea _ _ _) (noMem_movI _ _)) (noMem_movI _ _)) ?_
  intro i hi s; simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_mulN (n : Nat) (r : Reg) : ∀ i ∈ Impl.SlhDsa.Arm.mulN n r, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.mulN] at hi
  split at hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_addI (d : Reg) (v : Nat) (t : Reg) : ∀ i ∈ Impl.SlhDsa.Arm.addI d v t, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.addI] at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl
  · rcases List.mem_append.mp hi with hi | hi
    · exact noMem_movI _ _ i hi s
    · simp only [List.mem_singleton] at hi; subst hi; rfl

/-- A value below 256 is an immediate. -/
theorem enc_small {v : Nat} (h : v < 256) : encodable (BitVec.ofNat 32 v) = true := by
  have := encodable_chunk (c := v) (sh := 0) h rfl (by omega)
  rwa [Nat.pow_zero, Nat.mul_one] at this

/-- A conditional's condition is the Z flag. -/
theorem eval_eq (s : State) : isa.eval .eq s = some s.z := rfl
theorem eval_ne (s : State) : isa.eval .ne s = some !s.z := rfl

/-! ## `scratch` -/

theorem addr_toNat (x : BitVec 32) : (State.addr x).toNat = x.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega_using [this])

/-- `scratch` as a writable region. -/
theorem in_scr {wr : List Region} {S : BitVec 32} (h : (⟨State.addr S, 65536⟩ : Region) ∈ wr) {o n : Nat}
    (ho : o + n ≤ 65536) : InRegions wr (at' S o) n :=
  ⟨_, h, Offset.contains_base _ ho (by omega_using [ho])⟩

theorem in_scr' {s : State} {S : BitVec 32} (h : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr) {o n : Nat}
    (ho : o + n ≤ 65536) : InRegions (s.rd ++ s.wr) (at' S o) n :=
  inRegions_wr (in_scr h ho)

/-- Parts of `scratch` that do not overlap. -/
theorem disj_scr (S : BitVec 32) {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536)
    (h₂ : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Offset.disjoint _ h (by omega_using [h₁]) (by omega_using [h₂])

theorem sub_scr (S : BitVec 32) {o l o' l' : Nat} (h₁ : o' ≤ o) (h₂ : o + l ≤ o' + l') :
    Region.Sub ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Offset.sub _ h₁ h₂

theorem at0 (S : BitVec 32) : at' S 0 = State.addr S := BitVec.add_zero _

/-- A part of `scratch` is outside a region disjoint from it. -/
theorem disj_of_scr {S : BitVec 32} {R : Region} (h : R.Disjoint ⟨State.addr S, 65536⟩) {o l : Nat}
    (ho : o + l ≤ 65536) : R.Disjoint ⟨at' S o, l⟩ :=
  h.sub_right (by rw [← at0]; exact sub_scr S (Nat.zero_le _) (by omega_using [ho]))

/-! ## Bytes in pieces -/

theorem bytesAt_add (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, ofNat_add']

theorem bytesAt_flat (m : Mem) (a : Addr) (n : Nat) :
    ∀ L, bytesAt m a (L * n) = (List.range L).flatMap fun i => bytesAt m (a + BitVec.ofNat 64 (i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.add_mul, Nat.one_mul, bytesAt_add, bytesAt_flat m a n L, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem bytesAt_length (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem drop_take_bytes (m : Mem) (b : Addr) {L x y : Nat} (h : x + y ≤ L) :
    ((bytesAt m b L).drop x).take y = bytesAt m (b + BitVec.ofNat 64 x) y := by
  have hl : (((bytesAt m b L).drop x).take y).length = y := by
    simp only [List.length_take, List.length_drop, bytesAt_length]; omega_using [h]
  apply List.ext_getElem (by rw [hl, bytesAt_length])
  intro i h₁ _
  have hi : i < y := by rw [hl] at h₁; exact h₁
  simp only [List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [ofNat_add']

theorem chunk_bytesAt (m : Mem) (b : Addr) {L n j : Nat} (h : n * j + n ≤ L) :
    chunk (bytesAt m b L) n j = bytesAt m (b + BitVec.ofNat 64 (n * j)) n :=
  drop_take_bytes m b h

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 65536) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_frame hf hd (by omega_using [hn])

/-- Bytes of `scratch` a write elsewhere in it keeps. -/
theorem keepB {S : BitVec 32} {m m' : Mem} {y l : Nat} (hf : Frame [⟨at' S y, l⟩] m m') {x k : Nat}
    (h : x + k ≤ y ∨ y + l ≤ x) (hx : x + k ≤ 65536) (hy : y + l ≤ 65536) :
    bytesAt m' (at' S x) k = bytesAt m (at' S x) k :=
  bytesAt_keep hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr S h hx hy) (by omega)

/-- A write within a larger part of `scratch`. -/
theorem frame_widen {S : BitVec 32} {m m' : Mem} {x l y L : Nat} (hf : Frame [⟨at' S x, l⟩] m m') (h₁ : y ≤ x)
    (h₂ : x + l ≤ y + L) : Frame [⟨at' S y, L⟩] m m' :=
  hf.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sub_scr S h₁ h₂⟩

theorem frame_byte {rs : List Region} {m m' : Mem} (h : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 1⟩ r) : m' a = m a :=
  h a fun r hr => hd r hr a (Region.contains_self a 1)

theorem readW_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (Region.contains_self a 4) hd (by decide)

/-! ## `Env` across the changes -/

theorem laneTails_mem {S : BitVec 32} {r : Region} (h : r ∈ laneTails p S) :
    ∃ k < 4, r = ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ ∨
      r = ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ := by
  simp only [laneTails, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

/-- A part of `scratch` from `oA` on that is in no lane's tail is outside the changes, if it is not in
the parts below `oA` that change. -/
theorem changes_disj (hP : VP p) (S : BitVec 32) {o l : Nat}
    (hA : ∀ k < 4, o + l ≤ Layout.laneA k + p.n + 16 ∨ Layout.laneA k + Layout.strideA ≤ o)
    (hB : ∀ k < 4, o + l ≤ Layout.laneB k + p.n + 16 ∨ Layout.laneB k + Layout.strideB ≤ o)
    (hlo : Layout.oA ≤ o) (hhi : o + l ≤ Layout.oN) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hP.n32
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl))
  · rw [← at0]; exact disj_scr S (.inr (by simp only [workUsed, Layout.oA] at hlo ⊢; omega)) (by
      simp only [Layout.oN] at hhi; omega) (by simp only [workUsed]; omega)
  · exact disj_scr S (.inr (by simp only [Layout.oVars, Layout.frameLen, Layout.oA] at hlo ⊢; omega))
      (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · obtain ⟨k, hk, rfl | rfl⟩ := laneTails_mem hr
    · rcases hA k hk with h | h
      · exact disj_scr S (.inl h) (by simp only [Layout.oN] at hhi; omega)
          (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
      · exact disj_scr S (.inr (by simp only [Layout.laneA, Layout.oA, Layout.strideA] at h ⊢; omega))
          (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    · rcases hB k hk with h | h
      · exact disj_scr S (.inl h) (by simp only [Layout.oN] at hhi; omega)
          (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
      · exact disj_scr S (.inr (by simp only [Layout.laneB, Layout.oB, Layout.strideB] at h ⊢; omega))
          (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
  · exact disj_scr S (.inr (by simp only [Layout.oDigits, Layout.oA] at hlo ⊢; omega))
      (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.oDigits]; omega)
  · exact disj_scr S (.inl hhi) (by simp only [Layout.oN] at hhi; omega)
      (by simp only [Layout.oN, Layout.nodeSlots]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oN, Layout.oRoots, Layout.nodeSlots] at hhi ⊢; omega))
      (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
  · exact disj_scr S (.inr (by simp only [Layout.oMsg, Layout.oA] at hlo ⊢; omega))
      (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.oMsg]; omega)
  · exact disj_scr S (.inr (by simp only [Layout.oFidx, Layout.oA] at hlo ⊢; omega))
      (by simp only [Layout.oN] at hhi; omega) (by simp only [Layout.oFidx]; omega)

/-- A lane's `PK.seed` and `a16` are outside the changes. -/
theorem lane_disjA (hP : VP p) (S : BitVec 32) {k : Nat} (hk : k < 4) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S (Layout.laneA k), p.n + 16⟩ r := by
  have hn := hP.n32
  refine changes_disj hP S (fun k' hk' => ?_) (fun k' hk' => ?_) ?_ ?_ <;>
    simp only [Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB, Layout.oN] <;>
    omega

theorem lane_disjB (hP : VP p) (S : BitVec 32) {k : Nat} (hk : k < 4) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S (Layout.laneB k), p.n + 16⟩ r := by
  have hn := hP.n32
  refine changes_disj hP S (fun k' hk' => ?_) (fun k' hk' => ?_) ?_ ?_ <;>
    simp only [Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB, Layout.oN] <;>
    omega

/-- `oMid` is outside the changes. -/
theorem mid_changes (hP : VP p) (S : BitVec 32) : ∀ r ∈ changes p S, Region.Disjoint ⟨at' S Layout.oMid, 32⟩ r := by
  have hn := hP.n32
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl))
  · rw [← at0]; exact disj_scr S (.inr (by simp only [workUsed, Layout.oMid]; omega))
      (by simp only [Layout.oMid]; omega) (by simp only [workUsed]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oVars, Layout.oMid]; omega)) (by simp only [Layout.oMid]; omega)
      (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · obtain ⟨k, hk, rfl | rfl⟩ := laneTails_mem hr
    · exact disj_scr S (.inl (by simp only [Layout.laneA, Layout.oA, Layout.oMid]; omega))
        (by simp only [Layout.oMid]; omega) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    · exact disj_scr S (.inl (by simp only [Layout.laneB, Layout.oB, Layout.oMid]; omega))
        (by simp only [Layout.oMid]; omega) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oDigits, Layout.oMid]; omega)) (by simp only [Layout.oMid]; omega)
      (by simp only [Layout.oDigits]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oN, Layout.oMid]; omega)) (by simp only [Layout.oMid]; omega)
      (by simp only [Layout.oN, Layout.nodeSlots]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots, Layout.oMid]; omega))
      (by simp only [Layout.oMid]; omega) (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oMsg, Layout.oMid]; omega)) (by simp only [Layout.oMid]; omega)
      (by simp only [Layout.oMsg]; omega)
  · exact disj_scr S (.inl (by simp only [Layout.oFidx, Layout.oMid]; omega)) (by simp only [Layout.oMid]; omega)
      (by simp only [Layout.oFidx]; omega)

/-- `Env` is kept by what changes only `changes`. -/
theorem env_changes (hP : VP p) {m m' : Mem} {S : BitVec 32} {pk a : List Byte} (hE : Env p m S pk a)
    (hf : Frame (changes p S) m m') : Env p m' S pk a := by
  have hn := hP.n32
  have split : ∀ o, bytesAt m' (at' S o) (p.n + 16) = bytesAt m (at' S o) (p.n + 16) →
      bytesAt m' (at' S o) p.n = bytesAt m (at' S o) p.n ∧
        bytesAt m' (at' S (o + p.n)) 16 = bytesAt m (at' S (o + p.n)) 16 := fun o h => by
    rw [bytesAt_add, bytesAt_add m] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [bytesAt_length, bytesAt_length])
    exact ⟨h₁, by rw [at'_add]; exact h₂⟩
  have kA := fun k (hk : k < 4) => split _ (bytesAt_keep hf (lane_disjA hP S hk) (by omega))
  have kB := fun k (hk : k < 4) => split _ (bytesAt_keep hf (lane_disjB hP S hk) (by omega))
  exact ⟨fun k hk => (kA k hk).1.trans (hE.seedA k hk), fun k hk => (kB k hk).1.trans (hE.seedB k hk),
    fun k hk => (kA k hk).2.trans (hE.adrsA k hk), fun k hk => (kB k hk).2.trans (hE.adrsB k hk),
    mid_frame hE.mid hf (mid_changes hP S)⟩

theorem env_pk_len {m : Mem} {S : BitVec 32} {pk a : List Byte} (hE : Env p m S pk a) : pk.length = p.n := by
  rw [← hE.seedA 0 (by decide), bytesAt_length]

theorem env_a_len {m : Mem} {S : BitVec 32} {pk a : List Byte} (hE : Env p m S pk a) : a.length = 16 := by
  rw [← hE.adrsA 0 (by decide), bytesAt_length]

/-- `Env` fixes `PK.seed` and `a16`. -/
theorem env_unique {m : Mem} {S : BitVec 32} {pk a pk' a' : List Byte} (h : Env p m S pk a)
    (h' : Env p m S pk' a') : pk = pk' ∧ a = a' :=
  ⟨(h.seedA 0 (by decide)).symm.trans (h'.seedA 0 (by decide)),
    (h.adrsA 0 (by decide)).symm.trans (h'.adrsA 0 (by decide))⟩

/-! ## A call of `thash4` on one lane -/

/-- What `thash4` changes, on the lanes at `o` of `stride` bytes. -/
def tch (n : Nat) (S : BitVec 32) (o st : Nat) : List Region :=
  (List.range 4).map (fun k => (⟨at' S (o + k * st + n + 32), n⟩ : Region)) ++ [⟨at' S 0, workUsed⟩]

theorem tch_mem {n : Nat} {S : BitVec 32} {o st : Nat} {r : Region} (h : r ∈ tch n S o st) :
    (∃ k < 4, r = ⟨at' S (o + k * st + n + 32), n⟩) ∨ r = ⟨at' S 0, workUsed⟩ := by
  simp only [tch, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h
  rcases h with ⟨k, hk, rfl⟩ | rfl
  · exact .inl ⟨k, hk, rfl⟩
  · exact .inr rfl

/-- A part of `scratch` outside `thash4`'s changes. -/
theorem tch_disj {n : Nat} (S : BitVec 32) {o st x l : Nat} (hw : workUsed ≤ x) (hx : x + l ≤ 65536)
    (hol : o + 4 * st ≤ 65536) (hno : n + 32 + n ≤ st)
    (hk : ∀ k < 4, x + l ≤ o + k * st + n + 32 ∨ o + k * st + n + 32 + n ≤ x) :
    ∀ r ∈ tch n S o st, Region.Disjoint ⟨at' S x, l⟩ r := by
  intro r hr
  rcases tch_mem hr with ⟨k, hk', rfl⟩ | rfl
  · have hks : k * st + st ≤ 4 * st := by
      have := Nat.mul_le_mul_right st (show k + 1 ≤ 4 by omega); rw [Nat.succ_mul] at this; exact this
    exact disj_scr S (hk k hk') hx (by omega)
  · exact disj_scr S (.inr (by omega)) hx (by simp only [workUsed]; omega)

theorem toNat32 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The registers a callee keeps are none of the argument and scratch registers. -/
theorem pres_ne : ∀ r ∈ preserved, r ≠ .r0 ∧ r ≠ .r1 ∧ r ≠ .r2 ∧ r ≠ .r3 ∧ r ≠ .r12 := by decide

/-- What `thash4`'s arguments leave. -/
structure TA (S : BitVec 32) (o st len : Nat) (t u : State) : Prop where
  r0 : u.gpr .r0 = S + BitVec.ofNat 32 o
  r1 : u.gpr .r1 = BitVec.ofNat 32 st
  r2 : u.gpr .r2 = BitVec.ofNat 32 len
  r3 : u.gpr .r3 = BitVec.ofNat 32 1
  other : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → u.gpr r = t.gpr r
  mem : u.mem = t.mem
  keep : Keep t u

theorem targs_wp {S : BitVec 32} {o st len : Nat} {t : State} (h4 : t.gpr .r4 = S) :
    WP isa (.block (thashArgs o st len 1)) t (TA S o st len t) := by
  simp only [thashArgs, List.append_assoc]
  refine lea_ok (.inl (by decide)) fun s₁ u₁ => movI_ok fun s₂ u₂ => movI_ok fun s₃ u₃ => ?_
  refine wp_mov (eval_imm (by decide)) fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_, u₄.gpr, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₄.other _ (by decide), u₃.gpr]
  · intro r h0 h1 h2 h3
    rw [u₄.other _ h3, u₃.other _ h2, u₂.other _ h1, u₁.other _ h0]
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  · exact (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))

/-- The regions a call of `thash4` on the lanes at `o` is given. -/
def twr (S : BitVec 32) (o st : Nat) : List Region := [⟨at' S o, 4 * st⟩, ⟨State.addr S, workLen⟩]

section
variable {o st len : Nat} (ho : Layout.workLen ≤ o) (hol : o + 4 * st ≤ 65536) (hlp : 0 < len)
  (hlm : len % 8 = 0) (hll : len ≤ st) (hno : p.n + 32 + p.n ≤ st) (hlo : (famOf p).LenOk p.n len)
  {S : BitVec 32} (hfit : S.toNat + 65536 ≤ 2 ^ 32)
include ho hol hlp hlm hll hno hlo hfit

/-- `thash4`'s precondition, from its arguments. -/
theorem tpre {t u : State} (h4 : t.gpr .r4 = S) (hw : (⟨State.addr S, 65536⟩ : Region) ∈ t.wr)
    (hu : TA S o st len t u) :
    Thash4Pre (famOf p) p.n (u.callEntry.withRegions [] (twr S o st)) ∧
      Covers ([] ++ twr S o st) (u.rd ++ u.wr) ∧ Covers (twr S o st) u.wr := by
  have hst : st < 2 ^ 32 := by omega
  have hl32 : len < 2 ^ 32 := by omega
  have eA : State.addr (S + BitVec.ofNat 32 o) = at' S o := addr_at' (by omega)
  have eT : (S + BitVec.ofNat 32 o).toNat = S.toNat + o := by
    rw [BitVec.toNat_add, toNat32 (by omega), Nat.mod_eq_of_lt (by omega)]
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (twr S o st)).gpr r = u.gpr r :=
    fun r h => State.callEntry_gpr u h
  have g0 := g .r0 (by decide)
  have g1 := g .r1 (by decide)
  have g2 := g .r2 (by decide)
  have g3 := g .r3 (by decide)
  have g4 := g .r4 (by decide)
  rw [hu.r0] at g0
  rw [hu.r1] at g1
  rw [hu.r2] at g2
  rw [hu.r3] at g3
  rw [hu.other _ (by decide) (by decide) (by decide) (by decide), h4] at g4
  have cov : Covers (twr S o st) u.wr := by
    refine Covers.of_sub fun r hr => ⟨_, by rw [hu.keep.wr]; exact hw, ?_⟩
    simp only [twr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨o, rfl, by omega⟩
    · exact ⟨0, (BitVec.add_zero _).symm, by simp only [workLen]; omega⟩
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Covers.right cov, cov⟩
  · simp only [State.withRegions_wr]; rw [g0, g1, g4, toNat32 hst, eA]; rfl
  · rw [g0, g1, g4, toNat32 hst, eA, ← at0]
    exact disj_scr S (.inr (by simp only [workLen, Layout.workLen] at ho ⊢; omega)) (by omega)
      (by simp only [workLen]; omega)
  · rw [g0, g1, toNat32 hst, eT]; omega
  · rw [g4]; simp only [workLen]; omega
  · rw [g2, toNat32 hl32]; exact hlp
  · rw [g2, toNat32 hl32]; exact hlm
  · rw [g2, g1, toNat32 hl32, toNat32 hst]; exact hll
  · rw [g1, toNat32 hst]; exact hno
  · rw [g3]; decide
  · rw [g3]; decide
  · rw [g2, toNat32 hl32]; exact hlo

/-- A call of `thash4` on lane 0 of the lanes at `o`, from `scratch` in `r4`:
what it keeps, what it changes, and its output. -/
theorem tcall_wp0 (T : Thash4Impl p.family p.n) (name : String) {t : State} (h4 : t.gpr .r4 = S)
    (hw : (⟨State.addr S, 65536⟩ : Region) ∈ t.wr) {Q : State → Prop}
    (k : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r) →
      Frame (tch p.n S o st) t.mem t'.mem →
      ((famOf p).Mid (bytesAt t.mem (at' S Layout.oMid) 32) (bytesAt t.mem (at' S o) p.n) →
        bytesAt t'.mem (at' S (o + p.n + 32)) p.n =
          (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S o) len) p.n) → Q t') :
    WP isa (thashCall name T.code o st len 1) t Q := by
  have hst : st < 2 ^ 32 := by omega
  have hl32 : len < 2 ^ 32 := by omega
  have eA : State.addr (S + BitVec.ofNat 32 o) = at' S o := addr_at' (by omega)
  unfold thashCall
  refine WP.seq (WP.mono (targs_wp h4) fun u hu => ?_)
  obtain ⟨hpre, hc, hcw⟩ := tpre ho hol hlp hlm hll hno hlo hfit h4 hw hu
  refine WP.callCalls T.verified.1 hpre hc hcw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) T.noFrames
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (twr S o st)).gpr r = u.gpr r :=
    fun r h => State.callEntry_gpr u h
  have g0 := g .r0 (by decide)
  have g1 := g .r1 (by decide)
  have g2 := g .r2 (by decide)
  have g3 := g .r3 (by decide)
  have g4 := g .r4 (by decide)
  rw [hu.r0] at g0
  rw [hu.r1] at g1
  rw [hu.r2] at g2
  rw [hu.r3] at g3
  rw [hu.other _ (by decide) (by decide) (by decide) (by decide), h4] at g4
  have hout : ∀ j, outAt (u.callEntry.withRegions [] (twr S o st)) p.n j = at' S (o + j * st + p.n + 32) := by
    intro j
    simp only [outAt, laneAt]
    rw [g0, g1, toNat32 hst, show at' (S + BitVec.ofNat 32 o) (j * st) = at' S o + BitVec.ofNat 64 (j * st) from
      congrArg (· + BitVec.ofNat 64 (j * st)) eA, ofNat_add', ofNat_add',
      show o + (j * st + (p.n + 32)) = o + j * st + p.n + 32 by omega]
  obtain ⟨hb, hf⟩ := hpost
  simp only [State.withRegions_mem, State.callEntry_mem] at hb hf
  rw [hu.mem] at hf
  refine k s' (by rw [hrd, hu.keep.rd]) (by rw [hwr, hu.keep.wr]) (by rw [hsp, hu.keep.sp])
    (fun r hr hlr => by
      obtain ⟨n0, n1, n2, n3, -⟩ := pres_ne r hr
      rw [hpres r hr hlr, hu.other r n0 n1 n2 n3]) ?_ ?_
  · have e : thash4Changes p.n (u.callEntry.withRegions [] (twr S o st)) = tch p.n S o st := by
      simp only [thash4Changes, tch, hout, g4, at0]
    rw [e] at hf; exact hf
  · intro hm
    have := hb (by simp only [midAt, key, State.withRegions_mem, State.callEntry_mem, hu.mem]; rw [g4, g0, eA]; exact hm)
      0 (by rw [g3]; decide)
    rw [hout] at this
    simp only [Nat.zero_mul, Nat.add_zero] at this
    rw [this]
    simp only [key, msg, laneAt, State.withRegions_mem, State.callEntry_mem, hu.mem, g0, g2, toNat32 hl32,
      Nat.zero_mul, at0, eA]

/-- A call of `thash4` on lane 0 of the lanes at `o`, from `scratch` in `r4`,
with what the family needs at `oMid`: what it keeps, what it changes, and
its output. -/
theorem tcall_wp (T : Thash4Impl p.family p.n) (name : String) {t : State} (h4 : t.gpr .r4 = S)
    (hw : (⟨State.addr S, 65536⟩ : Region) ∈ t.wr)
    (hmid : (famOf p).Mid (bytesAt t.mem (at' S Layout.oMid) 32) (bytesAt t.mem (at' S o) p.n)) {Q : State → Prop}
    (k : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r) →
      Frame (tch p.n S o st) t.mem t'.mem →
      bytesAt t'.mem (at' S (o + p.n + 32)) p.n =
        (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S o) len) p.n → Q t') :
    WP isa (thashCall name T.code o st len 1) t Q :=
  tcall_wp0 ho hol hlp hlm hll hno hlo hfit T name h4 hw fun t' h₁ h₂ h₃ h₄ h₅ h₆ => k t' h₁ h₂ h₃ h₄ h₅ (h₆ hmid)

/-- What a call of `thash4` keeps. -/
def TKeep (t t' : State) : Prop :=
  t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧ ∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r

theorem tcall_keep (T : Thash4Impl p.family p.n) (name : String) {t : State} (h4 : t.gpr .r4 = S)
    (hw : (⟨State.addr S, 65536⟩ : Region) ∈ t.wr) :
    WP isa (thashCall name T.code o st len 1) t (TKeep t) :=
  tcall_wp0 ho hol hlp hlm hll hno hlo hfit T name h4 hw fun _ h₁ h₂ h₃ h₄ _ _ => ⟨h₁, h₂, h₃, h₄⟩

/-- A call of `thash4` on lane 0 of the lanes at `o`, in two runs with
`scratch` in `r4` and the same stack pointer. -/
theorem tcall_ct (T : Thash4Impl p.family p.n) (name : String) {A₁ A₂ : State → Prop}
    (h₁ : ∀ a, A₁ a → a.gpr .r4 = S ∧ (⟨State.addr S, 65536⟩ : Region) ∈ a.wr)
    (h₂ : ∀ b, A₂ b → b.gpr .r4 = S ∧ (⟨State.addr S, 65536⟩ : Region) ∈ b.wr)
    (hsp : ∀ a b, A₁ a → A₂ b → a.sp = b.sp) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (thashCall name T.code o st len 1) fun _ _ => True := by
  unfold thashCall
  refine relSeq (B₁ := fun u => ∃ a, A₁ a ∧ TA S o st len a u) (B₂ := fun u => ∃ b, A₂ b ∧ TA S o st len b u)
    (relNoMem (noMem_args _ _ _ _)) (fun a ha => WP.mono (targs_wp (h₁ a ha).1) fun u hu => ⟨a, ha, hu⟩)
    (fun b hb => WP.mono (targs_wp (h₂ b hb).1) fun u hu => ⟨b, hb, hu⟩) ?_
  refine RelCT.call T.verified.1 T.verified.2.1 [] (twr S o st) fun u v ⟨⟨a, ha, hu⟩, ⟨b, hb, hv⟩⟩ => ?_
  obtain ⟨p₁, c₁, w₁⟩ := tpre ho hol hlp hlm hll hno hlo hfit (h₁ a ha).1 (h₁ a ha).2 hu
  obtain ⟨p₂, c₂, w₂⟩ := tpre ho hol hlp hlm hll hno hlo hfit (h₂ b hb).1 (h₂ b hb).2 hv
  have g : ∀ (w : State) r, r ∉ linkRegs → (w.callEntry.withRegions [] (twr S o st)).gpr r = w.gpr r :=
    fun w r h => State.callEntry_gpr w h
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [g _ _ (by decide), g _ _ (by decide), hu.r0, hv.r0]
  · rw [g _ _ (by decide), g _ _ (by decide), hu.r1, hv.r1]
  · rw [g _ _ (by decide), g _ _ (by decide), hu.r2, hv.r2]
  · rw [g _ _ (by decide), g _ _ (by decide), hu.r3, hv.r3]
  · rw [g _ _ (by decide), g _ _ (by decide), hu.other _ (by decide) (by decide) (by decide) (by decide),
      hv.other _ (by decide) (by decide) (by decide) (by decide), (h₁ a ha).1, (h₂ b hb).1]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.keep.sp, hv.keep.sp, hsp a b ha hb]

end

/-! ## A lane's message -/

/-- A lane's message, `PK.seed ‖ ADRS ‖ M`, from its parts: `PK.seed`, the
tree's `a16`, the address's four fields. -/
theorem lane_msg {m : Mem} {S : BitVec 32} {L n len : Nat} {pk a : List Byte} {ty w₁ w₂ w₃ : Nat}
    (hpk : bytesAt m (at' S L) n = pk) (ha : bytesAt m (at' S (L + n)) 16 = a)
    (h₁ : bytesAt m (at' S (L + n + 16)) 4 = toByte ty 4) (h₂ : bytesAt m (at' S (L + n + 20)) 4 = toByte w₁ 4)
    (h₃ : bytesAt m (at' S (L + n + 24)) 4 = toByte w₂ 4) (h₄ : bytesAt m (at' S (L + n + 28)) 4 = toByte w₃ 4) :
    bytesAt m (at' S L) (n + 32 + len) = pk ++ adrsOf a ty w₁ w₂ w₃ ++ bytesAt m (at' S (L + n + 32)) len := by
  rw [show n + 32 + len = n + 16 + 4 + 4 + 4 + 4 + len by omega]
  simp only [bytesAt_add, ← at'_add]
  rw [hpk, ha, show L + (n + 16) = L + n + 16 by omega, h₁, show L + (n + 16 + 4) = L + n + 20 by omega, h₂,
    show L + (n + 16 + 4 + 4) = L + n + 24 by omega, h₃, show L + (n + 16 + 4 + 4 + 4) = L + n + 28 by omega, h₄,
    show L + (n + 16 + 4 + 4 + 4 + 4) = L + n + 32 by omega]
  simp only [Proof.SlhDsa.adrsOf, List.append_assoc]

end VG.Proof.SlhDsa.Arm.VerifyBase
