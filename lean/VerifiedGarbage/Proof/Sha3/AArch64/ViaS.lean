module

public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Proof.Sha3.AArch64.ViaD8At
public import VerifiedGarbage.Proof.Framework.AArch64.MemIn
public import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipe
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Code that calls functions by addresses in its caller's frame

A generator makes a function's code in two forms: calling the functions `L`
lists by name, or (`callAs`) by the addresses its caller's frame holds (`SL`),
which lie outside every region the code may write. `Via` relates the two forms. Code changes memory only within its writable
regions and below its stack pointer (`Exec.memOff`), so the addresses are
there at each call, whatever registers the code and its callees use: each run
of `c` is one of `c` made so, from the same state to the same state, and two
runs of `c` that leak the same are two that leak the same made so
(`Exec.toSL`).
-/

-- separate module: the framework for any caller of functions by addresses in its frame

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.AArch64.Residue VG.Impl.Sha3.AArch64

abbrev pushBytes := VG.Impl.Sha3.AArch64.frameBytes

/-- `Via L d c c'`: the two forms of a generator's code (`callAs`): `c'` is
`c` with calls of the functions `L` lists by name made calls by their
addresses, `d` bytes above `sp`. A function that calls them, so of another code,
may have another name. -/
inductive Via (L : List String) : Nat → Prog isa → Prog isa → Prop
  | refl {d c} : Via L d c c
  | seq {d a a' b b'} : Via L d a a' → Via L d b b' → Via L d (.seq a b) (.seq a' b')
  | ite {d cd a a' b b'} : Via L d a a' → Via L d b b' → Via L d (.ite cd a b) (.ite cd a' b')
  | loop {d cd b b'} : Via L d b b' → Via L d (.loop b cd) (.loop b' cd)
  | call {d m m' b b'} : Via L d b b' → Via L d (.call m b) (.call m' b')
  | frame {d i b b' j} (h : Via L (d + pushBytes i) b b') (hi : fixedFrame i = true := by decide) :
      Via L d (.frame i b j) (.frame i b' j)
  | byAddr {d m b k} : L[k]? = some m → Via L d (.call m b) (callS (d + 8 * k) m b)

abbrev Code.viaSAt := VG.Impl.Sha3.AArch64.viaSAt

theorem via_viaSAt (L : List String) {f : Nat → String → String} :
    ∀ (c : Prog isa) (d : Nat), Via L d c (viaSAt L d c f)
  | .block _, _ => .refl
  | .seq a b, d => .seq (via_viaSAt L a d) (via_viaSAt L b d)
  | .ite _ a b, d => .ite (via_viaSAt L a d) (via_viaSAt L b d)
  | .loop b _, d => .loop (via_viaSAt L b d)
  | .call m b, d => by
    simp only [viaSAt]
    split
    · rename_i h
      have hm : m ∈ L := by simpa using h
      exact .byAddr (by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf])
    · exact .call (via_viaSAt L b d)
  | .frame i b _, d => by
    simp only [viaSAt]
    split
    · exact .frame (via_viaSAt L b (d + pushBytes i)) ‹_›
    · exact .refl
  | .icall .., _ => .refl

theorem Via.depth {L : List String} {d : Nat} {c c' : Prog isa} (h : Via L d c c') :
    c'.aarch64Depth = c.aarch64Depth := by
  induction h with
  | refl => rfl
  | seq _ _ iha ihb | ite _ _ iha ihb => simp only [Code.aarch64Depth, iha, ihb]
  | loop _ ih | call _ ih | frame _ _ ih => simp only [Code.aarch64Depth, ih]
  | byAddr _ => simp only [callS, Code.aarch64Depth, Nat.zero_max, Nat.max_zero]

/-- Every instruction of the code that calls by the addresses meets `p` if the code's do. -/
theorem recAll_viaSAt {L : List String} {f : Nat → String → String} {p : Instr → Bool}
    (hp : ∀ off, p (.ldrSp .x16 off) = true) (hb : p (.blr .x16) = true) :
    ∀ {c : Prog isa} {d : Nat}, recAll p c = true → recAll p (viaSAt L d c f) = true
  | .block _, _, h => h
  | .seq _ _, _, h => by
    rw [recAll, Bool.and_eq_true] at h
    rw [viaSAt, recAll, recAll_viaSAt hp hb h.1, recAll_viaSAt hp hb h.2]; rfl
  | .ite _ _ _, _, h => by
    rw [recAll, Bool.and_eq_true] at h
    rw [viaSAt, recAll, recAll_viaSAt hp hb h.1, recAll_viaSAt hp hb h.2]; rfl
  | .loop _ _, _, h => by
    rw [recAll] at h
    rw [viaSAt, recAll]; exact recAll_viaSAt hp hb h
  | .call _ _, _, h => by
    rw [recAll] at h
    rw [viaSAt]
    split
    · simp only [callS, recAll, Code.allInstrs, hp, hb, h, Bool.and_self]
    · rw [recAll]; exact recAll_viaSAt hp hb h
  | .frame i b j, d, h => by
    rw [viaSAt]
    split
    · unfold recAll at h
      split at h <;> rename_i e <;> cases e
      · exact (Scrub.recAll_framed _).trans (recAll_viaSAt hp hb h)
      · rw [Bool.and_eq_true, Bool.and_eq_true] at h
        exact recAll_frame h.1.1 (recAll_viaSAt hp hb h.1.2) h.2
    · exact h
  | .icall _ _ _ _, _, h => h

/-- The functions the code that calls by the addresses calls indirectly. -/
theorem inames_viaSAt {L : List String} {f : Nat → String → String} :
    ∀ {c : Prog isa} {d : Nat}, ∀ m ∈ Scrub.inames (viaSAt L d c f), m ∈ Scrub.inames c ∨ m ∈ L
  | .block _, _, _, h => .inl h
  | .seq _ _, _, _, h | .ite _ _ _, _, _, h => by
    rw [viaSAt, Scrub.inames, List.mem_append] at h
    rw [Scrub.inames, List.mem_append]
    rcases h with h | h
    · exact (inames_viaSAt _ h).imp .inl id
    · exact (inames_viaSAt _ h).imp .inr id
  | .loop _ _, _, _, h => by
    rw [viaSAt, Scrub.inames] at h
    rw [Scrub.inames]; exact inames_viaSAt _ h
  | .call m _, _, _, h => by
    rw [viaSAt] at h
    rw [Scrub.inames]
    split at h
    · rename_i hm
      simp only [callS, Scrub.inames, List.nil_append, List.append_nil, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr (by simpa using hm)
      · exact .inl h
    · rw [Scrub.inames] at h; exact inames_viaSAt _ h
  | .frame _ _ _, _, _, h => by
    rw [viaSAt] at h
    split at h
    · rw [Scrub.inames] at h ⊢; exact inames_viaSAt _ h
    · exact .inl h
  | .icall _ _ _ _, _, _, h => .inl h

/-! ## Memory outside the regions and above the stack pointer -/

theorem execBlock_memOff : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → MemOff s.wr s.mem s'.mem ∧ s'.wr = s.wr
  | [], s, s', t, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨fun _ _ => rfl, rfl⟩
  | i :: is, s, s', t, h => by
    simp only [execBlock, isa] at h
    cases he : exec i s with
    | none => rw [he] at h; cases h
    | some s₁ =>
      rw [he] at h
      obtain ⟨⟨a, r⟩, ha, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      obtain ⟨m', e', -, hw, -, -, ho⟩ := exec_in (m := s.mem) (fun _ _ => rfl) he
      rw [show s.withM s.mem = s from rfl, he, Option.some.injEq] at e'
      have hm : s₁.mem = m' := by rw [e']
      obtain ⟨o, w⟩ := execBlock_memOff ha
      rw [hw] at o w
      exact ⟨fun x hx => by have := ho x hx; rw [← hm] at this; exact this.trans (o x hx), w⟩

/-- What a push does: the frame's region starts `k` bytes above the new `sp`
(16 for a frame record, which the code may not access). -/
theorem push_spec {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (hi : fixedFrame i = true) :
    pushBytes i ≤ s.sp.toNat ∧ s₁.sp = s.sp - BitVec.ofNat 64 (pushBytes i) ∧
      (∃ k ≤ pushBytes i, s₁.wr =
        ⟨s.sp - BitVec.ofNat 64 (pushBytes i) + BitVec.ofNat 64 k, pushBytes i - k⟩ :: s.wr) ∧ s₁.rd = s.rd ∧
      s₁.syms = s.syms ∧ MemOff [⟨s.sp - BitVec.ofNat 64 (pushBytes i), pushBytes i⟩] s.mem s₁.mem := by
  cases isPush h <;> simp only [isa, push] at h
  case allocDyn | strLrPre | sturFp => simp only [fixedFrame, Bool.false_eq_true] at hi
  case alloc b =>
    split at h <;> cases h
    rename_i hb
    exact ⟨hb.2.2.2, rfl, ⟨0, Nat.zero_le _, by rw [BitVec.add_zero]; rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  case push r =>
    split at h <;> cases h
    rename_i hb
    refine ⟨hb, rfl, ⟨0, Nat.zero_le _, by rw [BitVec.add_zero]; rfl⟩, rfl, rfl, ?_⟩
    exact memOff_write_in ⟨_, List.mem_singleton_self _, by
      simp [Region.Contains, pushBytes, frameBytes]⟩ _ _
  case pushPair t1 t2 b =>
    split at h <;> cases h
    rename_i hb
    obtain ⟨k, n, hk, hr, -⟩ := pairRegion_eq t1 (s.sp - BitVec.ofNat 64 b) hb.1
    refine ⟨hb.2.2.2, rfl, ⟨k, Nat.le.intro hk, congrArg (· :: s.wr) (hr.trans ?_)⟩, rfl, rfl, ?_⟩
    · rw [show n = pushBytes (.pushPair t1 t2 b) - k from Nat.eq_sub_of_add_eq' hk]; rfl
    have hw₁ : InRegions [⟨s.sp - BitVec.ofNat 64 b, b⟩] (s.sp - BitVec.ofNat 64 b) 8 :=
      ⟨_, List.mem_singleton_self _, by
        simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega⟩
    have hw₂ : InRegions [⟨s.sp - BitVec.ofNat 64 b, b⟩] (s.sp - BitVec.ofNat 64 b + 8) 8 :=
      ⟨_, List.mem_singleton_self _, by
        simp only [Region.Contains]
        rw [show s.sp - BitVec.ofNat 64 b + 8 - (s.sp - BitVec.ofNat 64 b) = 8 by
          rw [BitVec.add_comm, BitVec.add_sub_cancel], show (8 : Addr).toNat = 8 from rfl]
        omega⟩
    intro x hx
    exact (memOff_write_in hw₁ _ _ x hx).trans (memOff_write_in hw₂ _ _ x hx)

theorem push_units {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (hi : fixedFrame i = true) :
    pushBytes i = 16 * i.frameUnits := by
  cases isPush h <;> simp only [isa, push] at h
  case allocDyn | strLrPre | sturFp => simp only [fixedFrame, Bool.false_eq_true] at hi
  case alloc b =>
    split at h <;> cases h
    rename_i hb
    simp only [pushBytes, frameBytes, Instr.frameUnits]
    omega
  case push r => rfl
  case pushPair t1 t2 b =>
    split at h <;> cases h
    rename_i hb
    simp only [pushBytes, frameBytes, Instr.frameUnits]
    omega

/-- What a push leaves, for every frame: it moves `sp` down by `n` bytes,
changing memory only below the old one, and gives the frame `m` bytes from `k`
above the new `sp`. Only a frame with no bytes, `sturFp`'s, uses memory below
the new `sp`: the 8 bytes there. -/
theorem push_off {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ n k m, k + m ≤ n ∧ n ≤ s.sp.toNat ∧ s₁.sp = s.sp - BitVec.ofNat 64 n ∧
      s₁.wr = ⟨s₁.sp + BitVec.ofNat 64 k, m⟩ :: s.wr ∧ (∀ x, s.sp.toNat ≤ x.toNat → s₁.mem x = s.mem x) ∧
      (⟨s₁.sp + BitVec.ofNat 64 k, m⟩ = (⟨s₁.sp, 0⟩ : Region) → 8 ≤ s₁.sp.toNat) := by
  have hwr : ∀ {n : Nat} {v : BitVec (8 * 8)}, 8 ≤ n → n ≤ s.sp.toNat → ∀ x, s.sp.toNat ≤ x.toNat →
      (s.mem.write (s.sp - BitVec.ofNat 64 n) 8 v) x = s.mem x := fun hn hs x hx => by
    simp only [Mem.write]
    exact ite_eq_right (by have := s.sp.isLt; bv_omega)
  cases isPush h <;> simp only [isa, push] at h <;> (split at h <;> cases h; rename_i hc)
  case allocDyn r tmp max =>
    exact ⟨(s.gpr r).toNat + 16, 16, (s.gpr r).toNat, by omega_using [], hc.2.2.2.1, rfl, rfl,
      hwr (by omega_using []) hc.2.2.2.1, fun e => absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)⟩
  case strLrPre bytes =>
    exact ⟨bytes, 8, bytes - 16, by omega_using [hc], hc.2.2.2, rfl, rfl, hwr (by omega_using [hc]) hc.2.2.2,
      fun e => by have := congrArg Region.base e; bv_omega⟩
  case sturFp =>
    exact ⟨0, 0, 0, Nat.le_refl _, Nat.zero_le _, (BitVec.sub_zero _).symm, by rw [BitVec.add_zero],
      hwr (n := 8) (Nat.le_refl _) hc, fun _ => hc⟩
  case alloc bytes =>
    exact ⟨bytes, 0, bytes, Nat.le_of_eq (Nat.zero_add _), hc.2.2.2, rfl, by rw [BitVec.add_zero], fun _ _ => rfl,
      fun e => absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)⟩
  case push r =>
    exact ⟨16, 0, 16, Nat.le_refl _, hc, rfl, by rw [BitVec.add_zero], hwr (n := 16) (by decide) hc,
      fun e => absurd (congrArg Region.len e) (Nat.succ_ne_zero 15)⟩
  case pushPair t1 t2 bytes =>
    obtain ⟨k, n, hk, hr, -⟩ := pairRegion_eq t1 (s.sp - BitVec.ofNat 64 bytes) hc.1
    refine ⟨bytes, k, n, Nat.le_of_eq hk, hc.2.2.2, rfl, congrArg (· :: s.wr) hr, fun x hx => ?_, fun e => ?_⟩
    · refine Eq.trans ?_ (hwr (n := bytes) (v := s.gpr t1) (by omega_using [hc]) hc.2.2.2 x hx)
      simp only [Mem.write]
      exact ite_eq_right (by have := s.sp.isLt; have := hc.1; have := hc.2.2.2; bv_omega)
    · exact absurd (hr.trans e) (pairRegion_ne hc.1 (by omega_using [hc.2.1]))

theorem frame_notIn {sp x : Addr} {n : Nat} (hn : n ≤ sp.toNat) (hx : sp.toNat ≤ x.toNat) :
    ¬ Region.Contains ⟨sp - BitVec.ofNat 64 n, n⟩ x 1 := by
  simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := x.isLt; have := sp.isLt
  omega

/-- **Code changes memory only within the regions it may write and below its
stack pointer.** -/
theorem Exec.memOff {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    ∀ x, s.sp.toNat ≤ x.toNat → (∀ r ∈ s.wr, ¬ r.Contains x 1) → s'.mem x = s.mem x := by
  induction e with
  | block h => exact fun x _ hx => ((execBlock_memOff h).1 x hx).symm
  | seq e₁ _ ih₁ ih₂ =>
    intro x hs hx
    obtain ⟨-, hw, hp⟩ := Exec.rdwr e₁
    rw [ih₂ x (by rw [hp]; exact hs) (by rw [hw]; exact hx), ih₁ x hs hx]
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopExit _ _ ih => exact ih
  | loopNext e₁ _ _ ih₁ ih₂ =>
    intro x hs hx
    obtain ⟨-, hw, hp⟩ := Exec.rdwr e₁
    rw [ih₂ x (by rw [hp]; exact hs) (by rw [hw]; exact hx), ih₁ x hs hx]
  | call hc _ hr ih | icall _ hc _ hr ih =>
    intro x hs hx
    simp only [isa, call, ret, Option.some.injEq] at hc hr
    subst hc; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp hr; cases h; exact ih x hs hx
  | icallNext _ _ _ ih => exact ih
  | @frame _ _ _ s s₁ s₂ s₃ _ hp e hq ih =>
    intro x hs hx
    obtain ⟨n, k, m, hk, hn, h₁, hw, ho, h8⟩ := push_off hp
    have hlt : s₁.sp.toNat = s.sp.toNat - n := by rw [h₁]; exact toNat_sub_ofNat' hn
    have hs' : s₁.sp.toNat ≤ x.toNat := by omega_using [hs, hlt]
    have hsz := s.sp.isLt
    have hk' : (s₁.sp + BitVec.ofNat 64 k - s₁.sp).toNat = k := by bv_omega
    have hni : ¬ Region.Contains ⟨s₁.sp, k + m⟩ x 1 := by
      simp only [Region.Contains]; bv_omega
    have hh : s₃.mem x = s₂.mem x := by
      obtain ⟨f, hf, hh⟩ := pop_mem hq
      rw [hw, List.head?_cons, Option.some.injEq] at hf
      subst hf
      rcases hh with hh | ⟨e, hh⟩
      · rw [hk'] at hh
        exact hh x fun r hr => by rw [List.mem_singleton.mp hr]; exact hni
      · have := h8 e
        exact hh x fun r hr => by
          rw [List.mem_singleton.mp hr]; simp only [Region.Contains]; bv_omega
    rw [hh, ih x hs' fun r hr => ?_, ho x hs]
    rw [hw] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · intro hc
      apply hni
      simp only [Region.Contains] at hc ⊢
      bv_omega
    · exact hx r hr

/-! ## The addresses along a run -/

/-- The frame holds, `d` bytes above `sp`, the addresses of the functions `L`
lists, which the code may read, outside what it may write. -/
def SL (L : List String) (d : Nat) (s : State) : Prop :=
  s.sp.toNat + d + 8 * L.length ≤ 2 ^ 64 ∧
  (∀ r ∈ s.wr, Region.Disjoint ⟨s.sp + BitVec.ofNat 64 d, 8 * L.length⟩ r) ∧
  (0 < L.length → (⟨s.sp + BitVec.ofNat 64 d, 8 * L.length⟩ : Region) ∈ s.rd) ∧
  ∀ i (h : i < L.length), s.mem.read (s.sp + BitVec.ofNat 64 (d + 8 * i)) 8 = s.syms L[i]

/-- The addresses are in another state whose memory agrees with the first's there. -/
theorem SL.of {L : List String} {d d' : Nat} {s s' : State} (h : SL L d s)
    (hsp : s'.sp + BitVec.ofNat 64 d' = s.sp + BitVec.ofNat 64 d)
    (hlt : s'.sp.toNat + d' = s.sp.toNat + d) (hrd : s'.rd = s.rd) (hsy : s'.syms = s.syms)
    (hwr : ∀ r ∈ s'.wr, Region.Disjoint ⟨s.sp + BitVec.ofNat 64 d, 8 * L.length⟩ r)
    (hm : ∀ x, s.sp.toNat + d ≤ x.toNat → Region.Contains ⟨s.sp + BitVec.ofNat 64 d, 8 * L.length⟩ x 1 →
      s'.mem x = s.mem x) : SL L d' s' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, by rw [hsp]; exact hwr, by rw [hsp, hrd]; exact h3, fun i hi => ?_⟩
  have e : s'.sp + BitVec.ofNat 64 (d' + 8 * i) = s.sp + BitVec.ofNat 64 (d + 8 * i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, hsp]
  rw [e, hsy, ← h4 i hi]
  refine Mem.read_congr fun j hj => hm _ ?_ ?_
  · rw [Offset.add_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Region.Contains, Offset.add_add, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem SL.exec {L : List String} {d : Nat} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (h : SL L d s) : SL L d s' := by
  obtain ⟨hr, hw, hp⟩ := Exec.rdwr e
  exact h.of (by rw [hp]) (by rw [hp]) hr (Exec.syms e) (by rw [hw]; exact h.2.1)
    fun x hx hc => Exec.memOff e x (by omega) fun r hr => h.2.1 r hr x hc

theorem SL.call {L : List String} {d : Nat} {s s' : State} (hc : isa.call s = some s') (h : SL L d s) :
    SL L d s' := by
  simp only [isa, AArch64.call, Option.some.injEq] at hc
  subst hc; exact h

theorem SL.push {L : List String} {d : Nat} {i : Instr} {s s' : State} (hc : isa.push i s = some s')
    (hi : fixedFrame i = true) (h : SL L d s) : SL L (d + pushBytes i) s' := by
  obtain ⟨hn, h₁, ⟨k, hk, hw⟩, hr, hy, ho⟩ := push_spec hc hi
  have hsp : s'.sp.toNat = s.sp.toNat - pushBytes i := by
    rw [h₁, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.sp.isLt; omega
  have hd : ∀ x, s.sp.toNat + d ≤ x.toNat → ¬ Region.Contains ⟨s.sp - BitVec.ofNat 64 (pushBytes i), pushBytes i⟩ x 1 :=
    fun x hx => frame_notIn hn (by omega)
  refine h.of (by rw [h₁, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel])
    (by omega) hr hy (fun r hr => ?_) fun x hx _ => (ho x fun r hr => ?_).symm
  · rw [hw] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · intro x hx
      refine fun hc => hd x ?_ (?_ : Region.Contains _ _ _)
      rotate_left
      · generalize pushBytes i = n at hk hn hc ⊢
        simp only [Region.Contains] at hc ⊢
        bv_omega
      have := h.1
      simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
      have := x.isLt; have := s.sp.isLt
      omega
    · exact h.2.1 r hr
  · rw [List.mem_singleton.mp hr]; exact hd x hx

/-! ## Runs -/

/-- Whether each indirect call in the code is of one function. -/
def Code.okI : Prog isa → Bool
  | .block _ => true
  | .seq a b => okI a && okI b
  | .ite _ a b => okI a && okI b
  | .loop b _ => okI b
  | .call _ b => okI b
  | .frame _ b _ => okI b
  | .icall _ _ b nx => okI b && (match nx with | .block _ => true | _ => false)

theorem okI_of_sideAll {p : Instr → Bool} {c : Prog isa} (h : AArch64.Scrub.sideAll p c = true) :
    Code.okI c = true := by
  fun_induction AArch64.Scrub.sideAll p c with
  | case1 => rfl
  | case2 _ _ iha ihb | case3 _ _ _ iha ihb =>
    simp only [Code.okI, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | case4 _ _ ih | case5 _ _ ih => exact ih h
  | case6 _ ih => simp only [Code.okI, Bool.true_and]; exact ih h
  | case7 _ _ _ _ ih =>
    simp only [Bool.and_eq_true] at h
    exact ih h.1.2
  | case8 => cases h

theorem okI_fill {n : String} {b : Prog isa} (hb : Code.okI b = true) {e : Prog isa} (h : Code.okI e = true) :
    Code.okI (Code.fillCallsI n b e) = true := by
  induction e with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.fillCallsI, Code.okI, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop b _ ih => exact ih h
  | call m b ih =>
    cases b with
    | block is => cases is with
      | nil => exact hb
      | cons => exact ih h
    | _ => exact ih h
  | frame i b j ih => exact ih h
  | icall i m x y ihx ihy =>
    simp only [Code.okI, Bool.and_eq_true] at h
    cases y with
    | block is =>
      cases x with
      | block is => cases is with
        | nil => simpa [Code.fillCallsI, Code.okI] using hb
        | cons => rfl
      | _ => simpa [Code.fillCallsI, Code.okI] using h.1
    | _ => simp at h

/-- **What a run of code whose indirect calls are each of one function leaks
tells where it ends.** -/
theorem Exec.prefixS {c : Prog isa} (hc : Code.okI c = true) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ : List Leak} (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') {u₁ u₂ : List Leak}
    (h : t₁ ++ u₁ = t₂ ++ u₂) : t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ u₁ u₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact (List.append_inj h (execBlock_length h₁ h₂)).1
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      rw [List.append_assoc, List.append_assoc] at h
      have ha := ih₁ hc.1 f₁ h
      rw [ha] at h
      rw [ha, ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
  | iteF _ _ ih =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.2 f h]
  | loopExit _ _ ih =>
    simp only [Code.okI] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.singleton_append] at h
      rw [ih hc f h]
    | loopNext f _ _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
  | loopNext _ _ _ ih₁ ih₂ =>
    have hc' := hc
    simp only [Code.okI] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
    | loopNext f _ f' =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      rw [hb, ih₂ hc' f' h]
  | call _ _ _ ih =>
    simp only [Code.okI] at hc
    cases e₂ with
    | call _ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      exact ih hc f h
  | frame _ _ _ ih =>
    simp only [Code.okI] at hc
    cases e₂ with
    | frame _ f _ =>
      simp only [List.append_assoc] at h
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      have hT := ih hc f hA.2
      rw [hT] at hA
      have hB := List.append_inj (List.append_cancel_left hA.2)
        (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [hA.1, hT, hB.1]
  | icall _ _ _ _ ih =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    cases e₂ with
    | icall _ _ f _ =>
      simp only [List.append_assoc] at h
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.map_nil, List.nil_append, List.append_nil, List.cons_append, List.cons.injEq] at hA
      rw [hA.1, hA.2.1, ih hc.1 f hA.2.2]
    | icallNext => simp at hc
  | icallNext => simp [Code.okI] at hc

theorem ldrSp_run {s : State} {off : Nat} (ho : off % 8 = 0 ∧ off < 32768)
    (h : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 off) 8) :
    execBlock isa [.ldrSp .x16 off] s = some (s.write .x .x16 (s.mem.read (s.sp + BitVec.ofNat 64 off) 8),
      [.addr (s.sp + BitVec.ofNat 64 off)]) := by
  simp only [execBlock, isa, exec_ldrSp' ho h, Option.map_some, addrs, List.map_cons, List.map_nil,
    List.append_nil]

/-- The run of `callS` from a state whose frame holds `n`'s address, from the
run of the call of `n`. -/
theorem Exec.callBySL {off : Nat} {n : String} {b : Prog isa} {s s₁ s₂ s' : State} {t : List Leak}
    (ho : off % 8 = 0 ∧ off < 32768) (hin : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 off) 8)
    (hd : s.mem.read (s.sp + BitVec.ofNat 64 off) 8 = s.syms n) (hc : isa.call s = some s₁)
    (e : Exec isa b s₁ t s₂) (hr : isa.ret s₁ s₂ = some s') :
    Exec isa (callS off n b) s (.addr (s.sp + BitVec.ofNat 64 off) :: .addr (s.syms n) :: t) s' := by
  have hu := ldrSp_run ho hin
  rw [hd] at hu
  have hi : isa.icall (.blr .x16) (s.write .x .x16 (s.syms n)) =
      some (isa.fnAddr (s.write .x .x16 (s.syms n)) n) := by
    show some ((s.write .x .x16 (s.syms n)).gpr .x16) = some ((s.write .x .x16 (s.syms n)).syms n)
    rw [RegUpd.gpr_write_self]; rfl
  have hc' : isa.call (s.write .x .x16 (s.syms n)) = some s₁ := by
    rw [show isa.call (s.write .x .x16 (s.syms n)) = some (s.write .x .x16 (s.syms n)).callEntry
      from rfl, callEntry_write_x16]
    exact hc
  have e' := Exec.seq (Exec.block hu) (Exec.icall (next := .block []) hi hc' e hr)
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil, List.singleton_append] at e'
  exact e'

theorem SL.lookup {L : List String} {d : Nat} {s : State} (h : SL L d s) {m : String} {k : Nat}
    (hm : L[k]? = some m) :
    InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 (d + 8 * k)) 8 ∧
      s.mem.read (s.sp + BitVec.ofNat 64 (d + 8 * k)) 8 = s.syms m := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨⟨_, List.mem_append_left _ (h3 (by omega)), ?_⟩, h4 _ hi⟩
  simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Two runs of `c` that leak the same are, from the same states to the same
states, two runs of `c` made to call the functions `L` names by their
addresses that leak the same**, where the two frames hold those addresses, on
which, and on `sp`, they agree. -/
theorem Exec.toSL {L : List String} {c c' : Prog isa} {d : Nat} {s₁ s₂ s₁' s₂' : State} {t : List Leak}
    (hv : Via L d c c') (hc : Code.okI c = true) (hd : d % 8 = 0)
    {D : Nat} (hD : c.aarch64Depth ≤ D) (hL : d + 16 * D + 8 * L.length ≤ 32768) (e₁ : Exec isa c s₁ t s₁') (e₂ : Exec isa c s₂ t s₂')
    (h₁ : SL L d s₁) (h₂ : SL L d s₂) (hsp : s₁.sp = s₂.sp) (hy : ∀ m ∈ L, s₁.syms m = s₂.syms m) :
    ∃ t', Exec isa c' s₁ t' s₁' ∧ Exec isa c' s₂ t' s₂' := by
  suffices H : ∀ t₂, Exec isa c s₂ t₂ s₂' → t = t₂ →
      ∃ t', Exec isa c' s₁ t' s₁' ∧ Exec isa c' s₂ t' s₂' from H t e₂ rfl
  clear e₂
  induction e₁ generalizing c' d D s₂ s₂' with
  | block h =>
    intro t₂ e₂ rfl
    cases hv with
    | refl => exact ⟨_, Exec.block h, e₂⟩
  | seq a₁ b₁ iha ihb =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.seq a₁ b₁, ht ▸ e₂⟩
    | seq va vb =>
      cases e₂ with
      | seq a₂ b₂ =>
        obtain rfl := Exec.prefixS hc.1 a₁ a₂ ht
        have hb := List.append_cancel_left ht
        obtain ⟨u, x₁, x₂⟩ := iha va hc.1 hd (Nat.max_le.mp hD).1 hL h₁ h₂ hsp hy _ a₂ rfl
        obtain ⟨w, y₁, y₂⟩ := ihb vb hc.2 hd (Nat.max_le.mp hD).2 hL (h₁.exec a₁) (h₂.exec a₂) (by rw [(Exec.rdwr a₁).2.2, (Exec.rdwr a₂).2.2, hsp])
          (by rw [Exec.syms a₁, Exec.syms a₂]; exact hy) _ b₂ hb
        exact ⟨_, Exec.seq x₁ y₁, Exec.seq x₂ y₂⟩
  | iteT c₁ a₁ ih =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.iteT c₁ a₁, ht ▸ e₂⟩
    | ite va vb =>
      cases e₂ with
      | iteT c₂ a₂ =>
        obtain ⟨u, x₁, x₂⟩ := ih va hc.1 hd (Nat.max_le.mp hD).1 hL h₁ h₂ hsp hy _ a₂ (List.cons.inj ht).2
        exact ⟨_, Exec.iteT c₁ x₁, Exec.iteT c₂ x₂⟩
      | iteF _ _ => simp at ht
  | iteF c₁ a₁ ih =>
    simp only [Code.okI, Bool.and_eq_true] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.iteF c₁ a₁, ht ▸ e₂⟩
    | ite va vb =>
      cases e₂ with
      | iteF c₂ a₂ =>
        obtain ⟨u, x₁, x₂⟩ := ih vb hc.2 hd (Nat.max_le.mp hD).2 hL h₁ h₂ hsp hy _ a₂ (List.cons.inj ht).2
        exact ⟨_, Exec.iteF c₁ x₁, Exec.iteF c₂ x₂⟩
      | iteT _ _ => simp at ht
  | loopExit a₁ c₁ ih =>
    simp only [Code.okI] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.loopExit a₁ c₁, ht ▸ e₂⟩
    | loop vb =>
      cases e₂ with
      | loopExit a₂ c₂ =>
        obtain ⟨u, x₁, x₂⟩ := ih vb hc hd hD hL h₁ h₂ hsp hy _ a₂ (List.append_cancel_right ht)
        exact ⟨_, Exec.loopExit x₁ c₁, Exec.loopExit x₂ c₂⟩
      | loopNext a₂ _ _ =>
        obtain rfl := Exec.prefixS hc a₁ a₂ ht
        simp at ht
  | loopNext a₁ c₁ b₁ iha ihb =>
    have hc' := hc
    simp only [Code.okI] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.loopNext a₁ c₁ b₁, ht ▸ e₂⟩
    | loop vb =>
      cases e₂ with
      | loopExit a₂ _ =>
        obtain rfl := Exec.prefixS hc a₁ a₂ ht
        simp at ht
      | loopNext a₂ c₂ b₂ =>
        obtain rfl := Exec.prefixS hc a₁ a₂ ht
        obtain ⟨u, x₁, x₂⟩ := iha vb hc hd hD hL h₁ h₂ hsp hy _ a₂ rfl
        obtain ⟨w, y₁, y₂⟩ := ihb (.loop vb) hc' hd hD hL (h₁.exec a₁) (h₂.exec a₂) (by rw [(Exec.rdwr a₁).2.2, (Exec.rdwr a₂).2.2, hsp])
          (by rw [Exec.syms a₁, Exec.syms a₂]; exact hy) _ b₂ (List.cons.inj (List.append_cancel_left ht)).2
        exact ⟨_, Exec.loopNext x₁ c₁ y₁, Exec.loopNext x₂ c₂ y₂⟩
  | @call m b σ₁ σ₂ σ₃ σ₄ u k₁ a₁ r₁ ih =>
    simp only [Code.okI] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.call k₁ a₁ r₁, ht ▸ e₂⟩
    | byAddr hm =>
      rename_i k
      cases e₂ with
      | call k₂ a₂ r₂ =>
        simp only [List.map_nil, List.nil_append, List.append_nil] at ht
        subst ht
        have hi := (List.getElem?_eq_some_iff.mp hm).1
        have ho' : (d + 8 * k) % 8 = 0 ∧ d + 8 * k < 32768 := by omega
        obtain ⟨i₁, v₁⟩ := h₁.lookup hm
        obtain ⟨i₂, v₂⟩ := h₂.lookup hm
        have x₁ := Exec.callBySL ho' i₁ v₁ k₁ a₁ r₁
        have x₂ := Exec.callBySL ho' i₂ v₂ k₂ a₂ r₂
        rw [← hsp, ← hy m (List.mem_of_getElem? hm)] at x₂
        exact ⟨_, x₁, x₂⟩
    | @call _ _ m' _ b' vb =>
      cases e₂ with
      | call k₂ a₂ r₂ =>
        simp only [List.map_nil, List.nil_append, List.append_nil] at ht
        subst ht
        have hs : ∀ {s s' : State}, isa.call s = some s' → s'.sp = s.sp := fun h => by
          simp only [isa, AArch64.call, Option.some.injEq] at h
          rw [← h]
        obtain ⟨u, x₁, x₂⟩ := ih vb hc hd hD hL (h₁.call k₁) (h₂.call k₂) (by rw [hs k₁, hs k₂, hsp])
          (by rw [call_syms k₁, call_syms k₂]; exact hy) _ a₂ rfl
        have y₁ : Exec isa (.call m' b') _ ([] ++ u ++ []) _ := Exec.call k₁ x₁ r₁
        have y₂ : Exec isa (.call m' b') _ ([] ++ u ++ []) _ := Exec.call k₂ x₂ r₂
        exact ⟨_, y₁, y₂⟩
  | frame p₁ a₁ q₁ ih =>
    simp only [Code.okI] at hc
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.frame p₁ a₁ q₁, ht ▸ e₂⟩
    | frame vb hi =>
      cases e₂ with
      | frame p₂ a₂ q₂ =>
        simp only [List.append_assoc] at ht
        have hA := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
        obtain rfl := Exec.prefixS hc a₁ a₂ hA.2
        have hB := List.append_cancel_left hA.2
        obtain ⟨u, x₁, x₂⟩ := ih vb hc (by rw [push_units p₁ hi]; omega)
          (Nat.le_sub_of_add_le hD) (by
            have := Nat.le_trans (Nat.le_add_left ..) hD
            rw [push_units p₁ hi]; omega) (h₁.push p₁ hi) (h₂.push p₂ hi)
          (by rw [(push_spec p₁ hi).2.1, (push_spec p₂ hi).2.1, hsp])
          (by rw [(push_spec p₁ hi).2.2.2.2.1, (push_spec p₂ hi).2.2.2.2.1]; exact hy) _ a₂ rfl
        have y₂ := Exec.frame p₂ x₂ q₂
        rw [← hA.1, ← hB] at y₂
        exact ⟨_, Exec.frame p₁ x₁ q₁, y₂⟩
  | icall i₁ k₁ a₁ r₁ _ =>
    intro t₂ e₂ ht
    cases hv with
    | refl => exact ⟨_, Exec.icall i₁ k₁ a₁ r₁, ht ▸ e₂⟩
  | icallNext => simp [Code.okI] at hc

/-! ## Verified code made so -/

/-- The contract `k` of code that calls the functions `L` lists by their
addresses in the caller's frame: from states where it holds them, which the
code may read, and for runs that agree on them and on `sp`. -/
def Contract.dS (L : List String) (k : Contract isa) : Contract isa :=
  ⟨fun s => s.rd.head? = some ⟨s.sp, 8 * L.length⟩ ∧ k.pre (s.withRegions s.rd.tail s.wr) ∧ SL L 0 s,
    fun s s' => k.post (s.withRegions s.rd.tail s.wr) (s'.withRegions s.rd.tail s.wr),
    fun s t => k.pub (s.withRegions s.rd.tail s.wr) (t.withRegions t.rd.tail t.wr) ∧ s.sp = t.sp ∧
      ∀ m ∈ L, s.syms m = t.syms m, k.retExt⟩

theorem covers_tail (s : State) : Covers (s.rd.tail ++ s.wr) (s.rd ++ s.wr) :=
  Covers.append (Covers.of_mem fun _ hx => List.mem_of_mem_tail hx) (Covers.refl _)

/-- The run of code from the state with the frame's bytes readable, from its
run without. -/
theorem Exec.widenS {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c (s.withRegions s.rd.tail s.wr) t s') :
    Exec isa c s t (s'.withRegions s.rd s.wr) :=
  AArch64.Exec.widen (s := s.withRegions s.rd.tail s.wr) (rd := s.rd) (wr := s.wr) e (covers_tail s) (Covers.refl _)

/-- **The form of code verified against `k` that calls the functions `L`
lists by their addresses in the caller's frame is verified**, against `k` from states
whose frame holds them, for runs that agree on them. -/
theorem Verified.via {L : List String} {c c' : Prog isa} {k : Contract isa}
    (h : Verified target c k) (hv : Via L 0 c c') (hc : Code.okI c = true) (hD : 16 * c.aarch64Depth + 8 * L.length ≤ 32768) (hsat : ∃ s, (Contract.dS L k).pre s) :
    Verified target c' (Contract.dS L k) := by
  obtain ⟨hok, hct, -⟩ := h
  refine ⟨fun s ⟨_, hp, hd⟩ => ?_,
    fun s₁ s₂ t₁' t₂' s₁' s₂' ⟨_, hp₁, hd₁⟩ ⟨_, hp₂, hd₂⟩ ⟨hpub, hsp, hy⟩ e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s', e, ha, hq⟩ := hok _ hp
    obtain ⟨t', x, -⟩ := Exec.toSL hv hc rfl (Nat.le_refl _) (by omega) (Exec.widenS e) (Exec.widenS e) hd hd rfl (fun _ _ => rfl)
    refine ⟨t', _, x, ha, ?_⟩
    obtain ⟨hr, hw, -⟩ := Exec.rdwr e
    show k.post _ (s'.withRegions s.rd.tail s.wr)
    rw [show s'.withRegions s.rd.tail s.wr = s' by
      rw [show s.rd.tail = s'.rd from hr.symm, show s.wr = s'.wr from hw.symm]; rfl]
    exact hq
  · obtain ⟨t, s', e, -⟩ := hok _ hp₁
    obtain ⟨u, v', f, -⟩ := hok _ hp₂
    obtain rfl := hct _ _ _ _ _ _ hp₁ hp₂ hpub e f
    obtain ⟨t', x₁, x₂⟩ := Exec.toSL hv hc rfl (Nat.le_refl _) (by omega) (Exec.widenS e) (Exec.widenS f) hd₁ hd₂ hsp hy
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]

end VG.Proof.Sha3.AArch64
