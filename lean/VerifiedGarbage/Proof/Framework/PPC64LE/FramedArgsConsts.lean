module

public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.Contract

-- separate module: a framework proof beside `FramedArgs.lean`, which every function with stack arguments imports

/-!
# A frame record and arguments on the stack, for code that reads tables of constants (64-bit little-endian PowerPC)
-/

@[expose] public section

namespace VG.PPC64LE

open VG.Impl.Frame.PPC64LE VG.PPC64LE.Scrub

/-- `s` without its last `j` regions, those of the tables of constants. -/
def cview (j : Nat) (s : State) : State := { s with rd := s.rd.take (s.rd.length - j) }

/-- What `Abi.withConsts cs` adds to the calling convention with `n` bytes of stack. -/
def CF (cs : List (String × List (BitVec 64))) (n : Nat) (s : State) : Prop :=
  s.rd.drop (s.rd.length - cs.length) = Abi.constRegions s.syms cs ∧
  Abi.constsHeld s.mem s.syms cs ∧
  (∀ t ∈ Abi.constRegions s.syms cs, t.base.toNat + t.len ≤ 2 ^ 64 ∧
    (∀ r ∈ s.wr, t.Disjoint r) ∧ ∀ r ∈ abi.reserved n s, t.Disjoint r) ∧
  ∀ t ∈ Abi.constRegions s.syms cs, t.base.toNat % 64 = 0

theorem args_cview {ws : List Nat} {v : State → List (BitVec 64)} (h : abi.args ws = some v) (j : Nat) (s : State) :
    v (cview j s) = v s := by
  simp only [abi] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

theorem args_congr {ws : List Nat} {v : State → List (BitVec 64)} (h : abi.args ws = some v) {s s' : State}
    (hg : s.gpr = s'.gpr) (hsp : s.sp = s'.sp) (hm : s.mem = s'.mem) : v s = v s' := by
  simp only [abi] at h
  split at h
  · cases h; simp only [hg]
  · split at h
    · cases h
      show List.map s.gpr argRegs ++ _ = List.map s'.gpr argRegs ++ _
      rw [hg, show stackArg s = stackArg s' from funext fun i => by simp only [stackArg, stackArgAddr, hsp, hm]]
    · cases h

section
variable {sig : Sig} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {wa : Bool} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem preC {s : State} (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s) :
    (sig.contract abi pre post wa n leak).pre (cview (c :: cs).length s) ∧ CF (c :: cs) n s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e]
    simp only
    rw [args_cview e]
    obtain ⟨⟨hw, hx⟩, hrd, hwr, hpw, hres, hnb, hpr⟩ := h
    exact ⟨⟨hw, hrd, hwr, hpw, hres, hnb, hpr⟩, hx⟩

theorem preC' {s : State} (h : (sig.contract abi pre post wa n leak).pre (cview (c :: cs).length s))
    (hx : CF (c :: cs) n s) : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split
  · next e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = none := e
    rw [e] at h; exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e] at h
    simp only at h
    rw [args_cview e] at h
    obtain ⟨hw, hrd, hwr, hpw, hres, hnb, hpr⟩ := h
    exact ⟨⟨hw, hx⟩, hrd, hwr, hpw, hres, hnb, hpr⟩

theorem pubC {n' : Nat} {s₁ s₂ : State} (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pub s₁ s₂) :
    (sig.contract abi pre post wa n' leak).pub s₁ s₂ ∧ ∀ x ∈ c :: cs, s₁.syms x.1 = s₂.syms x.1 := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e]
    simp only
    cases leak with
    | none => exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    | some g => exact ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩

theorem pubC' {n' : Nat} {s₁ s₂ : State} (h : (sig.contract abi pre post wa n' leak).pub s₁ s₂)
    (hy : ∀ x ∈ c :: cs, s₁.syms x.1 = s₂.syms x.1) :
    (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pub s₁ s₂ := by
  simp only [Sig.contract] at h ⊢
  split
  · next e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = none := e
    rw [e] at h; exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e] at h
    simp only at h
    cases leak with
    | none => exact ⟨⟨h.1, hy⟩, h.2⟩
    | some g => exact ⟨⟨⟨h.1.1, hy⟩, h.1.2⟩, h.2⟩

/-- The postcondition reads the arguments and the memory only. -/
theorem postC_to {n n' : Nat} {s s' u : State}
    (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).post s u)
    (hg : s.gpr = s'.gpr) (hsp : s.sp = s'.sp) (hm : s.mem = s'.mem) :
    (sig.contract abi pre post wa n' leak).post s' u := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e]
    simp only
    rw [← args_congr e hg hsp hm]
    show Curry.apply _ post (v s) s'.mem u.mem _
    rw [← hm]; exact h

theorem postC_of {n n' : Nat} {s s' u : State}
    (h : (sig.contract abi pre post wa n leak).post s u)
    (hg : s.gpr = s'.gpr) (hsp : s.sp = s'.sp) (hm : s.mem = s'.mem) :
    (sig.contract (abi.withConsts (c :: cs)) pre post wa n' leak).post s' u := by
  simp only [Sig.contract] at h ⊢
  split
  · next e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = none := e
    rw [e] at h; exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [e] at h
    simp only at h
    rw [args_congr e hg hsp hm] at h
    show Curry.apply _ post (v s') s'.mem u.mem _
    rw [← hm]; exact h

/-- The public data are those of the arguments, the stack pointer and the memory. -/
theorem pub_congr {n n' : Nat} {s₁ s₂ s₁' s₂' : State} (h : (sig.contract abi pre post wa n leak).pub s₁ s₂)
    (hg₁ : s₁.gpr = s₁'.gpr) (hsp₁ : s₁.sp = s₁'.sp) (hm₁ : s₁.mem = s₁'.mem)
    (hg₂ : s₂.gpr = s₂'.gpr) (hsp₂ : s₂.sp = s₂'.sp) (hm₂ : s₂.mem = s₂'.mem) :
    (sig.contract abi pre post wa n' leak).pub s₁' s₂' := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next v e =>
    have e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v := e
    rw [← args_congr e hg₁ hsp₁ hm₁, ← args_congr e hg₂ hsp₂ hm₂]
    have hp : abi.pub s₁ s₂ → abi.pub s₁' s₂' := fun h => by
      show s₁'.sp = s₂'.sp; rw [← hsp₁, ← hsp₂]; exact h
    have hm : abi.mem s₁ = abi.mem s₁' ∧ abi.mem s₂ = abi.mem s₂' := ⟨hm₁, hm₂⟩
    simp only [hm.1, hm.2] at h
    cases leak with
    | none => exact ⟨hp h.1, h.2⟩
    | some g => exact ⟨⟨hp h.1.1, h.1.2⟩, h.2⟩

end

/-- The regions of `s` are those of `cview j s`, then the tables'. -/
theorem rd_cview (j : Nat) (s : State) : s.rd = (cview j s).rd ++ s.rd.drop (s.rd.length - j) :=
  (List.take_append_drop _ _).symm

theorem CF_mono {cs : List (String × List (BitVec 64))} {n N : Nat} {s : State} (h : CF cs N s) (hn : n ≤ N)
    (hN : N ≤ s.sp.toNat) : CF cs n s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂, fun t ht => ⟨(h₃ t ht).1, (h₃ t ht).2.1, fun r hr => ?_⟩, h₄⟩
  obtain ⟨h0, hr | hr⟩ := resv_cases hr <;> subst hr
  · have hb : below s.sp N ∈ abi.reserved N s :=
      stackBelow_resv (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _)
    exact ((h₃ t ht).2.2 _ hb).symm.sub_left (below_sub hn (Nat.lt_of_le_of_lt hN s.sp.isLt)) |>.symm
  · exact (h₃ t ht).2.2 _ (slot_resv (n := N) (by omega_using [h0, hn]))

theorem CF_ovm {cs : List (String × List (BitVec 64))} {N : Nat} {s : State} {α : Ghost} (h : CF cs N s)
    (hα : Stk N s α) (hN : N ≤ s.sp.toNat) : CF cs N (s.ovm α) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, fun x hx i hi => ?_, h₃, h₄⟩
  have hnone : ∀ y, (⟨s.syms x.1 + BitVec.ofNat 64 (8 * i), 8⟩ : Region).Contains y 1 → α y = none := by
    intro y hy
    have ht : (⟨s.syms x.1, 8 * x.2.length⟩ : Region) ∈ Abi.constRegions s.syms cs :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    refine hα.none_of hN (r := ⟨s.syms x.1, 8 * x.2.length⟩) (fun q hq => (h₃ _ ht).2.2 q (stackBelow_resv hq)) ?_
    simp only [Region.Contains] at hy ⊢
    have hf := (h₃ _ ht).1
    simp only at hf
    bv_omega
  show (ov α s.mem).readW (s.syms x.1 + BitVec.ofNat 64 (8 * i)) 64 = _
  rw [show (ov α s.mem).readW (s.syms x.1 + BitVec.ofNat 64 (8 * i)) 64 = s.mem.readW (s.syms x.1 + BitVec.ofNat 64 (8 * i)) 64 by
    simp only [Mem.readW]; exact congrArg (BitVec.setWidth 64) (ov_read fun y hy => hnone y hy)]
  exact h₂ x hx i hi

/-- The facts of the tables hold `d` bytes lower, with `d` fewer bytes of stack. -/
theorem CF_moved {cs : List (String × List (BitVec 64))} {n d k : Nat} {g f : BitVec 64} {t : State}
    (h : CF cs (n + d) t) (hA : ArgsAt cs.length k t) (hd : 24 ≤ d) :
    CF cs n (moved d k g f t cs.length) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨B, C, hrd, hj⟩ := hA
  have e₁ := (relocArgs_of (a := ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩) hrd hj).1
  have hdrop : (moved d k g f t cs.length).rd.drop ((moved d k g f t cs.length).rd.length - cs.length) =
      t.rd.drop (t.rd.length - cs.length) := by
    show (relocArgs _ _ t.rd).drop ((relocArgs _ _ t.rd).length - _) = _
    rw [e₁, (take_drop_of (l := B ++ _ :: C) rfl hj).2, (take_drop_of hrd hj).2]
  have hlt := t.sp.isLt
  refine ⟨hdrop.trans h₁, h₂, fun r hr => ⟨(h₃ r hr).1, (h₃ r hr).2.1, fun q hq => ?_⟩, h₄⟩
  have hpos : 0 < n + d := by omega_using [hd]
  have hb : below t.sp (n + d) ∈ abi.reserved (n + d) t :=
    stackBelow_resv (by rw [stackBelow_pos _ hpos]; exact List.mem_singleton_self _)
  have hB := (h₃ r hr).2.2 _ hb
  obtain ⟨h0, hq | hq⟩ := resv_cases hq <;> subst hq
  · exact hB.symm.sub_left (below_below t.sp d n) |>.symm
  · refine hB.symm.sub_left (fun x hx => ?_) |>.symm
    simp only [Region.Contains, moved] at hx ⊢
    bv_omega

/-- `cview` of the state `d` bytes lower is the state `d` bytes lower of `cview`. -/
theorem cview_moved {d k j : Nat} {g f : BitVec 64} {t : State} (hA : ArgsAt j k t) :
    cview j (moved d k g f t j) = moved d k g f (cview j t) := by
  obtain ⟨B, C, hrd, hj⟩ := hA
  have e₁ := (relocArgs_of (a := ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩) hrd hj).1
  have e₂ : (relocArgs j ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩ t.rd).take
      ((relocArgs j ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩ t.rd).length - j) =
      relocArgs 0 ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩ (t.rd.take (t.rd.length - j)) := by
    rw [e₁, (take_drop_of (l := B ++ _ :: C) rfl hj).1, (take_drop_of hrd hj).1, relocArgs_zero, List.dropLast_concat]
  simp only [cview, moved]
  rw [e₂]

section
variable {sig : Sig} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {wa : Bool}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The facts of a contract of `k` arguments on the stack that `framedArgs` needs, for code that reads tables of
constants. -/
theorem argPreC {n k : Nat} (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s) :
    n ≤ s.sp.toNat ∧ s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64 ∧ ArgsAt (c :: cs).length k s ∧
      ∀ r ∈ s.rd ++ s.wr, ∀ q ∈ abi.reserved n s, r.Disjoint q := by
  obtain ⟨hp, hx⟩ := preC h
  obtain ⟨hroom, hw, hrd, hres⟩ := argPre (ts := []) hk h0 hp
  obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp hrd
  have hdrop := hx.1
  refine ⟨hroom, hw, ⟨rs, Abi.constRegions s.syms (c :: cs), ?_, by simp only [Abi.constRegions, List.length_map]⟩, ?_⟩
  · rw [rd_cview (c :: cs).length s, hdrop]
    have : (cview (c :: cs).length s).rd = rs ++ [⟨argAt s.sp, 8 * k⟩] := hrs
    rw [this, List.append_assoc, List.singleton_append]
  · intro r hr q hq
    rcases List.mem_append.mp hr with hr | hr
    · rw [rd_cview (c :: cs).length s] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hres r (List.mem_append_left _ hr) q hq
      · rw [hdrop] at hr; exact (hx.2.2.1 r hr).2.2 q hq
    · exact hres r (List.mem_append_right _ hr) q hq

/-- `ArgK` of a contract over `abi.withConsts`. -/
theorem argK_consts {k : Nat} (hloc : EntryLocal abi.ptrBits sig pre post leak)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) :
    ArgK (fun n => sig.contract (abi.withConsts (c :: cs)) pre post wa n leak) k (c :: cs).length := by
  refine ⟨h0, hk', fun hs => argPreC hk h0 hs, fun {n d g f t} hd ha h => ?_, fun {n d g f t u} ha h => ?_,
    fun {n d g f g' f' t₁ t₂} h₁ h₂ h => ?_, fun {n s u u'} hs hq hx hm => ?_,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩
  · obtain ⟨hp, hx⟩ := preC h
    obtain ⟨-, -, hA, -⟩ := argPreC hk h0 h
    have hp' := moved_pre (ts := []) (pre := pre) (post := post) (leak := leak) (wa := wa) (n := n) (g := g) (f := f)
      (t := cview (c :: cs).length t) hk h0 hd (fun i hi => ha i hi) hp
    refine preC' ?_ (CF_moved hx hA (by omega_using [hd]))
    rw [cview_moved hA]; exact hp'
  · exact postC_of (moved_post (ts := []) (pre := pre) (post := post) (leak := leak) (wa := wa) (n := n) (g := g) (f := f) hk ha
      (postC_to h rfl rfl rfl)) rfl rfl rfl
  · obtain ⟨hp, hy⟩ := pubC (n' := n) h
    exact pubC' (n' := n) (pub_congr (moved_pub (ts := []) (pre := pre) (post := post) (leak := leak) (wa := wa) (n := n) (g := g)
      (f := f) (g' := g') (f' := f') hk h₁ h₂ hp) rfl rfl rfl rfl rfl rfl) hy
  · exact postC_of (argPost (ts := []) (s := cview (c :: cs).length s) hloc (preC hs).1 (postC_to hq rfl rfl rfl) hx hm)
      rfl rfl rfl

/-- The arguments on the stack of a contract over `abi.withConsts` are public, if `stackPub`. -/
theorem argPub_consts {k : Nat} (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k)
    (hpub : stackPub sig = true) :
    ArgPubK (fun n => sig.contract (abi.withConsts (c :: cs)) pre post wa n leak) k :=
  fun {n _ _} hp _ hi => argPub (ts := []) hk h0 hpub (pubC (n' := n) hp).1 hi

/-- `ghostOk_abi`, for a contract over `abi.withConsts`. -/
theorem ghostOkC {stack N : Nat} (hloc : EntryLocal abi.ptrBits sig pre post leak) (hN : stack ≤ N)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c :: cs)) pre post wa N leak).pre s) :
    GhostOk (sig.contract (abi.withConsts (c :: cs)) pre post wa stack leak)
      (sig.contract (abi.withConsts (c :: cs)) pre post wa N leak) N := by
  have g := ghostOk_abi (wa := wa) hloc hN (let ⟨_, h⟩ := hsat; ⟨_, (preC h).1⟩)
  refine ⟨fun s hs => g.room (cview (c :: cs).length s) (preC hs).1, fun s hs r hr q hq => ?_, fun s α hs hα => ?_,
    fun s₁ s₂ α₁ α₂ h₁ h₂ hp hα₁ hα₂ => ?_, fun s₁ s₂ hp => g.sp (cview (c :: cs).length s₁) (cview (c :: cs).length s₂)
      (pub_congr (pubC (n' := N) hp).1 rfl rfl rfl rfl rfl rfl),
    fun s u α hs hα hq => postC_of (g.post (cview (c :: cs).length s) u α (preC hs).1 hα (postC_to hq rfl rfl rfl))
      rfl rfl rfl, hsat⟩
  · obtain ⟨hp, hx⟩ := preC hs
    rcases List.mem_append.mp hr with hr | hr
    · rw [rd_cview (c :: cs).length s] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact g.apart (cview (c :: cs).length s) hp r (List.mem_append_left _ hr) q hq
      · rw [hx.1] at hr; exact (hx.2.2.1 r hr).2.2 q (stackBelow_resv hq)
    · exact g.apart (cview (c :: cs).length s) hp r (List.mem_append_right _ hr) q hq
  · obtain ⟨hp, hx⟩ := preC hs
    have hroom := g.room (cview (c :: cs).length s) hp
    exact preC' (g.pre (cview (c :: cs).length s) α hp hα) (CF_mono (CF_ovm hx hα hroom) hN hroom)
  · obtain ⟨hp, hy⟩ := pubC (n' := N) hp
    exact pubC' (n' := stack) (pub_congr (n' := stack) (g.pub (cview (c :: cs).length s₁) (cview (c :: cs).length s₂) α₁ α₂ (preC h₁).1 (preC h₂).1
      (pub_congr hp rfl rfl rfl rfl rfl rfl) hα₁ hα₂) rfl rfl rfl rfl rfl rfl) hy

/-- `pre_stack_grow`, for a contract over `abi.withConsts`. -/
theorem pre_stack_grow_consts {n m : Nat} {s : State}
    (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s) (hm : 0 < m ∧ m ≤ s.sp.toNat)
    (hd : (s.rd ++ s.wr).all (Region.sep ⟨s.sp - BitVec.ofNat 64 m, m⟩) = true)
    (hl : (s.rd ++ s.wr).all (Region.sep ⟨s.sp + 16, 8⟩) = true) :
    (sig.contract (abi.withConsts (c :: cs)) pre post wa m leak).pre s := by
  obtain ⟨hp, hx⟩ := preC h
  have hsub : ∀ r ∈ (cview (c :: cs).length s).rd ++ s.wr, r ∈ s.rd ++ s.wr := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_of_mem_take hr)
    · exact List.mem_append_right _ hr
  have hp' := pre_stack_grow (ts := []) hp hm (List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hd r (hsub r hr))
    (List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hl r (hsub r hr))
  refine preC' hp' ⟨hx.1, hx.2.1, fun t ht => ⟨(hx.2.2.1 t ht).1, (hx.2.2.1 t ht).2.1, fun q hq => ?_⟩, hx.2.2.2⟩
  have htr : t ∈ s.rd ++ s.wr := by
    rw [rd_cview (c :: cs).length s, hx.1]
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  obtain ⟨-, hq | hq⟩ := resv_cases hq <;> subst hq
  · exact (Region.disjoint_of_sep (List.all_eq_true.mp hd t htr)).symm
  · exact (Region.disjoint_of_sep (List.all_eq_true.mp hl t htr)).symm

end

/-! ## The theorem a function's proof uses -/

/-- `sharedArgsScrubbedAll` for a function that reads tables of constants. -/
theorem sharedArgsConstsScrubbedAll {api : Api} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {K : Nat → Contract isa} {code : Prog isa} (hl : LocalContract (abi.withConsts (c :: cs)) api.sig K)
    (m : Nat) {W rb N k : Nat} (hv : Verified target code (K W))
    (hpost : PostOut (K W) rb) (hs : sharedSide code m rb = true) (hsat : ∃ s, (K N).pre s)
    (hW : W + argDrop k ≤ N := by decide) (hm : m + argDrop k ≤ N := by decide)
    (hb : api.sig.retBits 64 = rb := by rfl)
    (hk : k = (api.sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub api.sig = true := by decide) :
    VerifiedScrubbed target (framedArgs k (Impl.Scrub.PPC64LE.scrubAllShared rb m code)) (K N) rb := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + argDrop k := ⟨N - argDrop k, by omega_using [hW]⟩
  have hW := Nat.le_of_add_le_add_right hW
  have hm := Nat.le_of_add_le_add_right hm
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  have e : K = fun n => api.sig.contract (abi.withConsts (c :: cs)) pre post wa n leak := funext hK
  subst e hb
  have hA := ScrubAbi.consts (c :: cs)
  have hM := StackMono.abi.consts (c :: cs)
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll hA hM (ts := []) hv
    (hsat.elim fun s h => ⟨s, hM.contractPre (Nat.le_add_right _ _) h⟩) hW hm (by rw [hA.ptrBits]; exact hs)
    (by rw [hA.ptrBits]; exact hpost) (fun _ _ _ _ hf => absurd hf List.not_mem_nil)
  rw [hA.ptrBits] at h hd hsy
  exact framedArgs_keptK h (argK_consts hloc hk h0 hk') (argPub_consts hk h0 hpub)
    (ghostOkC hloc (by show M + (argBytes k + 32) ≤ M + (argBytes k + 56); omega_using []) hsat) hsy hd

end VG.PPC64LE
