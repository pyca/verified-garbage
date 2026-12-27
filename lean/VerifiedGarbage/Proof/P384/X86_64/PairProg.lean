module

public import VerifiedGarbage.Impl.P384.X86_64.PairProg
public import VerifiedGarbage.Proof.P384.X86_64.PairsFn
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

-- separate module: the formulas over the products, which build alongside the selection's proofs (`PairSel`)

/-!
# P-384's XYZZ formulas by products two at a time, on x86-64: their proofs

A step of `Impl/P384/X86_64/PairProg.lean` (`PStep`) keeps the invariant of
field programs (`Inv`, `Proof/Weierstrass/X86_64/Fprog.lean`), what its slots
stand for following its field operations (`PStep.ops`), and runs its units of
the selection (`pstep_ok`); steps one after the other run the operations of
all of them (`psteps_ok`). The mixed addition's steps (`maddP`) compute
`maddZF` and the doubling's (`dblP`) `dblZF` of a sum whose `ZZ` and `ZZZ`
the slots hold scaled by `R` and the entry plain (`maddP_run`, `dblP_run`).
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Pairs

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.P384.X86_64.Pairs VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

instance : NeZero p384 := ⟨by decide⟩

/-- The registers the steps may change: all but `rdi` and `rsp`. -/
def pClob : List Reg := [.rax, .rdx, .rcx, .r8, .r9, .rbx, .rsi, .r10, .r11, .r12, .r13, .r14, .r15]

/-- What steps writing the slots `os` may write: those and the temporaries. -/
def PW (os : List Nat) (y : Nat) : Prop := Tmp y ∨ ∃ o ∈ os, o ≤ y ∧ y < o + 48

/-- What the steps need of the modulus and the slots: field programs' layout (`Lay`) of slots apart from
the temporaries (`Out`), `p` in `modOff`, the temporary area `P2H`, and sums and differences that leave the
vector registers alone. -/
structure PCtx (M : Mod) (size : Nat) (Sl : Nat → Prop) : Prop where
  lay : Lay M size Sl
  n6 : M.n = 6
  mo : M.mo = modOff
  tmp : M.tmp = P2H
  out : ∀ x, Sl x → Out x
  sz : 4096 ≤ size
  sz' : size ≤ 2 ^ 31
  ne0 : ∀ x, Sl x → x ≠ 0
  addE : ∀ o a b, opCode M (.add o a b) = VG.Impl.Mont.X86_64.addR M o a b
  subE : ∀ o a b, opCode M (.sub o a b) = VG.Impl.Mont.X86_64.sub384 o a b
  scal : ∀ o a b, scalCode (.block (opCode M (.add o a b))) = true ∧ scalCode (.block (opCode M (.sub o a b))) = true

/-! ## The arguments -/

/-- `mov r32, v` for each `(r, v)`. -/
def movs (l : List (Reg × Nat)) : List Instr := l.map fun p => .mov32 p.1 (.imm (BitVec.ofNat 32 p.2))

theorem movImm_ok (s : State) (r : Reg) {v : Nat} (hv : v < 2 ^ 31) :
    WP isa (.block [.mov32 r (.imm (BitVec.ofNat 32 v))]) s fun t =>
      t.gpr r = BitVec.ofNat 64 v ∧ Keeps [r] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, State.setReg32,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨imm32_eq hv, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_setReg, hq, ite_false]

theorem movs_ok : ∀ (l : List (Reg × Nat)) (s : State), (∀ p ∈ l, p.2 < 2 ^ 31) → (l.map Prod.fst).Nodup →
    WP isa (.block (movs l)) s fun t => (∀ p ∈ l, t.gpr p.1 = BitVec.ofNat 64 p.2) ∧ Keeps (l.map Prod.fst) s t
  | [], s, _, _ => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl, rfl, rfl⟩
  | p :: l, s, hv, hnd => by
    rw [show movs (p :: l) = ([.mov32 p.1 (.imm (BitVec.ofNat 32 p.2))] : List Instr) ++ movs l from rfl,
      WP.block_append_iff]
    rw [List.map_cons, List.nodup_cons] at hnd
    refine WP.mono (movImm_ok s p.1 (hv p (List.mem_cons_self ..))) fun t ⟨e, k⟩ => ?_
    refine WP.mono (movs_ok l t (fun q hq => hv q (List.mem_cons_of_mem _ hq)) hnd.2) fun u ⟨e', k'⟩ => ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [k'.1 _ hnd.1, e]
      · exact e' q hq
    · refine ⟨fun r hr => ?_, k'.2.1.trans k.2.1, k'.2.2.1.trans k.2.2.1, k'.2.2.2.trans k.2.2.2⟩
      rw [List.map_cons, List.mem_cons, not_or] at hr
      rw [k'.1 r hr.2, k.1 r (by simp only [List.mem_singleton]; exact hr.1)]

theorem movs_scal (l : List (Reg × Nat)) : scalCode (.block (movs l)) = true := by
  simp only [scalCode, movs, List.all_map, List.all_eq_true]
  intro _ _; rfl

theorem mul2Args_eq (o1 a1 b1 o2 a2 b2 : Nat) :
    mul2Args o1 a1 b1 o2 a2 b2 = movs [(.rsi, a1), (.r12, b1), (.rbx, o1), (.r14, a2), (.r15, b2), (.r13, o2)] := rfl

theorem sqr2Args_eq (o1 a1 o2 a2 : Nat) :
    sqr2Args o1 a1 o2 a2 = movs [(.rsi, a1), (.r12, 0), (.rbx, o1), (.r14, a2), (.r13, o2)] := rfl

/-! ## The invariant after a call -/

section
variable {M : Mod} {base : Addr} {size : Nat} {Sl : Nat → Prop} {m : Nat} [NeZero m]

theorem PCtx.le (h : PCtx M size Sl) {x : Nat} (hx : Sl x) : x + 48 ≤ size := by
  have := h.lay.le x hx; rw [h.n6] at this; exact this

theorem PCtx.apart (h : PCtx M size Sl) {x y : Nat} (hx : Sl x) (hy : Sl y) (hxy : x ≠ y) :
    x + 48 ≤ y ∨ y + 48 ≤ x := by
  have := h.lay.apart x y hx hy hxy; rw [h.n6] at this; exact this

theorem PCtx.moA (h : PCtx M size Sl) {x : Nat} (hx : Sl x) : modOff + 48 ≤ x ∨ x + 48 ≤ modOff := by
  have := h.lay.mo x hx; rw [h.n6, h.mo] at this; omega_using [this]

theorem PCtx.lt31 (h : PCtx M size Sl) {x : Nat} (hx : Sl x) : x < 2 ^ 31 := by
  have h1 := h.le hx; have h2 := h.sz'; omega_using [h1, h2]

/-- A slot but `o₁` and `o₂` survives code writing them and the temporaries. -/
theorem PCtx.wv_keep (h : PCtx M size Sl) {rs : List Reg} {s s' : State} (hn : base.toNat + size ≤ 2 ^ 64)
    {os : List Nat} (hf : Fr rs base (PW os) s s') (hos : ∀ o ∈ os, Sl o) {x : Nat} (hx : Sl x) (hxo : x ∉ os) :
    wordsVal s'.mem base x 6 = wordsVal s.mem base x 6 := by
  have hl := h.le hx
  refine wordsVal_fr hf (fun y h1 h2 hw => ?_) (by have h3 := base.isLt; omega_using [hl, hn, h3])
  rcases hw with hw | ⟨o, ho, hw⟩
  · exact h.out x hx y h1 h2 hw
  · have hne : x ≠ o := fun e => hxo (e ▸ ho)
    rcases h.apart hx (hos o ho) hne with e | e <;> omega_using [e, h1, h2, hw.1, hw.2]

theorem PCtx.mo_keep (h : PCtx M size Sl) {rs : List Reg} {s s' : State} (hn : base.toNat + size ≤ 2 ^ 64)
    {os : List Nat} (hf : Fr rs base (PW os) s s') (hos : ∀ o ∈ os, Sl o) :
    wordsVal s'.mem base modOff 6 = wordsVal s.mem base modOff 6 := by
  have hl : modOff + 48 ≤ size := by have h3 := h.sz; unfold modOff; omega_using [h3]
  refine wordsVal_fr hf (fun y h1 h2 hw => ?_) (by have h3 := base.isLt; omega_using [hl, hn, h3])
  rcases hw with hw | ⟨o, ho, hw⟩
  · unfold Tmp P1L P2L O1W CTR P2H at hw; unfold modOff at h1 h2; omega_using [hw, h1, h2]
  · rcases h.moA (hos o ho) with e | e <;> omega_using [e, h1, h2, hw.1, hw.2]

/-- The invariant after a call writing `o₁` and `o₂`. -/
theorem Inv.upd2 (h : PCtx M size Sl) {V : List Nat} {E : Nat → Fin m} {s s' : State}
    (hI : Inv M base size m Sl V E s) {rs : List Reg} {o1 o2 : Nat} (hf : Fr rs base (PW [o1, o2]) s s')
    (hrdi : .rdi ∉ rs) (ho1 : Sl o1) (ho2 : Sl o2) (h12 : o1 ≠ o2) {v1 v2 : Fin m}
    (hr1 : wordsVal s'.mem base o1 6 < m) (hv1 : toM m (2 ^ (64 * 6)) (wordsVal s'.mem base o1 6) = v1)
    (hr2 : wordsVal s'.mem base o2 6 < m) (hv2 : toM m (2 ^ (64 * 6)) (wordsVal s'.mem base o2 6) = v2) :
    Inv M base size m Sl (o2 :: o1 :: V) (Fun.update (Fun.update E o1 v1) o2 v2) s' := by
  have hn := hI.scr.nowrap
  have hos : ∀ o ∈ [o1, o2], Sl o := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ho1
    · exact ho2
  have hM := hI.mod
  have hval := hI.val
  have hlt := hI.lt
  rw [h.n6] at hval hlt
  refine ⟨hf.scr hI.scr hrdi, ⟨hM.n0, hM.mo, hM.tmp, hM.sep, ?_, hM.inv, hM.red⟩, ?_, ?_, ?_⟩
  · have hv := hM.val
    rw [h.n6, h.mo] at hv ⊢
    rw [h.mo_keep hn hf hos]; exact hv
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ho2
    · exact ho1
    · exact hI.sl x hx
  · intro x hx
    rw [h.n6]
    by_cases e2 : x = o2
    · subst e2; exact hr2
    by_cases e1 : x = o1
    · subst e1; exact hr1
    have hx' : x ∈ V := by simp only [List.mem_cons] at hx; exact (hx.resolve_left e2).resolve_left e1
    rw [h.wv_keep hn hf hos (hI.sl x hx') (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_using [e1, e2])]
    exact hlt x hx'
  · intro x hx
    rw [h.n6]
    by_cases e2 : x = o2
    · subst e2; rw [Fun.update_self]; exact hv2
    by_cases e1 : x = o1
    · subst e1; rw [Fun.update_of_ne e2, Fun.update_self]; exact hv1
    have hx' : x ∈ V := by simp only [List.mem_cons] at hx; exact (hx.resolve_left e2).resolve_left e1
    rw [h.wv_keep hn hf hos (hI.sl x hx') (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_using [e1, e2]),
      Fun.update_of_ne e2, Fun.update_of_ne e1]
    exact hval x hx'

theorem clob_pClob : ∀ r ∈ clob 6, r ∈ pClob := by decide

theorem rdi_pClob : Reg.rdi ∉ pClob := by decide

/-- A sum or difference writes its slot and the temporary area. -/
theorem fr_of_opKeep (h : PCtx M size Sl) {o : Nat} {s s' : State} (hk : OpKeep M base o s s') :
    Fr pClob base (fun y => (o ≤ y ∧ y < o + 48) ∨ (P2H ≤ y ∧ y < P2H + 48)) s s' := by
  refine ⟨fun r hr => hk.gpr r fun hc => hr (clob_pClob r (h.n6 ▸ hc)), fun x hx => ?_, hk.rd, hk.wr⟩
  have hm := hk.mem x
  rw [h.n6, h.tmp] at hm
  exact hm (by omega_using [hx]) (by omega_using [hx])

theorem pw_of {os : List Nat} {o y : Nat} (ho : o ∈ os) (hy : (o ≤ y ∧ y < o + 48) ∨ (P2H ≤ y ∧ y < P2H + 48)) :
    PW os y := by
  rcases hy with hy | hy
  · exact .inr ⟨o, ho, hy⟩
  · exact .inl (.inr (.inr hy))

/-! ## Sums and differences through registers

`vg_p384_add` and `vg_p384_sub` read and write their operands at `[rdi + r + d]` (`ixr`), the offsets in `rsi`,
`rbx` and `r15`; where those hold `a`, `b` and `o`, each instruction does what the inline code's does at
`[rdi + a + d]` (`Reloc`), so the inline code's proofs are theirs. -/

theorem ea_ixr {s : State} {r : Reg} {a : Nat} (hr : s.gpr r = BitVec.ofNat 64 a) (d : Nat) :
    s.ea (ixr r d) = s.ea (sc (a + d)) := by
  simp [State.ea, ixr, sc, hr, BitVec.ofInt_natCast, BitVec.add_assoc]
  rw [← Int.natCast_add, BitVec.ofInt_natCast, BitVec.ofNat_add]

theorem exec_movI {s : State} {r t : Reg} {a : Nat} (hr : s.gpr r = BitVec.ofNat 64 a) (d : Nat) :
    exec (.mov t (.mem (ixr r d))) s = exec (.mov t (.mem (sc (a + d)))) s := by
  show (readSrc s (.mem (ixr r d))).map _ = (readSrc s (.mem (sc (a + d)))).map _
  simp only [readSrc, ea_ixr hr]

theorem exec_aluI {s : State} {r t : Reg} {op : AluOp} {a : Nat} (hr : s.gpr r = BitVec.ofNat 64 a) (d : Nat) :
    exec (.alu op t (.mem (ixr r d))) s = exec (.alu op t (.mem (sc (a + d)))) s := by
  show execAlu op t (.mem (ixr r d)) s = execAlu op t (.mem (sc (a + d))) s
  simp only [execAlu, readSrc, ea_ixr hr]

theorem exec_storeI {s : State} {r t : Reg} {a : Nat} (hr : s.gpr r = BitVec.ofNat 64 a) (d : Nat) :
    exec (.store (ixr r d) t) s = exec (.store (sc (a + d)) t) s := by
  show s.store64 (s.ea (ixr r d)) (s.gpr t) = s.store64 (s.ea (sc (a + d))) (s.gpr t)
  rw [ea_ixr hr]

/-- `l'` runs as `l` from a state where each `(r, v)` of `rs` has `r = v`, which `l` does not write. -/
inductive Reloc (rs : List (Reg × Nat)) : List Instr → List Instr → Prop
  | nil : Reloc rs [] []
  | cons {i i' : Instr} {l l' : List Instr}
      (he : ∀ s : State, (∀ p ∈ rs, s.gpr p.1 = BitVec.ofNat 64 p.2) → exec i' s = exec i s)
      (hc : ∀ p ∈ rs, Taint.clobbers i p.1 = false) (h : Reloc rs l l') : Reloc rs (i :: l) (i' :: l')

theorem Reloc.append {rs : List (Reg × Nat)} :
    ∀ {a a' b b' : List Instr}, Reloc rs a a' → Reloc rs b b' → Reloc rs (a ++ b) (a' ++ b')
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons he hc h, hb => .cons he hc (h.append hb)

theorem Reloc.refl {rs : List (Reg × Nat)} :
    ∀ (l : List Instr), (∀ i ∈ l, ∀ p ∈ rs, Taint.clobbers i p.1 = false) → Reloc rs l l
  | [], _ => .nil
  | i :: l, h => .cons (fun _ _ => rfl) (h i (List.mem_cons_self ..))
      (Reloc.refl l fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem Reloc.runBlock_eq {rs : List (Reg × Nat)} :
    ∀ {l l' : List Instr}, Reloc rs l l' → ∀ s : State, (∀ p ∈ rs, s.gpr p.1 = BitVec.ofNat 64 p.2) →
      runBlock isa l' s = runBlock isa l s
  | _, _, .nil, _, _ => rfl
  | _, _, .cons (i := i) he hc h, s, hs => by
    rw [runBlock_cons, runBlock_cons, he s hs]
    cases e : exec i s with
    | none => rfl
    | some s' =>
      rw [runStep_some, runStep_some]
      exact h.runBlock_eq s' fun p hp => (exec_gpr (hc p hp) e).trans (hs p hp)

private theorem runBlock_of_wp {is : List Instr} {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    ∃ s', runBlock isa is s = some s' ∧ Q s' := by
  induction is generalizing s with
  | nil => exact ⟨s, rfl, WP.block_nil_iff.mp h⟩
  | cons i is ih =>
    obtain ⟨s₁, e₁, h₁⟩ := WP.block_cons_iff.mp h
    obtain ⟨s', e', q⟩ := ih h₁
    exact ⟨s', by rw [show runBlock isa (i :: is) s = (isa.exec i s).bind (runBlock isa is) from rfl, e₁,
      Option.bind_some]; exact e', q⟩

theorem Reloc.wp {rs : List (Reg × Nat)} {l l' : List Instr} (h : Reloc rs l l') {s : State}
    (hs : ∀ p ∈ rs, s.gpr p.1 = BitVec.ofNat 64 p.2) {Q : State → Prop} :
    WP isa (.block l') s Q ↔ WP isa (.block l) s Q := by
  have e := h.runBlock_eq s hs
  exact ⟨fun hw => WP.of_runBlock (e ▸ runBlock_of_wp hw), fun hw => WP.of_runBlock (e.symm ▸ runBlock_of_wp hw)⟩

theorem loads_reloc {rs : List (Reg × Nat)} {r : Reg} {a : Nat} (hr : (r, a) ∈ rs) :
    ∀ (ts : List Reg) (d : Nat), (∀ t ∈ ts, ∀ p ∈ rs, t ≠ p.1) → Reloc rs (loads ts (a + d)) (loadsI r ts d)
  | [], _, _ => .nil
  | t :: ts, d, h => .cons (fun s hs => exec_movI (hs _ hr) d)
      (fun p hp => by simp [reduceClobbers, reduceDstOf, h t (List.mem_cons_self ..) p hp])
      (by rw [show a + d + 8 = a + (d + 8) by omega]
          exact loads_reloc hr ts (d + 8) fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem chain_reloc {rs : List (Reg × Nat)} {r : Reg} {a : Nat} (hr : (r, a) ∈ rs) :
    ∀ (op op' : AluOp) (ts : List Reg) (d : Nat), (∀ t ∈ ts, ∀ p ∈ rs, t ≠ p.1) →
      Reloc rs (chain op op' ts (a + d)) (chainI r op op' ts d)
  | _, _, [], _, _ => .nil
  | op, op', t :: ts, d, h => .cons (fun s hs => exec_aluI (hs _ hr) d)
      (fun p hp => by simp [reduceClobbers, reduceDstOf, h t (List.mem_cons_self ..) p hp])
      (by rw [show a + d + 8 = a + (d + 8) by omega]
          exact chain_reloc hr op' op' ts (d + 8) fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem stores_reloc {rs : List (Reg × Nat)} {r : Reg} {a : Nat} (hr : (r, a) ∈ rs) :
    ∀ (ts : List Reg) (d : Nat), Reloc rs (stores ts (a + d)) (storesI r ts d)
  | [], _ => .nil
  | t :: ts, d => .cons (fun s hs => exec_storeI (hs _ hr) d) (fun p _ => rfl)
      (by rw [show a + d + 8 = a + (d + 8) by omega]; exact stores_reloc hr ts (d + 8))

theorem low6_apart {a b o : Nat} : ∀ t ∈ low 6, ∀ p ∈ ([(.rsi, a), (.rbx, b), (.r15, o)] : List (Reg × Nat)), t ≠ p.1 := by
  intro t ht p hp
  simp only [low, acc, List.take, List.mem_cons, List.not_mem_nil, or_false] at ht hp
  rcases hp with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem csub_keeps (M : Mod) {a b o : Nat} :
    ∀ i ∈ ([.alu32 .xor (top 6) (.reg (top 6)), .alu .adc (top 6) (.imm 0)] : List Instr) ++ csub M (low 6) (top 6),
      ∀ p ∈ ([(.rsi, a), (.rbx, b), (.r15, o)] : List (Reg × Nat)), Taint.clobbers i p.1 = false := by
  intro i hi p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have hc : ∀ i ∈ csub M (low 6) (top 6), Taint.clobbers i .rsi = false ∧ Taint.clobbers i .rbx = false ∧
      Taint.clobbers i .r15 = false := by
    have h : (csub M (low 6) (top 6)).all (fun i => !Taint.clobbers i .rsi && !Taint.clobbers i .rbx &&
        !Taint.clobbers i .r15) = true := by
      unfold csub
      cases M.sparse <;> rfl
    intro i hi
    simpa only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] using List.all_eq_true.mp h i hi
  rcases List.mem_append.mp hi with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> rfl
  · obtain ⟨c1, c2, c3⟩ := hc i hi
    rcases hp with rfl | rfl | rfl
    exacts [c1, c2, c3]

/-- The sum's code, through registers, as `addR`. -/
theorem add_reloc {M : Mod} (h6 : M.n = 6) (o a b : Nat) :
    Reloc [(.rsi, a), (.rbx, b), (.r15, o)] (VG.Impl.Mont.X86_64.addR M o a b)
      (loadsI .rsi (low 6) 0 ++ ([.alu32 .xor (top 6) (.reg (top 6))] : List Instr) ++
        chainI .rbx .add .adc (low 6) 0 ++ ([.alu .adc (top 6) (.imm 0)] : List Instr) ++ csub M (low 6) (top 6) ++
        storesI .r15 (low 6) 0) := by
  unfold VG.Impl.Mont.X86_64.addR
  rw [h6]
  have k := csub_keeps M (a := a) (b := b) (o := o)
  exact ((((loads_reloc (a := a) (by simp) (low 6) 0 low6_apart).append
    (Reloc.refl _ fun i hi => k i (List.mem_append_left _ (by simp at hi ⊢; exact .inl hi)))).append
    (chain_reloc (a := b) (by simp) .add .adc (low 6) 0 low6_apart)).append
    (Reloc.refl _ fun i hi => k i (List.mem_append_left _ (by simp at hi ⊢; exact .inr hi)))).append
    (Reloc.refl _ fun i hi => k i (List.mem_append_right _ hi)) |>.append
    (stores_reloc (a := o) (by simp) (low 6) 0)

/-- The difference's code, through registers, as `sub384`. -/
theorem sub_reloc (o a b : Nat) :
    Reloc [(.rsi, a), (.rbx, b), (.r15, o)] (VG.Impl.Mont.X86_64.sub384 o a b)
      (loadsI .rsi (low 6) 0 ++ chainI .rbx .sub .sbb (low 6) 0 ++ ([.alu .sbb .rax (.reg .rax)] : List Instr) ++
        p384MaskR .r14 ++ p384AddR .r14 (low 6) ++ storesI .r15 (low 6) 0) := by
  unfold VG.Impl.Mont.X86_64.sub384
  exact ((((loads_reloc (a := a) (by simp) (low 6) 0 low6_apart).append
    (chain_reloc (a := b) (by simp) .sub .sbb (low 6) 0 low6_apart)).append
    (Reloc.refl _ (by simp [reduceClobbers, reduceDstOf]))).append
    (Reloc.refl _ (by simp [p384MaskR, reduceClobbers, reduceDstOf]))).append
    (Reloc.refl _ (by simp [p384AddR, low, acc, reduceClobbers, reduceDstOf])) |>.append
    (stores_reloc (a := o) (by simp) (low 6) 0)

/-- A sum or difference by its call (`vg_p384_add`, `vg_p384_sub`): the offsets into `rsi`, `rbx`, `r15`, then
the code through them (`B`), which runs as the inline code (`fop_ok`). -/
theorem opCall_ok (h : PCtx M size Sl) (hm : UnitMod m (2 ^ (64 * 6))) {f : FOp} {o a b : Nat}
    (hf : f.out = o ∧ f.ins = [a, b]) {B L : List Instr} (hB : Reloc [(.rsi, a), (.rbx, b), (.r15, o)] L B)
    (hL : opCode M f = L) (hsc : scalCode (.block (opCode M f)) = true)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hS : ∀ x ∈ f.out :: f.ins, Sl x) (hR : ∀ x ∈ f.ins, x ∈ V)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ n s) :
    WP isa (.seq (.block (opArgs o a b)) (.block B)) s fun s' => Fr pClob base (PW [f.out]) s s' ∧
      Inv M base size m Sl (f.out :: V) (f.run E) s' ∧ SelOk base size m₀ idx inc σ n s' ∧ XKeep s s' := by
  have hn := hI.scr.nowrap
  have hsz : CTR + 16 ≤ size := by have h1 := h.sz; unfold CTR; omega_using [h1]
  obtain ⟨ho, hi⟩ := hf
  have so : Sl o := ho ▸ hS f.out (List.mem_cons_self ..)
  have sa : Sl a := hS a (List.mem_cons_of_mem _ (by rw [hi]; exact List.mem_cons_self ..))
  have sb : Sl b := hS b (List.mem_cons_of_mem _ (by rw [hi]; simp))
  rw [show opArgs o a b = movs [(.rsi, a), (.rbx, b), (.r15, o)] from rfl]
  refine WP.seq (WP.mono (WP.vecKeep (movs_scal _) (movs_ok _ s (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h.lt31 sa, h.lt31 sb, h.lt31 so⟩) (by simp only [List.map_cons, List.map_nil]; decide)))
    fun t ⟨⟨hg, hk⟩, hx, _⟩ => ?_)
  have ht : Fr [.rsi, .rbx, .r15] base (fun _ => False) s t := Fr.of_keeps hk
  have em : t.mem = s.mem := hk.2.1
  have hIt : Inv M base size m Sl V E t := ⟨ht.scr hI.scr (by decide), by rw [em]; exact hI.mod, hI.sl,
    fun x hx => by rw [em]; exact hI.lt x hx, fun x hx => by rw [em]; exact hI.val x hx⟩
  rw [hB.wp hg, ← hL]
  have hm' : UnitMod m (2 ^ (64 * M.n)) := by rw [h.n6]; exact hm
  refine WP.mono (WP.vecKeep hsc (fop_ok h.lay hm' hIt hS hR)) fun s' ⟨⟨hk', hI'⟩, hx', _⟩ => ?_
  have hf := fr_of_opKeep h hk'
  have hO := h.out f.out (hS f.out (List.mem_cons_self ..))
  have hl := h.le (hS f.out (List.mem_cons_self ..))
  have hfs : Fr pClob base (fun y => (f.out ≤ y ∧ y < f.out + 48) ∨ (P2H ≤ y ∧ y < P2H + 48)) s s' :=
    (ht.mono (fun r hr => by revert r; decide) fun _ h => h.elim).trans hf
  refine ⟨hfs.mono (fun r hr => hr) fun y hy => pw_of (List.mem_singleton_self _) hy, hI', ?_,
    XKeep.of_eq (hx'.trans hx)⟩
  refine SelOk.of_fr hσ hfs (fun y hy => ?_) hn hsz fun x _ => by rw [hx', hx]
  rcases hy with hy | hy
  · refine ⟨by omega_using [hy.2, hl], fun hw => hO y hy.1 hy.2 (tmp_selW hw)⟩
  · unfold P2H at hy; have h1 := h.sz; unfold selW COLP CTR; omega_using [hy, h1]

/-- One step. -/
theorem pstep_ok (h : PCtx M size Sl) (hp : m = p384) (hm : UnitMod m (2 ^ (64 * 6))) {st : PStep} (hok : st.ok = true)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hS : ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, Sl x) (hR : readsOk st.ops V = true)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + st.units) s) :
    WP isa (st.code M).inline s fun s' => Fr pClob base (PW (st.ops.map FOp.out)) s s' ∧
      Inv M base size m Sl (validAfter st.ops V) (runOps st.ops E) s' ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc st.units σ) n s' ∧ XKeep s s' := by
  have hn := hI.scr.nowrap
  have hsz : CTR + 16 ≤ size := by have h1 := h.sz; unfold CTR; omega_using [h1]
  cases st with
  | op o =>
    have hS' := hS o (List.mem_singleton_self _)
    have hR' : ∀ x ∈ o.ins, x ∈ V := by
      simp only [PStep.ops, readsOk, Bool.and_true, List.all_eq_true, decide_eq_true_eq] at hR; exact hR
    cases o with
    | mul => exact absurd hok (by simp [PStep.ok])
    | add o a b =>
      exact opCall_ok h hm (f := .add o a b) ⟨rfl, rfl⟩ (add_reloc h.n6 o a b) (h.addE o a b) (h.scal o a b).1
        hI hS' hR' hσ
    | sub o a b =>
      exact opCall_ok h hm (f := .sub o a b) ⟨rfl, rfl⟩ (sub_reloc o a b) (h.subE o a b) (h.scal o a b).2
        hI hS' hR' hσ
  | mul2 o1 a1 b1 o2 a2 b2 =>
    simp only [PStep.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨q1, q2⟩, q3⟩ := hok
    simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FOp.out,
      FOp.ins] at hS
    obtain ⟨⟨so1, sa1, sb1⟩, so2, sa2, sb2⟩ := hS
    simp only [PStep.ops, readsOk, FOp.ins, FOp.out, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons] at hR
    obtain ⟨⟨ra1, rb1⟩, ra2, rb2⟩ := hR
    have ra2' : a2 ∈ V := ra2.resolve_left (Ne.symm q1)
    have rb2' : b2 ∈ V := rb2.resolve_left (Ne.symm q2)
    show WP isa (.seq (.block (mul2Args o1 a1 b1 o2 a2 b2)) mul2Body) s _
    rw [mul2Args_eq]
    refine WP.seq (WP.mono (WP.vecKeep (movs_scal _) (movs_ok _ s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.lt31 sa1, h.lt31 sb1, h.lt31 so1, h.lt31 sa2, h.lt31 sb2, h.lt31 so2⟩) (by simp only [List.map_cons, List.map_nil]; decide)))
      fun t ⟨⟨hg, hk⟩, hx, _⟩ => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    have ht : Fr [.rsi, .r12, .rbx, .r14, .r15, .r13] base (fun _ => False) s t := Fr.of_keeps hk
    have hs := ht.scr hI.scr (by decide)
    have hσt := SelOk.of_fr hσ ht (fun _ h => h.elim) hn hsz fun x _ => by rw [hx]
    have hlt := hI.lt
    have hval := hI.val
    rw [h.n6] at hlt hval
    have em : t.mem = s.mem := hk.2.1
    have hmod : wordsVal t.mem base modOff 6 = p384 := by
      have hv := hI.mod.val; rw [h.n6, h.mo] at hv; rw [em]; exact hv.trans hp
    refine WP.mono (mul2_ok hs h.sz (h.ne0 _ sb1) g1 g2 g3 g4 g5 g6 (h.le sa1) (h.le sb1) (h.le so1) (h.le sa2) (h.le sb2) (h.le so2)
      (h.out _ sa1) (h.out _ sb1) (h.out _ so1) (h.out _ sa2) (h.out _ sb2) (h.out _ so2)
      (h.apart so1 sa2 q1) (h.apart so1 sb2 q2) (h.apart so1 so2 q3) (h.moA so1) (h.moA so2) hmod
      (by rw [em, ← hp]; exact hlt a1 ra1) (by rw [em, ← hp]; exact hlt b1 rb1) (by rw [em, ← hp]; exact hlt a2 ra2')
      (by rw [em, ← hp]; exact hlt b2 rb2') hσt) fun s' ⟨r1, e1, r2, e2, σ', f, x'⟩ => ?_
    have hf : Fr pClob base (PW [o1, o2]) s s' := (ht.mono (fun r hr => by revert r; decide) fun _ h => h.elim).trans
      (f.mono (fun r hr => by revert r; decide) fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr ⟨o1, List.mem_cons_self .., hy⟩
        · exact .inr ⟨o2, List.mem_cons_of_mem _ (List.mem_singleton_self _), hy⟩)
    rw [em, ← hp] at e1 e2
    rw [← hp] at r1 r2
    refine ⟨hf, ?_, σ', (XKeep.of_eq hx).trans x'⟩
    show Inv M base size m Sl (o2 :: o1 :: V)
      (Fun.update (Fun.update E o1 (E a1 * E b1)) o2 (Fun.update E o1 (E a1 * E b1) a2 *
        Fun.update E o1 (E a1 * E b1) b2)) s'
    rw [Fun.update_of_ne (Ne.symm q1), Fun.update_of_ne (Ne.symm q2)]
    refine Inv.upd2 h hI hf rdi_pClob so1 so2 q3 r1 ?_ r2 ?_
    · rw [toM_mul hm e1, hval a1 ra1, hval b1 rb1]
    · rw [toM_mul hm e2, hval a2 ra2', hval b2 rb2']
  | sqr2 o1 a1 o2 a2 =>
    simp only [PStep.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨q1, q3⟩ := hok
    simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FOp.out,
      FOp.ins] at hS
    obtain ⟨⟨so1, sa1, -⟩, so2, sa2, -⟩ := hS
    simp only [PStep.ops, readsOk, FOp.ins, FOp.out, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons, and_self] at hR
    obtain ⟨ra1, ra2⟩ := hR
    have ra2' : a2 ∈ V := ra2.resolve_left (Ne.symm q1)
    show WP isa (.seq (.block (sqr2Args o1 a1 o2 a2)) mul2Body) s _
    rw [sqr2Args_eq]
    refine WP.seq (WP.mono (WP.vecKeep (movs_scal _) (movs_ok _ s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.lt31 sa1, by decide, h.lt31 so1, h.lt31 sa2, h.lt31 so2⟩) (by simp only [List.map_cons, List.map_nil]; decide)))
      fun t ⟨⟨hg, hk⟩, hx, _⟩ => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg
    obtain ⟨g1, g2, g3, g4, g6⟩ := hg
    have ht : Fr [.rsi, .r12, .rbx, .r14, .r13] base (fun _ => False) s t := Fr.of_keeps hk
    have hs := ht.scr hI.scr (by decide)
    have hσt := SelOk.of_fr hσ ht (fun _ h => h.elim) hn hsz fun x _ => by rw [hx]
    have hlt := hI.lt
    have hval := hI.val
    rw [h.n6] at hlt hval
    have em : t.mem = s.mem := hk.2.1
    have hmod : wordsVal t.mem base modOff 6 = p384 := by
      have hv := hI.mod.val; rw [h.n6, h.mo] at hv; rw [em]; exact hv.trans hp
    refine WP.mono (sqr2_ok hs h.sz g1 g2 g3 g4 g6 (h.le sa1) (h.le so1) (h.le sa2) (h.le so2)
      (h.out _ sa1) (h.out _ so1) (h.out _ sa2) (h.out _ so2)
      (h.apart so1 sa2 q1) (h.apart so1 so2 q3) (h.moA so1) (h.moA so2) hmod
      (by rw [em, ← hp]; exact hlt a1 ra1) (by rw [em, ← hp]; exact hlt a2 ra2') hσt) fun s' ⟨r1, e1, r2, e2, σ', f, x'⟩ => ?_
    have hf : Fr pClob base (PW [o1, o2]) s s' := (ht.mono (fun r hr => by revert r; decide) fun _ h => h.elim).trans
      (f.mono (fun r hr => by revert r; decide) fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr ⟨o1, List.mem_cons_self .., hy⟩
        · exact .inr ⟨o2, List.mem_cons_of_mem _ (List.mem_singleton_self _), hy⟩)
    rw [em, ← hp] at e1 e2
    rw [← hp] at r1 r2
    refine ⟨hf, ?_, σ', (XKeep.of_eq hx).trans x'⟩
    show Inv M base size m Sl (o2 :: o1 :: V)
      (Fun.update (Fun.update E o1 (E a1 * E a1)) o2 (Fun.update E o1 (E a1 * E a1) a2 *
        Fun.update E o1 (E a1 * E a1) a2)) s'
    rw [Fun.update_of_ne (Ne.symm q1)]
    refine Inv.upd2 h hI hf rdi_pClob so1 so2 q3 r1 ?_ r2 ?_
    · rw [toM_mul hm e1, hval a1 ra1]
    · rw [toM_mul hm e2, hval a2 ra2']

/-! ## Steps one after the other -/

theorem readsOk_append : ∀ (a b : List FOp) (V : List Nat),
    readsOk (a ++ b) V = (readsOk a V && readsOk b (validAfter a V))
  | [], _, _ => rfl
  | op :: a, b, V => by
    simp only [List.cons_append, readsOk, validAfter, readsOk_append a b, Bool.and_assoc]

theorem validAfter_append : ∀ (a b : List FOp) (V : List Nat), validAfter (a ++ b) V = validAfter b (validAfter a V)
  | [], _, _ => rfl
  | op :: a, b, V => validAfter_append a b (op.out :: V)

theorem runOps_append {F : Type _} [Lean.Grind.CommRing F] (a b : List FOp) (e : Nat → F) :
    runOps (a ++ b) e = runOps b (runOps a e) := List.foldl_append ..

theorem stepN_add (m₀ : Mem) (idx inc : BitVec 128) : ∀ (a b : Nat) (σ : Sel),
    stepN m₀ idx inc (a + b) σ = stepN m₀ idx inc b (stepN m₀ idx inc a σ)
  | 0, b, σ => by rw [Nat.zero_add]; rfl
  | a + 1, b, σ => by rw [Nat.succ_add, stepN, stepN, stepN_add m₀ idx inc a b]

theorem PW.mono {os os' : List Nat} (h : ∀ o ∈ os, o ∈ os') {y : Nat} (hy : PW os y) : PW os' y := by
  rcases hy with hy | ⟨o, ho, hy⟩
  · exact .inl hy
  · exact .inr ⟨o, h o ho, hy⟩

/-- The units of steps. -/
def units (l : List PStep) : Nat := (l.map PStep.units).sum

theorem units_cons (st : PStep) (l : List PStep) : units (st :: l) = st.units + units l := by
  simp only [units, List.map_cons, List.sum_cons]

/-- Steps one after the other. -/
theorem psteps_ok (h : PCtx M size Sl) (hp : m = p384) (hm : UnitMod m (2 ^ (64 * 6))) {m₀ : Mem} {idx inc : BitVec 128} :
    ∀ (l : List PStep) {V : List Nat} {E : Nat → Fin m} {s : State} {σ : Sel} {n : Nat},
      (∀ st ∈ l, st.ok = true) → (∀ st ∈ l, ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, Sl x) →
      readsOk (l.flatMap PStep.ops) V = true → Inv M base size m Sl V E s →
      SelOk base size m₀ idx inc σ (n + units l) s →
      WP isa (pprog M l).inline s fun s' => Fr pClob base (PW ((l.flatMap PStep.ops).map FOp.out)) s s' ∧
        Inv M base size m Sl (validAfter (l.flatMap PStep.ops) V) (runOps (l.flatMap PStep.ops) E) s' ∧
        SelOk base size m₀ idx inc (stepN m₀ idx inc (units l) σ) n s' ∧ XKeep s s'
  | [], V, E, s, σ, n, _, _, _, hI, hσ => WP.block_nil ⟨Fr.refl _ _ _ _, hI, hσ, fun _ _ _ _ => rfl⟩
  | [st], V, E, s, σ, n, hok, hS, hR, hI, hσ => by
    rw [show [st].flatMap PStep.ops = st.ops by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]] at hR ⊢
    rw [show units [st] = st.units by simp only [units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]] at hσ ⊢
    exact pstep_ok h hp hm (hok st (List.mem_singleton_self _)) hI (hS st (List.mem_singleton_self _)) hR hσ
  | st :: st' :: l, V, E, s, σ, n, hok, hS, hR, hI, hσ => by
    show WP isa (.seq (st.code M).inline (pprog M (st' :: l)).inline) s _
    rw [List.flatMap_cons, readsOk_append, Bool.and_eq_true] at hR
    rw [units_cons, Nat.add_comm st.units, ← Nat.add_assoc] at hσ
    refine WP.seq (WP.mono (pstep_ok h hp hm (hok st (List.mem_cons_self ..)) hI (hS st (List.mem_cons_self ..)) hR.1 hσ)
      fun s₁ ⟨f₁, I₁, σ₁, x₁⟩ => ?_)
    refine WP.mono (psteps_ok h hp hm (st' :: l) (fun t ht => hok t (List.mem_cons_of_mem _ ht))
      (fun t ht => hS t (List.mem_cons_of_mem _ ht)) hR.2 I₁ σ₁) fun s₂ ⟨f₂, I₂, σ₂, x₂⟩ => ?_
    rw [show (st :: st' :: l).flatMap PStep.ops = st.ops ++ (st' :: l).flatMap PStep.ops from rfl, List.map_append, validAfter_append, runOps_append, units_cons st,
      stepN_add]
    refine ⟨?_, I₂, σ₂, x₁.trans x₂⟩
    exact (f₁.mono (fun r hr => hr) fun y hy => PW.mono (fun o ho => List.mem_append_left _ ho) hy).trans
      (f₂.mono (fun r hr => hr) fun y hy => PW.mono (fun o ho => List.mem_append_right _ ho) hy)

end

/-! ## The formulas on numbered slots -/

/-- The slots in order: `x, y, zz, zzz, xs, ys, t0, …, t6, one, zero`. -/
def pAll (S : PSl) : List Nat :=
  [S.x, S.y, S.zz, S.zzz, S.xs, S.ys, S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, S.t6, S.one, S.zero]

/-- The slots the formulas write: all but `one` and `zero`. -/
def pWr (S : PSl) : List Nat := (pAll S).take 13

/-- Slot `i` (`zero` past the last). -/
def pσ (S : PSl) (i : Nat) : Nat := (pAll S).getD i S.zero

/-- The slots numbered. -/
def numS : PSl := ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14⟩

def pRen (f : Nat → Nat) : PStep → PStep
  | .op o => .op (o.rename f)
  | .mul2 o1 a1 b1 o2 a2 b2 => .mul2 (f o1) (f a1) (f b1) (f o2) (f a2) (f b2)
  | .sqr2 o1 a1 o2 a2 => .sqr2 (f o1) (f a1) (f o2) (f a2)

theorem maddP_eq (S : PSl) : maddP S = (maddP numS).map (pRen (pσ S)) := rfl

theorem dblP_eq (S : PSl) : dblP S = (dblP numS).map (pRen (pσ S)) := rfl

theorem flat_rename (f : Nat → Nat) : ∀ l : List PStep,
    (l.map (pRen f)).flatMap PStep.ops = (l.flatMap PStep.ops).map (FOp.rename f)
  | [] => rfl
  | st :: l => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, flat_rename f l]
    cases st <;> rfl

theorem ok_rename {f : Nat → Nat} (hf : ∀ i j, i < 15 → j < 15 → f i = f j → i = j) :
    ∀ st : PStep, (∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, x < 15) → st.ok = true → (pRen f st).ok = true := by
  intro st hs hok
  cases st with
  | op o =>
    cases o with
    | mul => simp [PStep.ok] at hok
    | add => rfl
    | sub => rfl
  | mul2 o1 a1 b1 o2 a2 b2 =>
    simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FOp.out,
      FOp.ins] at hs
    simp only [PStep.ok, pRen, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok ⊢
    exact ⟨⟨fun e => hok.1.1 (hf _ _ hs.1.1 hs.2.2.1 e), fun e => hok.1.2 (hf _ _ hs.1.1 hs.2.2.2 e)⟩,
      fun e => hok.2 (hf _ _ hs.1.1 hs.2.1 e)⟩
  | sqr2 o1 a1 o2 a2 =>
    simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FOp.out,
      FOp.ins] at hs
    simp only [PStep.ok, pRen, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok ⊢
    exact ⟨fun e => hok.1 (hf _ _ hs.1.1 hs.2.2.1 e), fun e => hok.2 (hf _ _ hs.1.1 hs.2.1 e)⟩

/-- The doubling's formulas with `ZZ` unscaled by the product with `one`. -/
def dblPF {F : Type _} [Lean.Grind.CommRing F] (X Y ZZ ZZZ O : F) : F × F × F × F :=
  let t0 := Y + Y; let t2 := ZZ * O; let t1 := t0 * t0; let t3 := X - t2; let t4 := X + t2; let t5 := t0 * t1
  let t6 := X * t1; let xs := t3 * t4; let zz := t1 * ZZ; let t3 := xs + xs; let t3 := t3 + xs
  let zzz := t5 * ZZZ; let t4 := t5 * Y; let xs := t3 * t3; let x := xs - t6; let x := x - t6
  let t6 := t6 - x; let xs := t3 * t6; let y := xs - t4
  (x, y, zz, zzz)

theorem maddN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps ((maddP numS).flatMap PStep.ops) e 0, runOps ((maddP numS).flatMap PStep.ops) e 1,
      runOps ((maddP numS).flatMap PStep.ops) e 2, runOps ((maddP numS).flatMap PStep.ops) e 3) =
      maddZF (e 0) (e 1) (e 2) (e 4) (e 5) (e 3) := rfl

theorem dblN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps ((dblP numS).flatMap PStep.ops) e 0, runOps ((dblP numS).flatMap PStep.ops) e 1,
      runOps ((dblP numS).flatMap PStep.ops) e 2, runOps ((dblP numS).flatMap PStep.ops) e 3) =
      dblPF (e 0) (e 1) (e 2) (e 3) (e 13) := rfl

theorem maddN_facts : (∀ st ∈ maddP numS, st.ok = true ∧ ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, x < 15) ∧
    (∀ op ∈ (maddP numS).flatMap PStep.ops, op.out < 13) ∧
    readsOk ((maddP numS).flatMap PStep.ops) [0, 1, 2, 3, 4, 5] = true ∧ units (maddP numS) = 16 := by decide

theorem dblN_facts : (∀ st ∈ dblP numS, st.ok = true ∧ ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, x < 15) ∧
    (∀ op ∈ (dblP numS).flatMap PStep.ops, op.out < 13) ∧
    readsOk ((dblP numS).flatMap PStep.ops) [0, 1, 2, 3, 13, 14] = true ∧ units (dblP numS) = 19 := by decide

/-- The slots are distinct. -/
def PNd (S : PSl) : Prop := (pAll S).Nodup

theorem pσ_lt (S : PSl) {i : Nat} (hi : i < 15) : pσ S i = (pAll S)[i]'(by simp only [pAll, List.length_cons, List.length_nil]; omega_using [hi]) := by
  unfold pσ; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem pσ_ge (S : PSl) {i : Nat} (hi : 15 ≤ i) : pσ S i = S.zero := by
  unfold pσ; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [pAll, List.length_cons, List.length_nil]; omega_using [hi])]; rfl

theorem pσ_inj {S : PSl} (hS : PNd S) {i j : Nat} (hi : i < 15) (hj : j < 15) (h : pσ S i = pσ S j) : i = j := by
  rw [pσ_lt S hi, pσ_lt S hj] at h
  exact hS.getElem_inj.mp h

/-- `σ` is one to one on what the formulas write. -/
theorem pσ_out {S : PSl} (hS : PNd S) {o : Nat} (ho : o < 13) : ∀ y, pσ S y = pσ S o → y = o := by
  intro y hy
  by_cases hy15 : y < 15
  · exact pσ_inj hS hy15 (by omega_using [ho]) hy
  · rw [pσ_ge S (by omega_using [hy15]), show S.zero = pσ S 14 from rfl] at hy
    exact absurd (pσ_inj hS (by decide) (by omega_using [ho]) hy) (by omega_using [ho])

theorem pσ_mem (S : PSl) (i : Nat) : pσ S i ∈ pAll S := by
  by_cases hi : i < 15
  · rw [pσ_lt S hi]; exact List.getElem_mem _
  · rw [pσ_ge S (by omega_using [hi])]; simp [pAll]

theorem pσ_wr (S : PSl) {i : Nat} (hi : i < 13) : pσ S i ∈ pWr S := by
  rw [pσ_lt S (by omega_using [hi]), pWr]
  exact List.mem_iff_getElem.mpr ⟨i, by simp only [pAll, List.length_take, List.length_cons, List.length_nil]; omega_using [hi],
    by rw [List.getElem_take]⟩

/-! ## Scaling -/

/-- The mixed addition of a sum whose `ZZ` and `ZZZ` are scaled by `r` and an entry by `ρ = r⁻¹` is the sum's,
`ZZ` and `ZZZ` scaled by `r`. -/
theorem maddZF_scale {F : Type _} [Lean.Grind.CommRing F] {ρ r : F} (h : ρ * r = 1) (X Y ZZ ZZZ x y : F) :
    maddZF X Y (ZZ * r) (x * ρ) (y * ρ) (ZZZ * r) = ((maddZF X Y ZZ x y ZZZ).1, (maddZF X Y ZZ x y ZZZ).2.1,
      (maddZF X Y ZZ x y ZZZ).2.2.1 * r, (maddZF X Y ZZ x y ZZZ).2.2.2 * r) := by
  have e1 : x * ρ * (ZZ * r) = x * ZZ := by grind
  have e2 : y * ρ * (ZZZ * r) = y * ZZZ := by grind
  simp only [maddZF, e1, e2, Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> grind

/-- The doubling of a sum whose `ZZ` and `ZZZ` are scaled by `r`, `one` holding `ρ = r⁻¹`. -/
theorem dblPF_scale {F : Type _} [Lean.Grind.CommRing F] {ρ r : F} (h : ρ * r = 1) (X Y ZZ ZZZ : F) :
    dblPF X Y (ZZ * r) (ZZZ * r) ρ = ((dblZF X Y ZZ ZZZ).1, (dblZF X Y ZZ ZZZ).2.1,
      (dblZF X Y ZZ ZZZ).2.2.1 * r, (dblZF X Y ZZ ZZZ).2.2.2 * r) := by
  have e1 : ZZ * r * ρ = ZZ := by grind
  simp only [dblPF, dblZF, e1, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## The formulas on the slots -/

theorem ops_rename (f : Nat → Nat) (st : PStep) : (pRen f st).ops = st.ops.map (FOp.rename f) := by
  cases st <;> rfl

theorem units_rename (f : Nat → Nat) (st : PStep) : (pRen f st).units = st.units := by
  cases st <;> rfl

theorem units_map (f : Nat → Nat) : ∀ l : List PStep, units (l.map (pRen f)) = units l
  | [] => rfl
  | st :: l => by rw [List.map_cons, units_cons, units_cons, units_rename, units_map f l]

theorem slot_rename {f : Nat → Nat} {op : FOp} {x : Nat} (h : x ∈ (op.rename f).out :: (op.rename f).ins) :
    ∃ y, x = f y := by
  cases op <;> simp only [FOp.rename, FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with h | h | h <;> exact ⟨_, h⟩

/-- What steps on numbered slots, renamed to `S`'s, need of `S` (`psteps_ok`). -/
theorem steps_facts {S : PSl} (hnd : PNd S) {Sl : Nat → Prop} (hSl : ∀ x ∈ pAll S, Sl x) {N : List PStep}
    (hN : ∀ st ∈ N, st.ok = true ∧ ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, x < 15) :
    (∀ st ∈ N.map (pRen (pσ S)), st.ok = true) ∧
      (∀ st ∈ N.map (pRen (pσ S)), ∀ op ∈ st.ops, ∀ x ∈ op.out :: op.ins, Sl x) := by
  refine ⟨fun st hst => ?_, fun st hst op hop x hx => ?_⟩
  · obtain ⟨st₀, h₀, rfl⟩ := List.mem_map.mp hst
    exact ok_rename (fun i j hi hj e => pσ_inj hnd hi hj e) st₀ (hN st₀ h₀).2 (hN st₀ h₀).1
  · obtain ⟨st₀, -, rfl⟩ := List.mem_map.mp hst
    rw [ops_rename] at hop
    obtain ⟨op₀, -, rfl⟩ := List.mem_map.mp hop
    obtain ⟨y, rfl⟩ := slot_rename hx
    exact hSl _ (pσ_mem S y)

theorem outs_wr {S : PSl} {N : List PStep} (hN : ∀ op ∈ N.flatMap PStep.ops, op.out < 13) :
    ∀ o ∈ ((N.map (pRen (pσ S))).flatMap PStep.ops).map FOp.out, o ∈ pWr S := by
  intro o ho
  rw [flat_rename] at ho
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp ho
  obtain ⟨op₀, h₀, rfl⟩ := List.mem_map.mp hop
  rw [FOp.out_rename]
  exact pσ_wr S (hN op₀ h₀)

theorem outs_in {S : PSl} {N : List PStep} {I : List Nat} (hN : ∀ op ∈ N.flatMap PStep.ops, op.out ∈ I) :
    ∀ o ∈ ((N.map (pRen (pσ S))).flatMap PStep.ops).map FOp.out, o ∈ I.map (pσ S) := by
  intro o ho
  rw [flat_rename] at ho
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp ho
  obtain ⟨op₀, h₀, rfl⟩ := List.mem_map.mp hop
  rw [FOp.out_rename]
  exact List.mem_map_of_mem (hN op₀ h₀)

/-- Renamed steps keep what they do not write. -/
theorem run_keep {F : Type _} [Lean.Grind.CommRing F] {S : PSl} {N : List PStep} {I : List Nat}
    (hN : ∀ op ∈ N.flatMap PStep.ops, op.out ∈ I) (e : Nat → F) {x : Nat} (hx : x ∉ I.map (pσ S)) :
    runOps ((N.map (pRen (pσ S))).flatMap PStep.ops) e x = e x :=
  runOps_of_not_out _ e fun op hop e' => hx (e' ▸ outs_in hN op.out (List.mem_map_of_mem hop))

/-- What the mixed addition writes, numbered. -/
def maddI : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12]
/-- What the doubling writes, numbered. -/
def dblI : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]

theorem maddN_outs : ∀ op ∈ (maddP numS).flatMap PStep.ops, op.out ∈ maddI := by decide
theorem dblN_outs : ∀ op ∈ (dblP numS).flatMap PStep.ops, op.out ∈ dblI := by decide

theorem run_rename {F : Type _} [Lean.Grind.CommRing F] {S : PSl} (hnd : PNd S) {N : List PStep}
    (hN : ∀ op ∈ N.flatMap PStep.ops, op.out < 13) (e : Nat → F) (i : Nat) :
    runOps ((N.map (pRen (pσ S))).flatMap PStep.ops) e (pσ S i) = runOps (N.flatMap PStep.ops) (fun y => e (pσ S y)) i := by
  rw [flat_rename]
  exact congrFun (runOps_rename (pσ S) _ e fun op hop => pσ_out hnd (hN op hop)) i

theorem maddP_run {F : Type _} [Lean.Grind.CommRing F] {S : PSl} (hnd : PNd S) (e : Nat → F) :
    (runOps ((maddP S).flatMap PStep.ops) e S.x, runOps ((maddP S).flatMap PStep.ops) e S.y,
      runOps ((maddP S).flatMap PStep.ops) e S.zz, runOps ((maddP S).flatMap PStep.ops) e S.zzz) =
      maddZF (e S.x) (e S.y) (e S.zz) (e S.xs) (e S.ys) (e S.zzz) := by
  rw [maddP_eq]
  have k := run_rename hnd maddN_facts.2.1 e
  exact (congr (congrArg Prod.mk (k 0)) (congr (congrArg Prod.mk (k 1)) (congr (congrArg Prod.mk (k 2)) (k 3)))).trans
    (maddN_run _)

theorem dblP_run {F : Type _} [Lean.Grind.CommRing F] {S : PSl} (hnd : PNd S) (e : Nat → F) :
    (runOps ((dblP S).flatMap PStep.ops) e S.x, runOps ((dblP S).flatMap PStep.ops) e S.y,
      runOps ((dblP S).flatMap PStep.ops) e S.zz, runOps ((dblP S).flatMap PStep.ops) e S.zzz) =
      dblPF (e S.x) (e S.y) (e S.zz) (e S.zzz) (e S.one) := by
  rw [dblP_eq]
  have k := run_rename hnd dblN_facts.2.1 e
  exact (congr (congrArg Prod.mk (k 0)) (congr (congrArg Prod.mk (k 1)) (congr (congrArg Prod.mk (k 2)) (k 3)))).trans
    (dblN_run _)

theorem one_zero_wr {S : PSl} (hnd : PNd S) : S.one ∉ pWr S ∧ S.zero ∉ pWr S := by
  have hnd' : (pWr S ++ [S.one, S.zero]).Nodup := hnd
  have hd := (List.nodup_append.mp hnd').2.2
  exact ⟨fun h => hd _ h _ (List.mem_cons_self ..) rfl,
    fun h => hd _ h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl⟩

section
variable {M : Mod} {base : Addr} {size : Nat} {Sl : Nat → Prop} {m : Nat} [NeZero m]

/-- The mixed addition by steps: `X, Y, ZZ, ZZZ` follow `maddZF`, with sixteen units of the selection. -/
theorem maddP_ok (h : PCtx M size Sl) (hp : m = p384) (hm : UnitMod m (2 ^ (64 * 6))) {S : PSl} (hnd : PNd S)
    (hSl : ∀ x ∈ pAll S, Sl x) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ [S.x, S.y, S.zz, S.zzz, S.xs, S.ys], x ∈ V)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 16) s) :
    WP isa (pprog M (maddP S)).inline s fun s' => Fr pClob base (PW (maddI.map (pσ S))) s s' ∧
      Inv M base size m Sl V (runOps ((maddP S).flatMap PStep.ops) E) s' ∧
      (∀ x, x ∉ maddI.map (pσ S) → runOps ((maddP S).flatMap PStep.ops) E x = E x) ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc 16 σ) n s' ∧ XKeep s s' := by
  obtain ⟨hok, hS⟩ := steps_facts hnd hSl maddN_facts.1
  have hR : readsOk (((maddP numS).map (pRen (pσ S))).flatMap PStep.ops) V = true := by
    rw [flat_rename]
    exact readsOk_mono (readsOk_rename (pσ S) maddN_facts.2.2.1) fun x hx => hV x (by
      simp only [List.map_cons, List.map_nil] at hx; exact hx)
  have hu : units ((maddP numS).map (pRen (pσ S))) = 16 := by rw [units_map]; exact maddN_facts.2.2.2
  rw [maddP_eq]
  refine WP.mono (psteps_ok (m₀ := m₀) (idx := idx) (inc := inc) (σ := σ) (n := n) h hp hm _ hok hS hR hI (by rw [hu]; exact hσ)) fun s' ⟨f, I, σ', x⟩ => ?_
  rw [hu] at σ'
  exact ⟨f.mono (fun r hr => hr) fun y hy => PW.mono (outs_in maddN_outs) hy,
    I.sub fun x hx => (mem_validAfter _ _).mpr (.inl hx), fun x hx => run_keep maddN_outs E hx, σ', x⟩

/-- The doubling by steps: `X, Y, ZZ, ZZZ` follow `dblPF`, with nineteen units of the selection. -/
theorem dblP_ok (h : PCtx M size Sl) (hp : m = p384) (hm : UnitMod m (2 ^ (64 * 6))) {S : PSl} (hnd : PNd S)
    (hSl : ∀ x ∈ pAll S, Sl x) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ [S.x, S.y, S.zz, S.zzz, S.one, S.zero], x ∈ V)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 19) s) :
    WP isa (pprog M (dblP S)).inline s fun s' => Fr pClob base (PW (dblI.map (pσ S))) s s' ∧
      Inv M base size m Sl V (runOps ((dblP S).flatMap PStep.ops) E) s' ∧
      (∀ x, x ∉ dblI.map (pσ S) → runOps ((dblP S).flatMap PStep.ops) E x = E x) ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc 19 σ) n s' ∧ XKeep s s' := by
  obtain ⟨hok, hS⟩ := steps_facts hnd hSl dblN_facts.1
  have hR : readsOk (((dblP numS).map (pRen (pσ S))).flatMap PStep.ops) V = true := by
    rw [flat_rename]
    exact readsOk_mono (readsOk_rename (pσ S) dblN_facts.2.2.1) fun x hx => hV x (by
      simp only [List.map_cons, List.map_nil] at hx; exact hx)
  have hu : units ((dblP numS).map (pRen (pσ S))) = 19 := by rw [units_map]; exact dblN_facts.2.2.2
  rw [dblP_eq]
  refine WP.mono (psteps_ok (m₀ := m₀) (idx := idx) (inc := inc) (σ := σ) (n := n) h hp hm _ hok hS hR hI (by rw [hu]; exact hσ)) fun s' ⟨f, I, σ', x⟩ => ?_
  rw [hu] at σ'
  exact ⟨f.mono (fun r hr => hr) fun y hy => PW.mono (outs_in dblN_outs) hy,
    I.sub fun x hx => (mem_validAfter _ _).mpr (.inl hx), fun x hx => run_keep dblN_outs E hx, σ', x⟩

end

/-! ## The scaled sum -/

section
open Spec.Weierstrass
variable {C : Curve}

/-- The mixed addition of a plain entry (`x ρ`, `y ρ`) to a sum whose `ZZ` and `ZZZ` are held divided by
`ρ`: the sum's, held the same way. -/
theorem invZ_madd (hC : Law C) (ha : AM3 C) {ρ r : Fe C} (hρ : ρ * r = 1) {X Y ZZ ZZZ x y : Fe C} {Q : Point C}
    (hQ : onCurve C Q = true) (hE : onCurve C (.affine x y) = true) (h : InvZ C X Y (ZZ * ρ) (ZZZ * ρ) Q)
    (hQ0 : Q ≠ .infinity) (hne : Q ≠ .affine x y) :
    InvZ C (maddZF X Y ZZ (x * ρ) (y * ρ) ZZZ).1 (maddZF X Y ZZ (x * ρ) (y * ρ) ZZZ).2.1
      ((maddZF X Y ZZ (x * ρ) (y * ρ) ZZZ).2.2.1 * ρ) ((maddZF X Y ZZ (x * ρ) (y * ρ) ZZZ).2.2.2 * ρ)
      (Spec.Weierstrass.add Q (.affine x y)) := by
  have e1 : ZZ = ZZ * ρ * r := by rw [Lean.Grind.Semiring.mul_assoc, hρ, Lean.Grind.Semiring.mul_one]
  have e2 : ZZZ = ZZZ * ρ * r := by rw [Lean.Grind.Semiring.mul_assoc, hρ, Lean.Grind.Semiring.mul_one]
  have k : ∀ v : Fe C, v * r * ρ = v := fun v => by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm r, hρ, Lean.Grind.Semiring.mul_one]
  rw [e1, e2, maddZF_scale hρ]
  simp only [k]
  exact InvZ.madd hC ha hQ hE h hQ0 hne

/-- The doubling of such a sum, `ZZ` unscaled by the product with `ρ`. -/
theorem invZ_dbl (hC : Law C) (ha : AM3 C) {ρ r : Fe C} (hρ : ρ * r = 1) {X Y ZZ ZZZ : Fe C} {Q : Point C}
    (hQ : onCurve C Q = true) (h : InvZ C X Y (ZZ * ρ) (ZZZ * ρ) Q) :
    InvZ C (dblPF X Y ZZ ZZZ ρ).1 (dblPF X Y ZZ ZZZ ρ).2.1 ((dblPF X Y ZZ ZZZ ρ).2.2.1 * ρ)
      ((dblPF X Y ZZ ZZZ ρ).2.2.2 * ρ) (Spec.Weierstrass.add Q Q) := by
  have e1 : ZZ = ZZ * ρ * r := by rw [Lean.Grind.Semiring.mul_assoc, hρ, Lean.Grind.Semiring.mul_one]
  have e2 : ZZZ = ZZZ * ρ * r := by rw [Lean.Grind.Semiring.mul_assoc, hρ, Lean.Grind.Semiring.mul_one]
  have k : ∀ v : Fe C, v * r * ρ = v := fun v => by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm r, hρ, Lean.Grind.Semiring.mul_one]
  rw [e1, e2, dblPF_scale hρ]
  simp only [k]
  exact InvZ.dbl hC ha hQ h

end

end VG.Proof.P384.X86_64.Pairs
