module

-- separate module: the wrapper's proof for any code verified against the hedged contract, which the scrub theorems instantiate

public import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.CallFwd
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

/-!
# ML-DSA on ARMv7, deterministic message signing: the call of the hedged code

`wrap name body` (`Impl/MlDsa/Arm/Deterministic.lean`) calls `body` with the
arguments of the hedged signature (`Det.hedSig`): its own (`Det.detSig`),
with the address of the table of 32 zero bytes (`Det.zeroRnd`) inserted as
`rnd`, in the frames of `callFwd` (`push {r4, r5, r6, lr}`, then 16 bytes,
which `setArgs` fills with the stack arguments). The wrapper's contract is
under `abi.withConsts [zeroRnd]`, whose readable regions end with the table
(`det_pre`). The callee runs from the call's entry with the permissions of
its contract (`narrowD`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Det

open VG VG.Arm VG.Proof.MlDsa.Det VG.Arm.FrameStack
open VG.Impl.CallWipe.ArmStack (allocSize)
open VG.Impl.MlDsa.Arm.Deterministic (zeroName setArgs wrap)

/-! ## `setArgs` -/

/-- The memory after `setArgs` from `u` (`F` its `sp`), the table's address `z`. -/
def setMem (u : State) : Mem :=
  let F := u.sp
  let m₁ := u.mem.writeW (sa F 0) (u.mem.readW (sa F 32) 32)
  let m₂ := m₁.writeW (sa F 4) (u.syms zeroName)
  let m₃ := m₂.writeW (sa F 8) (m₂.readW (sa F 36) 32)
  m₃.writeW (sa F 12) (m₃.readW (sa F 40) 32)

/-- The addresses `setArgs` accesses. -/
def setTrace (F : BitVec 32) : List Leak :=
  [.addr (sa F 32), .addr (sa F 0), .addr (sa F 4), .addr (sa F 36), .addr (sa F 8), .addr (sa F 40),
    .addr (sa F 12)]

theorem setArgs_exists (u : State)
    (hr : ∀ d ∈ [32, 36, 40], InRegions (u.rd ++ u.wr) (sa u.sp d) 4)
    (hw : ∀ d ∈ [0, 4, 8, 12], InRegions u.wr (sa u.sp d) 4) :
    ∃ S, execBlock isa setArgs u = some (S, setTrace u.sp) ∧
      (∀ q, q ≠ .lr → q ≠ .r12 → S.gpr q = u.gpr q) ∧ S.sp = u.sp ∧
      S.rd = u.rd ∧ S.wr = u.wr ∧ S.mem = setMem u ∧ S.syms = u.syms := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hw
  obtain ⟨r32, r36, r40⟩ := hr
  obtain ⟨w0, w4, w8, w12⟩ := hw
  have w0' : InRegions u.wr (State.addr u.sp) 4 := by simpa [sa] using w0
  simp only [setArgs, execBlock, isa, exec, State.load32, State.store32, addrs]
  simp [State.setReg, w0', w4, w8, w12, r32, r36, r40, setMem, setTrace, sa]
  intro q h1 h2
  simp [h1, h2]

/-- The state after `setArgs` from `u`. -/
def setSt (u : State) : State := ((execBlock isa setArgs u).map Prod.fst).getD u

theorem setArgs_run {u : State}
    (hr : ∀ d ∈ [32, 36, 40], InRegions (u.rd ++ u.wr) (sa u.sp d) 4)
    (hw : ∀ d ∈ [0, 4, 8, 12], InRegions u.wr (sa u.sp d) 4) :
    execBlock isa setArgs u = some (setSt u, setTrace u.sp) ∧
      (∀ q, q ≠ .lr → q ≠ .r12 → (setSt u).gpr q = u.gpr q) ∧ (setSt u).sp = u.sp ∧
      (setSt u).rd = u.rd ∧ (setSt u).wr = u.wr ∧ (setSt u).mem = setMem u ∧ (setSt u).syms = u.syms := by
  obtain ⟨S, h, hg, hsp, hrd, hwr, hm, hsy⟩ := setArgs_exists u hr hw
  have e : setSt u = S := by rw [setSt, h]; rfl
  rw [e]
  exact ⟨h, hg, hsp, hrd, hwr, hm, hsy⟩

/-- A read of a word at offset `b` from `P` after a write of one at offset `a` apart. -/
theorem rdw_sep (P : Addr) (m : Mem) (v : BitVec 32) {a b : Nat} (h : b + 4 ≤ a ∨ a + 4 ≤ b)
    (ha : a < 128) (hb : b < 128) :
    (m.writeW (P + BitVec.ofNat 64 a) v).readW (P + BitVec.ofNat 64 b) 32 = m.readW (P + BitVec.ofNat 64 b) 32 :=
  Mem.readW_writeW_sep (Offset.sep P (d := b) (n := 4) (e := a) (k := 4) h (by omega) (by omega)) (by decide)

section
variable {u : State} (hF : u.sp.toNat + 44 ≤ 2 ^ 32)
include hF

theorem saP {d : Nat} (hd : d ≤ 40) : sa u.sp d = State.addr u.sp + BitVec.ofNat 64 d :=
  sa_eq (by omega_using [hF, hd])

/-- The frame's slots after `setArgs`. -/
theorem setMem_eq :
    (setMem u).readW (sa u.sp 0) 32 = u.mem.readW (sa u.sp 32) 32 ∧
      (setMem u).readW (sa u.sp 4) 32 = u.syms zeroName ∧
      (setMem u).readW (sa u.sp 8) 32 = u.mem.readW (sa u.sp 36) 32 ∧
      (setMem u).readW (sa u.sp 12) 32 = u.mem.readW (sa u.sp 40) 32 := by
  simp only [setMem]
  rw [saP hF (d := 0) (by decide), saP hF (d := 4) (by decide), saP hF (d := 8) (by decide),
    saP hF (d := 12) (by decide), saP hF (d := 32) (by decide), saP hF (d := 36) (by decide),
    saP hF (d := 40) (by decide)]
  simp (disch := decide) only [rdw_sep, Mem.readW_writeW_self32, and_self]

/-- `setArgs` writes only the 16 bytes from `sp`. -/
theorem setMem_frame : Frame [⟨sa u.sp 0, 16⟩] u.mem (setMem u) := by
  have c : ∀ d, d + 4 ≤ 16 → (⟨sa u.sp 0, 16⟩ : Region).Contains (sa u.sp d) (32 / 8) := fun d h => by
    rw [saP hF (d := 0) (by decide), saP hF (by omega_using [h]), BitVec.add_zero]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  have m1 := List.mem_singleton_self (⟨sa u.sp 0, 16⟩ : Region)
  simp only [setMem]
  exact Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.refl _ _) m1 _
    (c 0 (by decide))) m1 _ (c 4 (by decide))) m1 _ (c 8 (by decide))) m1 _ (c 12 (by decide))

end

/-! ## The signatures -/

/-- Register `r` of `s`, as a word of the contract. -/
abbrev rv (s : State) (r : Reg) : BitVec 64 := (s.gpr r).setWidth 64
/-- Stack argument slot `j` of `s`, as a word of the contract. -/
abbrev sv (s : State) (j : Nat) : BitVec 64 := (stackArg s j).setWidth 64

theorem det_nsaa (k : KeyArr) (L W : Nat) : nsaa (detSig k L W) = 12 := rfl
theorem hed_nsaa (k : KeyArr) (L W : Nat) : nsaa (hedSig k L W) = 16 := rfl
theorem det_hl (k : KeyArr) (L W : Nat) : Sig.noLists (detSig k L W).params = true := rfl
theorem hed_hl (k : KeyArr) (L W : Nat) : Sig.noLists (hedSig k L W).params = true := rfl

theorem det_args (k : KeyArr) (L W : Nat) (s : State) :
    armArgs (detSig k L W) s = [rv s .r0, rv s .r1, rv s .r2, rv s .r3, sv s 0, sv s 1, sv s 2] := rfl

theorem hed_args (k : KeyArr) (L W : Nat) (s : State) :
    armArgs (hedSig k L W) s = [rv s .r0, rv s .r1, rv s .r2, rv s .r3, sv s 0, sv s 1, sv s 2, sv s 3] := rfl

theorem det_all (k : KeyArr) (L W : Nat) (s : State) :
    allRegions (detSig k L W) s =
      [(⟨rv s .r0, k.n * k.elem.size⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, L * Elem.size .u8⟩, true),
        (⟨sv s 2, W * Elem.size .u64⟩, true), (⟨stackArgAddr s 0, 12⟩, false)] := rfl

theorem det_bufs (k : KeyArr) (L W : Nat) (s : State) :
    Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s) =
      [(⟨rv s .r0, k.n * k.elem.size⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, L * Elem.size .u8⟩, true),
        (⟨sv s 2, W * Elem.size .u64⟩, true)] := rfl

theorem hed_all (k : KeyArr) (L W : Nat) (s : State) :
    allRegions (hedSig k L W) s =
      [(⟨rv s .r0, k.n * k.elem.size⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, 32 * Elem.size .u8⟩, false),
        (⟨sv s 2, L * Elem.size .u8⟩, true), (⟨sv s 3, W * Elem.size .u64⟩, true),
        (⟨stackArgAddr s 0, 16⟩, false)] := rfl

theorem hed_bufs (k : KeyArr) (L W : Nat) (s : State) :
    Sig.bufs (hedSig k L W).params (armArgs (hedSig k L W) s) =
      [(⟨rv s .r0, k.n * k.elem.size⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, 32 * Elem.size .u8⟩, false),
        (⟨sv s 2, L * Elem.size .u8⟩, true), (⟨sv s 3, W * Elem.size .u64⟩, true)] := rfl

/-! ## The wrapper's contract -/

/-- The table of 32 zero bytes. -/
abbrev K0 : List (String × List (BitVec 64)) := [Proof.MlDsa.Det.zeroRnd]

/-- The deterministic contract, under the calling convention with the table. -/
abbrev detC (k : KeyArr) (L W : Nat) (pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop))
    (post : (detSig k L W).Post abi.ptrBits) (st : Nat)
    (leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))) : Contract isa :=
  (detSig k L W).contract (abi.withConsts K0) pre post true st leak

/-- The table's address, in 64 bits. -/
abbrev zA (s : State) : Addr := (s.syms zeroName).setWidth 64

section
variable {k : KeyArr} {L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State} (hs : (detC k L W pre post (st + 32) leak).pre s) :
    (st + 32 ≤ s.sp.toNat ∧ s.sp.toNat + 12 ≤ 2 ^ 32) ∧
      s.rd = [⟨rv s .r0, k.n * k.elem.size⟩, ⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩,
        ⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, ⟨stackArgAddr s 0, 12⟩, ⟨zA s, 8 * 4⟩] ∧
      s.wr = [⟨sv s 1, L * Elem.size .u8⟩, ⟨sv s 2, W * Elem.size .u64⟩] ∧
      (allRegions (detSig k L W) s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ stackBelow (State.addr s.sp) (st + 32), ∀ a ∈ allRegions (detSig k L W) s, r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (armArgs (detSig k L W) s) s.mem ∧
      ConstsOk K0 (st + 32) s := by
  obtain ⟨hs0, hk⟩ := pre_consts.mp hs
  obtain ⟨⟨hst, hfit⟩, hrd, hwr, hpw, hres, hb, hp⟩ := (pre_arm (det_hl k L W)).mp hs0
  refine ⟨⟨hst.resolve_left (by omega_using []), hfit⟩, ?_, hwr.trans (by rw [det_all]; rfl), hpw, hres, hb, hp, hk⟩
  rw [← List.take_append_drop (s.rd.length - K0.length) s.rd, hk.1]
  have h1 : s.rd.take (s.rd.length - K0.length) = (stripConsts K0 s).rd := rfl
  rw [h1, hrd, det_all]; rfl

/-- The 32 zero bytes, in the wrapper's memory. -/
theorem zero_held {s : State} (hk : ConstsOk K0 st s) : ∀ i < 32, s.mem (zA s + BitVec.ofNat 64 i) = 0 :=
  Proof.MlDsa.Det.zero_of_words fun i hi => by
    refine (hk.2.1 Proof.MlDsa.Det.zeroRnd (List.mem_cons_self ..) i hi).trans ?_
    rcases i with _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]

/-- The table is apart from the writable regions and the reserved stack, and
does not wrap around. -/
theorem zero_apart {s : State} (hk : ConstsOk K0 st s) :
    (zA s).toNat + 8 * 4 ≤ 2 ^ 32 ∧ (∀ r ∈ s.wr, (⟨zA s, 8 * 4⟩ : Region).Disjoint r) ∧
      ∀ r ∈ abi.reserved st s, (⟨zA s, 8 * 4⟩ : Region).Disjoint r :=
  hk.2.2.1 _ (List.mem_cons_self ..)

end

/-! ## The call's site -/

/-- The inner frame's state before `setArgs`. -/
abbrev uSt (s : State) : State := cwsU 16 (s := s)

/-- The state the call is made from. -/
def siteSt (s : State) : State := setSt (uSt s)

/-- The state the callee is entered in, before its permissions are narrowed. -/
def entrySt (s : State) : State := (siteSt s).callEntry

section
variable {k : KeyArr} {L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

theorem uSt_sp (s : State) : (uSt s).sp = s.sp - BitVec.ofNat 32 32 := cwsU_sp' 16 s

/-- What `setArgs` does, and the call's site. -/
theorem site_facts {s : State} (hs : (detC k L W pre post (st + 32) leak).pre s) :
    execBlock isa setArgs (uSt s) = some (siteSt s, setTrace (uSt s).sp) ∧
      (siteSt s).sp = (uSt s).sp ∧ (siteSt s).rd = s.rd ∧ (siteSt s).wr = (uSt s).wr ∧
      (siteSt s).syms = s.syms ∧ (∀ q, q ≠ .lr → q ≠ .r12 → (siteSt s).gpr q = s.gpr q) ∧
      Frame [belowA s.sp 32] s.mem (siteSt s).mem ∧
      Frame [⟨State.addr (uSt s).sp, 16⟩] (cwPush s).mem (siteSt s).mem ∧
      (siteSt s).mem.readW (sa (uSt s).sp 0) 32 = stackArg s 0 ∧
      (siteSt s).mem.readW (sa (uSt s).sp 4) 32 = s.syms zeroName ∧
      (siteSt s).mem.readW (sa (uSt s).sp 8) 32 = stackArg s 1 ∧
      (siteSt s).mem.readW (sa (uSt s).sp 12) 32 = stackArg s 2 := by
  obtain ⟨⟨hst, hfit⟩, hrd, -⟩ := det_pre hs
  have hU := cwsU_toNat (a := 16) (s := s) (by omega_using [hst])
  have hlt := s.sp.isLt
  have hA : (⟨stackArgAddr s 0, 12⟩ : Region) ∈ s.rd := by rw [hrd]; simp
  have cA : ∀ j < 3, (⟨stackArgAddr s 0, 12⟩ : Region).Contains (sa s.sp (4 * j)) 4 := fun j hj => by
    show (⟨State.addr (s.sp + BitVec.ofNat 32 (4 * 0)), 12⟩ : Region).Contains _ 4
    rw [show s.sp + BitVec.ofNat 32 (4 * 0) = s.sp by simp, sa_eq (by omega_using [hfit, hj])]
    exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])
  have hsrc : ∀ j, sa (uSt s).sp (32 + 4 * j) = sa s.sp (4 * j) := fun j => cwsU_sa 4 s j
  have hW : ∀ d, d + 4 ≤ 16 → (belowA (s.sp - BitVec.ofNat 32 16) 16).Contains (sa (uSt s).sp d) 4 :=
    fun d hd => by
      rw [sa_eq (by rw [hU]; omega_using [hst, hd])]
      show (⟨State.addr (s.sp - BitVec.ofNat 32 16 - BitVec.ofNat 32 16), 16⟩ : Region).Contains _ 4
      exact Offset.contains_base _ hd (by omega_using [hd])
  obtain ⟨hrun, hg, hsp, hrd', hwr', hm, hsy⟩ := setArgs_run (u := uSt s)
    (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨_, List.mem_append_left _ hA, by rw [show 32 = 32 + 4 * 0 from rfl, hsrc]; exact cA 0 (by decide)⟩
      · exact ⟨_, List.mem_append_left _ hA, by rw [show 36 = 32 + 4 * 1 from rfl, hsrc]; exact cA 1 (by decide)⟩
      · exact ⟨_, List.mem_append_left _ hA, by rw [show 40 = 32 + 4 * 2 from rfl, hsrc]; exact cA 2 (by decide)⟩)
    (fun d hd => ⟨_, List.mem_cons_self .., by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact hW _ (by decide)⟩)
  have hF : (uSt s).sp.toNat + 44 ≤ 2 ^ 32 := by rw [hU]; omega_using [hst, hfit]
  obtain ⟨e0, e4, e8, e12⟩ := setMem_eq hF
  have f0 : Frame [belowA s.sp 16] s.mem (cwPush s).mem := cwPush_frame s (by omega_using [hst])
  have hcaller : ∀ j < 3, (uSt s).mem.readW (sa (uSt s).sp (32 + 4 * j)) 32 = stackArg s j := fun j hj => by
    rw [hsrc, cwsU_mem]
    refine f0.readW (r := ⟨sa s.sp (4 * j), 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    show Region.Disjoint _ ⟨State.addr (s.sp - BitVec.ofNat 32 16), 16⟩
    rw [sa_eq (by omega_using [hfit, hj]), addr_sub' (by omega_using [hst])]
    exact Offset.disjoint_below _ (by omega_using [hfit, hj])
  have fS := setMem_frame hF
  have hsite : siteSt s = setSt (uSt s) := rfl
  rw [hsite]
  refine ⟨hrun, hsp, hrd', hwr', hsy.trans rfl, fun q h1 h2 => (hg q h1 h2).trans (cwsU_gpr _ _ h2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    refine Frame.trans (Frame.sub f0 fun r hr => ?_) (Frame.sub fS fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, belowA_sub (by omega_using []) (by omega_using [hst])⟩
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [saP hF (d := 0) (by decide), BitVec.add_zero, uSt_sp]
      show Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 32), 16⟩ ⟨State.addr (s.sp - BitVec.ofNat 32 32), 32⟩
      exact Region.sub_prefix (by decide)
  · rw [hm]
    refine Frame.sub fS fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [saP hF (d := 0) (by decide), BitVec.add_zero]
    exact Region.sub_prefix (Nat.le_refl _)
  · rw [hm, e0]; exact hcaller 0 (by decide)
  · rw [hm, e4]; rfl
  · rw [hm, e8]; exact hcaller 1 (by decide)
  · rw [hm, e12]; exact hcaller 2 (by decide)

end

/-! ## The callee's entry -/

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

theorem entry_gpr (s : State) {q : Reg} (h12 : q ≠ .r12) (hlr : q ≠ .lr) : (entrySt s).gpr q = (siteSt s).gpr q := by
  have hl : q ∉ linkRegs := by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h12, hlr⟩
  exact State.callEntry_gpr _ hl

theorem entry_sp (s : State) : (entrySt s).sp = (siteSt s).sp := rfl
theorem entry_mem (s : State) : (entrySt s).mem = (siteSt s).mem := rfl

/-- The callee's arguments: the wrapper's, with the table's address inserted as `rnd`. -/
theorem entry_args {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    armArgs (hedSig k L W) (entrySt s) = ins (armArgs (detSig k L W) s) (zA s) := by
  obtain ⟨-, hsp, -, -, -, hg, -, -, a0, a1, a2, a3⟩ := site_facts hs
  have hr : ∀ q, q ≠ .r12 → q ≠ .lr → rv (entrySt s) q = rv s q := fun q h12 hlr => by
    simp only [rv]; rw [entry_gpr s h12 hlr, hg q hlr h12]
  have hsa : ∀ j, stackArg (entrySt s) j = (siteSt s).mem.readW (sa (uSt s).sp (4 * j)) 32 := fun j => by
    show (entrySt s).mem.readW (State.addr ((entrySt s).sp + BitVec.ofNat 32 (4 * j))) 32 = _
    rw [entry_mem, entry_sp, hsp]
  rw [hed_args, det_args, hr .r0 (by decide) (by decide), hr .r1 (by decide) (by decide),
    hr .r2 (by decide) (by decide), hr .r3 (by decide) (by decide)]
  simp only [sv, hsa, a0, a1, a2, a3]
  rfl

/-- The callee's regions. -/
theorem entry_all {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    allRegions (hedSig k L W) (entrySt s) =
      [(⟨rv s .r0, k.n * k.elem.size⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨zA s, 32 * Elem.size .u8⟩, false),
        (⟨sv s 1, L * Elem.size .u8⟩, true), (⟨sv s 2, W * Elem.size .u64⟩, true),
        (⟨State.addr (uSt s).sp, 16⟩, false)] := by
  obtain ⟨-, hsp, -⟩ := site_facts hs
  have h := entry_args hs
  rw [hed_args, det_args] at h
  simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := h
  have hA : stackArgAddr (entrySt s) 0 = State.addr (uSt s).sp := by
    show State.addr ((entrySt s).sp + BitVec.ofNat 32 (4 * 0)) = _
    rw [entry_sp, hsp]; simp
  rw [hed_all, e0, e1, e2, e3, e4, e5, e6, e7, hA]

/-- `entrySt` changes memory only in the 32 bytes below the wrapper's `sp`. -/
theorem entry_frame {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    Frame [belowA s.sp 32] s.mem (entrySt s).mem := by
  rw [entry_mem]; exact (site_facts hs).2.2.2.2.2.2.1

theorem belowA_mem (s : State) (hsb : stack + 32 ≤ s.sp.toNat) :
    belowA s.sp (stack + 32) ∈ stackBelow (State.addr s.sp) (stack + 32) := by
  show _ ∈ [(⟨State.addr s.sp - BitVec.ofNat 64 (stack + 31 + 1), stack + 31 + 1⟩ : Region)]
  rw [belowA, addr_sub' hsb]; exact List.mem_singleton_self _

/-- The wrapper's stack below `sp`, which its contract reserves, is apart
from its regions, and from the table. -/
theorem res_disj {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s)
    {R : Region} (hR : Region.Sub R (belowA s.sp (stack + 32))) :
    (∀ a ∈ allRegions (detSig k L W) s, R.Disjoint a.1) ∧ R.Disjoint ⟨zA s, 8 * 4⟩ := by
  obtain ⟨⟨hst, -⟩, -, -, -, hres, -, -, hk⟩ := det_pre hs
  exact ⟨fun a ha => (hres _ (belowA_mem s hst) a ha).sub_left hR,
    ((zero_apart hk).2.2 _ (belowA_mem s hst)).symm.sub_left hR⟩

/-- The frames lie in the stack the wrapper's contract reserves. -/
theorem frame_sub {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    Region.Sub (belowA s.sp 32) (belowA s.sp (stack + 32)) := by
  obtain ⟨⟨hst, -⟩, -⟩ := det_pre hs
  exact belowA_sub (by omega_using []) hst

theorem inner_sub (s : State) :
    Region.Sub ⟨State.addr (uSt s).sp, 16⟩ (belowA s.sp 32) := by
  rw [uSt_sp]; exact Region.sub_prefix (by decide)

/-- The wrapper's buffers keep their bytes on the callee's entry. -/
theorem entry_agree {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), ∀ a, b.1.Contains a 1 →
      s.mem a = (entrySt s).mem a := by
  intro b hb a ha
  refine (entry_frame hs a fun r hr hc => ?_).symm
  simp only [List.mem_singleton] at hr; subst hr
  exact (res_disj hs (frame_sub hs)).1 b (List.mem_append_left _ hb) a hc ha

/-- The 32 bytes at `zA s` are zero on the callee's entry. -/
theorem entry_zero {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ i < 32, (entrySt s).mem (zA s + BitVec.ofNat 64 i) = 0 := by
  intro i hi
  obtain ⟨-, -, -, -, -, -, -, hk⟩ := det_pre hs
  rw [← zero_held hk i hi]
  refine entry_frame hs _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact (res_disj hs (frame_sub hs)).2 _ hc
    (Offset.contains_base _ (d := i) (n := 1) (k := 8 * 4) (by omega_using [hi]) (by omega_using [hi]))

/-- The callee's regions are pairwise apart where one is writable. -/
theorem entry_pairwise {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    (allRegions (hedSig k L W) (entrySt s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) := by
  obtain ⟨-, -, hwr, hpw, -, -, -, hk⟩ := det_pre hs
  have hz := (zero_apart hk).2.1
  rw [hwr] at hz
  obtain ⟨hF, -⟩ := res_disj hs (fun x hx => frame_sub hs x (inner_sub s x hx))
  rw [det_all] at hpw hF
  rw [entry_all hs]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and] at hpw hz hF ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, -⟩, -⟩ := hpw
  obtain ⟨z4, z5⟩ := hz
  obtain ⟨-, -, -, f3, f4, -⟩ := hF
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨z4, z5⟩, ⟨d1, fun _ => f3.symm⟩, fun _ => f4.symm, fun _ => trivial⟩

end

/-! ## The callee's precondition -/

/-- The callee's state, with the permissions of its contract. -/
def narrowD (k : KeyArr) (L W : Nat) (s : State) : State :=
  (entrySt s).withRegions (((allRegions (hedSig k L W) (entrySt s)).filter (!·.2)).map (·.1))
    (((allRegions (hedSig k L W) (entrySt s)).filter (·.2)).map (·.1))

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition gives the callee's, in `narrowD`. -/
theorem narrowD_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ((hedSig k L W).contract abi pre8 post8 true stack leak8).pre (narrowD k L W s) := by
  obtain ⟨⟨hst, hfit⟩, -, -, -, -, hb, hp, hk⟩ := det_pre hs
  obtain ⟨-, hsp, -⟩ := site_facts hs
  have hU := cwsU_toNat (a := 16) (s := s) (by omega_using [hst])
  have e1 : allRegions (hedSig k L W) (narrowD k L W s) = allRegions (hedSig k L W) (entrySt s) := rfl
  have e2 : (narrowD k L W s).sp = (uSt s).sp := by rw [← hsp]; rfl
  have e3 : armArgs (hedSig k L W) (narrowD k L W s) = armArgs (hedSig k L W) (entrySt s) := rfl
  refine (pre_arm (hed_hl k L W)).mpr ⟨⟨.inr ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [e2, hU]; omega_using [hst]
  · rw [e2, hed_nsaa, hU]; omega_using [hst, hfit]
  · rw [e1]; exact entry_pairwise hs
  · rw [e1, e2]
    intro r hr a ha
    rcases stack with _ | n
    · simp [stackBelow] at hr
    simp only [stackBelow, List.mem_singleton] at hr; subst hr
    have hUa : State.addr (uSt s).sp = State.addr s.sp - BitVec.ofNat 64 32 := by
      rw [uSt_sp, addr_sub' (by omega_using [hst])]
    have hsub : Region.Sub ⟨State.addr (uSt s).sp - BitVec.ofNat 64 (n + 1), n + 1⟩ (belowA s.sp (n + 1 + 32)) := by
      rw [hUa, belowA, addr_sub' (by omega_using [hst]), BitVec.sub_sub, ← BitVec.ofNat_add,
        show 32 + (n + 1) = n + 1 + 32 by omega_using []]
      exact Region.sub_prefix (by omega_using [])
    obtain ⟨hd, hz⟩ := res_disj hs hsub
    rw [det_all] at hd
    rw [entry_all hs] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hd
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (.inl rfl)
    · exact hd _ (.inr (.inl rfl))
    · exact hd _ (.inr (.inr (.inl rfl)))
    · exact hz
    · exact hd _ (.inr (.inr (.inr (.inl rfl))))
    · exact hd _ (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact (Offset.disjoint_below _ (n := n + 1) (d := 0) (k := 16) (by omega_using [hU, hst])).symm.sub_right
        (by rw [BitVec.add_zero]; exact fun x hx => hx)
  · intro a ha
    have h := entry_args hs
    rw [hed_args, det_args] at h
    simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨e0, e1, e2, e3', e4, e5, e6, e7, -⟩ := h
    rw [e3, hed_bufs, e0, e1, e2, e3', e4, e5, e6, e7] at ha
    rw [det_bufs] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (.inl rfl)
    · exact hb _ (.inr (.inl rfl))
    · exact hb _ (.inr (.inr (.inl rfl)))
    · show (zA s).toNat + 32 * 1 ≤ 2 ^ 32
      exact (zero_apart hk).1
    · exact hb _ (.inr (.inr (.inr (.inl rfl))))
    · exact hb _ (.inr (.inr (.inr (.inr rfl))))
  · show Curry.apply _ pre8 (armArgs (hedSig k L W) (narrowD k L W s)) (entrySt s).mem
    rw [e3, entry_args hs]
    exact hpre _ _ _ _ rfl (entry_agree hs) (entry_zero hs) hp

end

/-! ## The wrapper -/

/-- The stack `wrap` and its callee use: its frames, and the callee's. -/
theorem armStack_wrap {name : String} {c : Prog isa} : armStack (wrap name c) = armStack c + 16 + 16 := by
  simp only [wrap, armStack, Nat.zero_max, Nat.max_zero, List.length_cons, List.length_nil]

theorem narrowD_args (k : KeyArr) (L W : Nat) (s : State) :
    armArgs (hedSig k L W) (narrowD k L W s) = armArgs (hedSig k L W) (entrySt s) := rfl

theorem setWidth_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The callee's writable regions are the wrapper's. -/
theorem entry_wr {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ((allRegions (hedSig k L W) (entrySt s)).filter (·.2)).map (·.1) = s.wr := by
  obtain ⟨-, -, hwr, -⟩ := det_pre hs
  rw [entry_all hs, hwr]; rfl

/-- The callee's regions are among the call site's. -/
theorem site_covers {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    Covers ((((allRegions (hedSig k L W) (entrySt s)).filter (!·.2)).map (·.1)) ++
        (((allRegions (hedSig k L W) (entrySt s)).filter (·.2)).map (·.1))) ((siteSt s).rd ++ (siteSt s).wr) ∧
      Covers (((allRegions (hedSig k L W) (entrySt s)).filter (·.2)).map (·.1)) (siteSt s).wr := by
  obtain ⟨-, hrd, -⟩ := det_pre hs
  obtain ⟨-, -, hrd', hwr', -⟩ := site_facts hs
  have hR : ((allRegions (hedSig k L W) (entrySt s)).filter (!·.2)).map (·.1) =
      [⟨rv s .r0, k.n * k.elem.size⟩, ⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩,
        ⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, ⟨zA s, 8 * 4⟩, belowA (s.sp - BitVec.ofNat 32 16) 16] := by
    rw [entry_all hs]; rfl
  have cW : Covers s.wr (siteSt s).wr := Covers.of_mem fun r hr => by
    rw [hwr', cwsU_wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  rw [hR, entry_wr hs]
  refine ⟨Covers.append_left (Covers.of_forall fun r hr => ?_) (Covers.right cW), cW⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]; exact List.mem_cons_self ..)
  · exact Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  · exact Covers.right (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; rw [hwr', cwsU_wr]; exact List.mem_cons_self ..)

/-- The wrapper's reserved stack is apart from its regions. -/
theorem res_all {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ x ∈ allRegions (detSig k L W) s, (belowA s.sp (stack + 32)).Disjoint x.1 :=
  (res_disj hs fun _ h => h).1

theorem res_wr {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ x ∈ s.wr, (belowA s.sp (stack + 32)).Disjoint x := by
  obtain ⟨-, -, hwr, -⟩ := det_pre hs
  have hF := res_all hs
  rw [det_all] at hF
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hF
  obtain ⟨-, -, -, f3, f4, -⟩ := hF
  rw [hwr]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [f3, f4]

end

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
  {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}

/-- The inner frame: `setArgs`, and the call of the hedged code. -/
theorem inner_wp {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hd : armStack c ≤ stack)
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hpost : ∀ vs z m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r)
    {s : State} (hs : (detC k L W pre post (stack + 32) (some leak7)).pre s) :
    WP isa (.frame (.alloc 16) (.seq (.block setArgs) (.call name c)) (.free 16)) (cwPush s)
      (AfterBodyS (detSig k L W) post (s.gpr .r4) (stack + 16) s) := by
  obtain ⟨⟨hsb, -⟩, -⟩ := det_pre hs
  obtain ⟨hrun, hsp, hrd', hwr', -, hg, -, hfP, -⟩ := site_facts hs
  have h16' : (s.sp - BitVec.ofNat 32 16).toNat = s.sp.toNat - 16 := sub_toNat' (by omega_using [hsb])
  have hU := cwsU_toNat (a := 16) (s := s) (by omega_using [hsb])
  obtain ⟨hcv, hcw⟩ := site_covers hs
  refine WP.alloc (by decide) (by rw [cwPush_sp, h16']; omega_using [hsb]) ?_
  refine WP.seq (WP.block ⟨_, hrun, ?_⟩)
  refine WP.callF (k := (hedSig k L W).contract abi pre8 post8 true stack (some leak8)) h.1
    (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre hs) hcv hcw
    (by rw [hsp, hU]; omega_using [hd, hsb]) ?_
  intro c' hrdc hwrc hspc hfr hcs hq ml ul hfl
  have hsub : Region.Sub (belowA (s.sp - BitVec.ofNat 32 16) 16)
      (belowA (s.sp - BitVec.ofNat 32 16) (stack + 16)) :=
    belowA_sub (by omega_using []) (by rw [h16']; omega_using [hsb])
  have hfl' : Frame [belowA (s.sp - BitVec.ofNat 32 16) (stack + 16)] c'.mem ml :=
    Frame.sub (show Frame [belowA (s.sp - BitVec.ofNat 32 16) 16] c'.mem ml from hfl) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, hsub⟩
  rw [entry_wr hs] at hfr
  refine ⟨by show c'.rd = s.rd; rw [hrdc, hrd'], by show c'.wr.tail = _; rw [hwrc, hwr', cwsU_wr]; rfl,
    by show c'.sp + _ = _; rw [hspc, hsp, cwsU_sp, BitVec.sub_add_cancel],
    by show c'.gpr .r4 = s.gpr .r4; rw [hcs .r4 (by decide) (by decide), hg .r4 (by decide) (by decide)],
    fun q hq hlr _ => ?_, ?_, ?_⟩
  · obtain ⟨-, -, h12⟩ := preserved_ne q hq
    show c'.gpr q = s.gpr q
    rw [hcs q hq hlr, hg q hlr h12]
  · refine Frame.trans (Frame.trans (Frame.sub hfP fun r hr => ?_) (Frame.sub hfr fun r hr => ?_))
      (Frame.sub hfl' fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hsub⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨_, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [hsp, cwsU_sp]
        exact belowA_inner (by omega_using [hd]) (by rw [h16']; omega_using [hsb])
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩
  · refine ⟨c'.mem, hfl', ?_⟩
    rw [post_arm] at hq
    change Curry.apply _ post8 (armArgs (hedSig k L W) (narrowD k L W s)) (entrySt s).mem c'.mem _ at hq
    rw [narrowD_args, entry_args hs] at hq
    exact hpost _ _ _ _ _ _ (armArgs_length (detSig k L W) s) (entry_agree hs) (entry_zero hs) hq

/-- A run of `wrap` from the caller's state `s`. -/
theorem wrap_wp {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hd : armStack c ≤ stack)
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hpost : ∀ vs z m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₂ r)
    {s : State} (hs : (detC k L W pre post (stack + 32) (some leak7)).pre s) :
    WP isa (wrap name c) s fun G =>
      abiPreserved s G ∧ (detC k L W pre post (stack + 32) (some leak7)).post s G := by
  obtain ⟨⟨hsb, -⟩, -⟩ := det_pre hs
  have hres := res_all hs
  have hslots := cws_slots (st := stack + 16) hsb (by omega_using []) (res_wr hs)
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hsb]
  refine WP.frame (by decide) (by show 16 ≤ s.sp.toNat; exact h16) (by decide) ?_
  refine WP.seq (WP.mono (inner_wp h hd hpre hpost hs) fun c hc => ?_)
  obtain ⟨-, hwrc, hspc, -, hcsc, hfs, m₀, hm₀, hq₀⟩ := hc
  obtain ⟨r4s, -, -, lrs⟩ := cwPush_read s h16
  have hrd : ∀ {j : Nat}, j + 4 ≤ 16 →
      c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 =
        (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 j) 32 :=
    fun hj => hfs.readW (frame_contains _ hj) hslots (by decide)
  have hrd0 : c.mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 =
      (cwPush s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 16)) 32 := by
    have := @hrd 0 (by decide); rwa [BitVec.add_zero] at this
  have hin : InRegions (c.rd ++ c.wr) (State.addr (c.sp + BitVec.ofNat 32 12)) 4 := by
    refine ⟨_, List.mem_append_right _ (by rw [hwrc]; exact List.mem_cons_self ..), ?_⟩
    rw [hspc, frame_addr h16 (by decide)]; exact frame_contains _ (by decide)
  refine WP.block ⟨_, fwdRestore_run hin, ?_⟩
  intro ml ul hfl
  show abiPreserved s { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul } ∧
    (detC k L W pre post (stack + 32) (some leak7)).post s
      { popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul }
  have f' : Frame [belowA s.sp 16] (fwdRestore c).mem ml := hfl
  have hfr : ∀ b ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), ∀ x, b.1.Contains x 1 →
      ml x = c.mem x :=
    fun b hb x hx => f' x fun R hR hc => by
      simp only [List.mem_singleton] at hR; subst hR
      exact (hres b (List.mem_append_left _ hb)).sub_left (belowA_sub (by omega_using []) hsb) x hc hx
  have hgpr : ∀ q, q ≠ .r4 → q ≠ .lr →
      ({ popped .r4 16 (fwdRestore c) with mem := ml, unknowns := ul } : State).gpr q = c.gpr q :=
    fun q h4 hlr => by
      show (popped .r4 16 (fwdRestore c)).gpr q = _
      rw [popped_gpr h4, fwdRestore, RegUpd.gpr_setReg_of_ne _ _ hlr]
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · by_cases hq4 : q = .r4
    · subst hq4
      show (popped .r4 16 (fwdRestore c)).gpr .r4 = s.gpr .r4
      simp only [popped, State.setReg, ite_true]
      show (fwdRestore c).mem.readW (State.addr (fwdRestore c).sp) 32 = _
      rw [fwdRestore, RegUpd.mem_setReg, RegUpd.sp_setReg, hspc, hrd0, r4s]
    by_cases hqlr : q = .lr
    · subst hqlr
      show (popped .r4 16 (fwdRestore c)).gpr .lr = s.gpr .lr
      rw [popped_gpr (by decide), fwdRestore, RegUpd.gpr_setReg_self, hspc, frame_addr h16 (by decide),
        hrd (by decide), lrs]
    · rw [hgpr q hq4 hqlr, hcsc q hq hqlr hq4]
  · show (fwdRestore c).sp + BitVec.ofNat 32 16 = s.sp
    rw [fwdRestore, RegUpd.sp_setReg, hspc, BitVec.sub_add_cancel]
  · rw [post_consts, post_arm, hgpr .r0 (by decide) (by decide), hgpr .r1 (by decide) (by decide)]
    have hbelow : ∀ b ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), ∀ x, b.1.Contains x 1 →
        (belowA (s.sp - BitVec.ofNat 32 16) (stack + 16)).Contains x 1 → False :=
      fun b hb x hx hc => hres b (List.mem_append_left _ hb) x (belowA_inner (by omega_using []) hsb x hc) hx
    refine hpostOut _ _ _ _ _ (armArgs_length (detSig k L W) s) (fun b hb x hx => ?_) hq₀
    refine ((hfr b hb x hx).trans (hm₀ x fun R hR hc => ?_)).symm
    simp only [List.mem_singleton] at hR; subst hR
    exact hbelow b hb x hx hc

/-- Two runs of `wrap` leak the same. -/
theorem wrap_ct {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hd : armStack c ≤ stack)
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hpost : ∀ vs z m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r)
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m) :
    ConstantTime isa (detC k L W pre post (stack + 32) (some leak7)).pre
      (detC k L W pre post (stack + 32) (some leak7)).pub (wrap name c) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((detC k L W pre post (stack + 32) (some leak7)).pre σ₁ ∧
      (detC k L W pre post (stack + 32) (some leak7)).pre σ₂ ∧
      (detC k L W pre post (stack + 32) (some leak7)).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (detC k L W pre post (stack + 32) (some leak7)).pre σ₁ ∧
      (detC k L W pre post (stack + 32) (some leak7)).pre σ₂ ∧
      (detC k L W pre post (stack + 32) (some leak7)).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  obtain ⟨hp0, hsy⟩ := pub_consts.mp hp
  obtain ⟨⟨hsp12, hlk⟩, hpa⟩ := (pubL_arm (det_hl k L W)).mp hp0
  have hz : zA σ₁ = zA σ₂ := hsy _ (List.mem_cons_self ..)
  have hw32 : ∀ i, i < 7 → (widths (detSig k L W)).getD i 64 = 32 := by
    intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]
  have hP : ∀ i, i < 7 → ((detSig k L W).params.flatMap (·.2.pubs)).getD i false = true := by
    intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]
  have hR : ∀ i, i < 7 → ((armArgs (detSig k L W) σ₁).getD i 0).setWidth 32 =
      ((armArgs (detSig k L W) σ₂).getD i 0).setWidth 32 := fun i hi => by
    have := hpa i (hP i hi); rwa [hw32 i hi] at this
  rw [det_args, det_args] at hR
  have g0 := hR 0 (by decide); have g1 := hR 1 (by decide); have g2 := hR 2 (by decide)
  have g3 := hR 3 (by decide); have g4 := hR 4 (by decide); have g5 := hR 5 (by decide)
  have g6 := hR 6 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, rv, sv, setWidth_32] at g0 g1 g2 g3 g4 g5 g6
  have hdet : armArgs (detSig k L W) σ₁ = armArgs (detSig k L W) σ₂ := by
    rw [det_args, det_args]; simp only [rv, sv, g0, g1, g2, g3, g4, g5, g6]
  obtain ⟨⟨hb₁, -⟩, -⟩ := det_pre h₁
  obtain ⟨⟨hb₂, -⟩, -⟩ := det_pre h₂
  have hs₁' : 16 ≤ σ₁.sp.toNat := by omega_using [hb₁]
  have hs₂' : 16 ≤ σ₂.sp.toNat := by omega_using [hb₂]
  have F₁ := site_facts h₁
  have F₂ := site_facts h₂
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frame (fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact hsp12) ?_
  refine RelCT.mono (P := fun a b => a = cwPush σ₁ ∧ b = cwPush σ₂) ?_ (fun a b hab => ?_)
    (fun _ _ h => h)
  swap
  · obtain ⟨_, _, ⟨rfl, rfl⟩, e₁, e₂⟩ := hab
    rw [cwPush_push hs₁'] at e₁
    rw [cwPush_push hs₂'] at e₂
    exact ⟨(Option.some.inj e₁).symm, (Option.some.inj e₂).symm⟩
  refine RelCT.seq (R := fun c₁ c₂ =>
      AfterBodyS (detSig k L W) post (σ₁.gpr .r4) (stack + 16) σ₁ c₁ ∧
      AfterBodyS (detSig k L W) post (σ₂.gpr .r4) (stack + 16) σ₂ c₂) ?_ ?_
  · refine RelCT.mono (RelCT.wp
      (F₁ := AfterBodyS (detSig k L W) post (σ₁.gpr .r4) (stack + 16) σ₁)
      (F₂ := AfterBodyS (detSig k L W) post (σ₂.gpr .r4) (stack + 16) σ₂)
      (RelCT.allocFrame ?_) fun a b hab => ?_) (fun _ _ h => h) (fun _ _ h => h.2)
    · refine RelCT.mono (P := fun a b => a = uSt σ₁ ∧ b = uSt σ₂) ?_
        (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
      refine RelCT.seq (R := fun a b => a = siteSt σ₁ ∧ b = siteSt σ₂) (RelCT.block_of fun a b hab => ?_) ?_
      · obtain ⟨rfl, rfl⟩ := hab
        exact ⟨_, _, _, F₁.1, by rw [F₂.1, uSt_sp, uSt_sp, hsp12], rfl, rfl⟩
      · refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
        obtain ⟨rfl, rfl⟩ := hab
        obtain ⟨c₁, w₁⟩ := site_covers h₁
        obtain ⟨c₂, w₂⟩ := site_covers h₂
        refine ⟨_, _, _, _, narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₁,
          narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₂, ?_, c₁, w₁, c₂, w₂⟩
        refine (pubL_arm (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩
        · show (entrySt σ₁).sp = (entrySt σ₂).sp
          rw [entry_sp, entry_sp, F₁.2.1, F₂.2.1, uSt_sp, uSt_sp, hsp12]
        · show Curry.apply _ leak8 (armArgs (hedSig k L W) (narrowD k L W σ₁)) (entrySt σ₁).mem =
            Curry.apply _ leak8 (armArgs (hedSig k L W) (narrowD k L W σ₂)) (entrySt σ₂).mem
          rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂,
            hleak _ _ _ _ (armArgs_length _ _) (entry_agree h₁) (entry_zero h₁),
            hleak _ _ _ _ (armArgs_length _ _) (entry_agree h₂) (entry_zero h₂)]
          exact hlk
        · show ((armArgs (hedSig k L W) (narrowD k L W σ₁)).getD i 0).setWidth _ =
            ((armArgs (hedSig k L W) (narrowD k L W σ₂)).getD i 0).setWidth _
          rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂, hdet, hz]
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨inner_wp h hd hpre hpost h₁, inner_wp h hd hpre hpost h₂⟩
  -- `lr` is restored.
  · refine RelCT.block_of fun g₁ g₂ hg => ?_
    obtain ⟨⟨_, hw₁, e₁, _⟩, ⟨_, hw₂, e₂, _⟩⟩ := hg
    have hin : ∀ g σ : State, 16 ≤ σ.sp.toNat →
        g.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr → g.sp = σ.sp - BitVec.ofNat 32 16 →
        InRegions (g.rd ++ g.wr) (State.addr (g.sp + BitVec.ofNat 32 12)) 4 := by
      intro g σ h16 hw he
      refine ⟨_, List.mem_append_right _ (by rw [hw]; exact List.mem_cons_self ..), ?_⟩
      rw [he, frame_addr h16 (by decide)]; exact frame_contains _ (by decide)
    refine ⟨_, fwdRestore g₂, _, fwdRestore_run (hin g₁ σ₁ hs₁' hw₁ e₁), ?_, trivial⟩
    rw [fwdRestore_run (hin g₂ σ₂ hs₂' hw₂ e₂), e₁, e₂, hsp12]

/-- Code verified against the hedged contract `hedSig`'s is verified, called
by `wrap`, against the deterministic contract `detSig`'s under the calling
convention with the table of zero bytes, with 32 more bytes of stack, if the
hedged precondition, postcondition and leak of the deterministic arguments
with the table's address inserted as `rnd`, in memory that agrees with the
caller's on the deterministic buffers and holds zeros at `rnd`, give the
deterministic ones, and the deterministic postcondition reads the memory on
return only within the buffers (`hpostOut`). -/
theorem verified {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hd : armStack c ≤ stack)
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hpost : ∀ vs z m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₂ r)
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, (detC k L W pre post (stack + 32) (some leak7)).pre s) :
    Verified target (wrap name c) (detC k L W pre post (stack + 32) (some leak7)) :=
  ⟨fun _ hs => wrap_wp h hd hpre hpost hpostOut hs, wrap_ct h hd hpre hpost hleak, hsat⟩

end

end VG.Proof.MlDsa.Arm.Det
