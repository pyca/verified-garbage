module

-- separate module: the wrapper's proof for any code verified against the hedged contract, which the scrub theorems instantiate

public import VerifiedGarbage.Impl.MlDsa.X86.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.X86.CallWipe
public import VerifiedGarbage.Proof.Framework.X86.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.X86.SymFrame
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

/-!
# ML-DSA on x86 (32-bit), deterministic message signing: the call of the hedged code

`wrap name body` (`Impl/MlDsa/X86/Deterministic.lean`) calls `body` with the
arguments of the hedged signature (`Det.hedSig`): its own (`Det.detSig`),
with the address of the table of 32 zero bytes (`Det.zeroRnd`) inserted as
`rnd`, in a frame of 44 bytes. The wrapper's contract is under
`abi.withConsts [zeroRnd]`, whose readable regions end with the table
(`det_pre`). The frame's slots, written by `setArgs`, the table's address
(`zeroAddr`) and its store, hold the callee's arguments (`slots_eq`); the
callee runs from the call's entry with the permissions of its contract
(`narrowD`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Det

open VG VG.X86 VG.Proof.MlDsa.Det
open VG.Impl.CallWipe.X86 (copyArgs copyArg frameSize)
open VG.Impl.MlDsa.X86.Deterministic (zeroName zeroAddr setArgs wrap)

/-! ## The blocks -/

/-- The moves after the copies: slots 6 and 5 up one. -/
def fixup : List Instr :=
  [.mov .ecx (.mem ⟨.esp, 24⟩), .store ⟨.esp, 28⟩ .ecx, .mov .ecx (.mem ⟨.esp, 20⟩), .store ⟨.esp, 24⟩ .ecx]

theorem setArgs_eq : setArgs = copyArgs 44 7 ++ fixup := rfl

/-- The memory after `fixup` from `a`. -/
def fixMem (a : State) : Mem :=
  let m₁ := a.mem.writeW (addr (a.gpr .esp) 28) (a.mem.readW (addr (a.gpr .esp) 24) 32)
  m₁.writeW (addr (a.gpr .esp) 24) (m₁.readW (addr (a.gpr .esp) 20) 32)

/-- The addresses `fixup` accesses. -/
def fixTrace (E : BitVec 32) : List Leak :=
  [.addr (addr E 24), .addr (addr E 28), .addr (addr E 20), .addr (addr E 24)]

theorem fix_exists (a : State) (hr : ∀ d ∈ [20, 24], InRegions (a.rd ++ a.wr) (addr (a.gpr .esp) d) 4)
    (hw : ∀ d ∈ [24, 28], InRegions a.wr (addr (a.gpr .esp) d) 4) :
    ∃ S, execBlock isa fixup a = some (S, fixTrace (a.gpr .esp)) ∧
      (∀ q, q ≠ .ecx → S.gpr q = a.gpr q) ∧ S.rd = a.rd ∧ S.wr = a.wr ∧ S.mem = fixMem a ∧
      S.syms = a.syms ∧ S.unknowns = a.unknowns := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hw
  obtain ⟨r20, r24⟩ := hr
  obtain ⟨w24, w28⟩ := hw
  simp only [fixup, execBlock, isa, reduceExec, readSrc, State.load32, State.store32, ea_mk, r24,
    ite_true, Option.map_some, addrs, srcAddrs]
  simp [State.setReg, r20, w24, w28, fixMem, fixTrace]
  intro q h1
  simp [h1]

/-- The state after `fixup` from `a`. -/
def fixSt (a : State) : State := ((execBlock isa fixup a).map Prod.fst).getD a

theorem fix_run {a : State} (hr : ∀ d ∈ [20, 24], InRegions (a.rd ++ a.wr) (addr (a.gpr .esp) d) 4)
    (hw : ∀ d ∈ [24, 28], InRegions a.wr (addr (a.gpr .esp) d) 4) :
    execBlock isa fixup a = some (fixSt a, fixTrace (a.gpr .esp)) ∧
      (∀ q, q ≠ .ecx → (fixSt a).gpr q = a.gpr q) ∧ (fixSt a).rd = a.rd ∧ (fixSt a).wr = a.wr ∧
      (fixSt a).mem = fixMem a ∧ (fixSt a).syms = a.syms ∧ (fixSt a).unknowns = a.unknowns := by
  obtain ⟨S, h, hg, hrd, hwr, hm, hsy, hun⟩ := fix_exists a hr hw
  have e : fixSt a = S := by rw [fixSt, h]; rfl
  rw [e]
  exact ⟨h, hg, hrd, hwr, hm, hsy, hun⟩

theorem allocFrame_syms (b : Nat) (s : State) : (allocFrame b s).syms = s.syms := rfl
theorem cwCopy_syms (b k : Nat) (u : State) : (cwCopy b k u).syms = u.syms := rfl
theorem cwCopied_syms (b : Nat) (u : State) : ∀ m, (cwCopied b u m).syms = u.syms
  | 0 => rfl
  | m + 1 => by rw [cwCopied, cwCopy_syms, cwCopied_syms b u m]

/-- The state after the store of `rnd`. -/
def stZ (c : State) : State := { c with mem := c.mem.writeW (addr (c.gpr .esp) 20) (c.gpr .eax) }

@[simp] theorem stZ_rd (c : State) : (stZ c).rd = c.rd := rfl
@[simp] theorem stZ_wr (c : State) : (stZ c).wr = c.wr := rfl
@[simp] theorem stZ_gpr (c : State) : (stZ c).gpr = c.gpr := rfl
@[simp] theorem stZ_syms (c : State) : (stZ c).syms = c.syms := rfl
theorem stZ_mem (c : State) : (stZ c).mem = c.mem.writeW (addr (c.gpr .esp) 20) (c.gpr .eax) := rfl

theorem stZ_run {c : State} (hw : InRegions c.wr (addr (c.gpr .esp) 20) 4) :
    execBlock isa [.store ⟨.esp, 20⟩ .eax] c = some (stZ c, [.addr (addr (c.gpr .esp) 20)]) := by
  simp only [execBlock, isa, reduceExec, State.store32, ea_mk, hw, ite_true, Option.map_some, addrs]
  rfl

/-- The state after `zeroAddr`. -/
abbrev symSt (b : State) : State := symPopped zeroName b

theorem sym_exec (b : State) (hsp : 4 ≤ (b.gpr .esp).toNat) :
    Exec isa zeroAddr b (List.replicate 3 (.addr ((b.gpr .esp - 4).setWidth 64))) (symSt b) ∧
      SymAddrPost zeroName b (symSt b) := by
  obtain ⟨t, s', he, hq⟩ := symFrame_ok zeroName b hsp
  have hp : isa.push (.symPush .eax zeroName) b = some (symPushed zeroName b) := by
    simp [isa, push, symPushed, hsp, below]
  have hq' : isa.pop (.pop .ecx 1) (symPushed zeroName b) (symPushed zeroName b) =
      some (symPopped zeroName b) := by
    simp [isa, pop, symPushed, symPopped, State.setReg, arithFlags, below]
  have hc := Exec.frame hp (Exec.block (is := []) rfl) hq'
  obtain ⟨rfl, rfl⟩ := Exec.det he hc
  exact ⟨by rw [← symFrame_trace hsp he]; exact he, hq⟩

/-- `zeroAddr` keeps the words at and above `esp`. -/
theorem sym_slot {b : State} (hp : SymAddrPost zeroName b (symSt b)) (hb4 : 4 ≤ (b.gpr .esp).toNat) {d : Nat}
    (hfit : (b.gpr .esp).toNat + d + 4 ≤ 2 ^ 32) :
    (symSt b).mem.readW (addr (b.gpr .esp) d) 32 = b.mem.readW (addr (b.gpr .esp) d) 32 := by
  rw [addr_eq (by omega_using [hfit])]
  refine hp.frame.readW (r := ⟨(b.gpr .esp).setWidth 64 + BitVec.ofNat 64 d, 4⟩) (Region.contains_self _ _)
    (fun r hr => ?_) (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  rw [below, Taint.sub_setWidth hb4]
  exact Offset.disjoint_below _ (by omega_using [hfit])

/-! ## The signatures -/

/-- Argument slot `i` of `u`, as a word of the contract. -/
abbrev av (u : State) (i : Nat) : BitVec 64 := (arg u i).setWidth 64

theorem det_slots (k : KeyArr) (L W : Nat) : slots (detSig k L W) = 7 := rfl
theorem hed_slots (k : KeyArr) (L W : Nat) : slots (hedSig k L W) = 8 := rfl
theorem det_hl (k : KeyArr) (L W : Nat) : Sig.noLists (detSig k L W).params = true := rfl
theorem hed_hl (k : KeyArr) (L W : Nat) : Sig.noLists (hedSig k L W).params = true := rfl

theorem det_args (k : KeyArr) (L W : Nat) (u : State) :
    stackArgs (detSig k L W) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6] := rfl

theorem hed_args (k : KeyArr) (L W : Nat) (u : State) :
    stackArgs (hedSig k L W) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6, av u 7] := rfl

theorem det_all (k : KeyArr) (L W : Nat) (u : State) :
    allRegions (detSig k L W) true u =
      [(⟨av u 0, k.n * k.elem.size⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, L * Elem.size .u8⟩, true),
        (⟨av u 6, W * Elem.size .u64⟩, true), (⟨argAddr u 0, 4 * 7⟩, true)] := rfl

theorem hed_bufs (k : KeyArr) (L W : Nat) (u : State) :
    Sig.bufs (hedSig k L W).params (stackArgs (hedSig k L W) u) =
      [(⟨av u 0, k.n * k.elem.size⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, 32 * Elem.size .u8⟩, false),
        (⟨av u 6, L * Elem.size .u8⟩, true), (⟨av u 7, W * Elem.size .u64⟩, true)] := rfl

theorem hed_all (k : KeyArr) (L W : Nat) (u : State) :
    allRegions (hedSig k L W) true u =
      [(⟨av u 0, k.n * k.elem.size⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, 32 * Elem.size .u8⟩, false),
        (⟨av u 6, L * Elem.size .u8⟩, true), (⟨av u 7, W * Elem.size .u64⟩, true),
        (⟨argAddr u 0, 4 * 8⟩, true)] := by
  rw [allRegions, hed_bufs]; rfl

theorem det_bufs (k : KeyArr) (L W : Nat) (u : State) :
    Sig.bufs (detSig k L W).params (stackArgs (detSig k L W) u) =
      [(⟨av u 0, k.n * k.elem.size⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, L * Elem.size .u8⟩, true),
        (⟨av u 6, W * Elem.size .u64⟩, true)] := rfl

/-! ## The wrapper's contract -/

/-- The table of 32 zero bytes. -/
abbrev K0 : List (String × List (BitVec 64)) := [Proof.MlDsa.Det.zeroRnd]

/-- The deterministic contract, under the calling convention with the table. -/
abbrev detC (k : KeyArr) (L W : Nat) (pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop))
    (post : (detSig k L W).Post abi.ptrBits) (st : Nat)
    (leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))) : Contract isa :=
  (detSig k L W).contract (abi.withConsts K0) pre post true st leak

/-- The table's address. -/
abbrev zW (s : State) : BitVec 32 := s.syms zeroName

/-- The table's address, in 64 bits. -/
abbrev zA (s : State) : Addr := (zW s).setWidth 64

/-- The `esp` of `s`, in 64 bits. -/
abbrev sp64 (s : State) : Addr := (s.gpr .esp).setWidth 64

section
variable {k : KeyArr} {L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State} (hs : (detC k L W pre post st leak).pre s) :
    st ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 4 + 4 * 7 ≤ 2 ^ 32 ∧
      s.rd = [⟨av s 0, k.n * k.elem.size⟩, ⟨av s 1, (av s 2).toNat * Elem.size .u8⟩,
        ⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, ⟨zA s, 8 * 4⟩] ∧
      s.wr = [⟨av s 5, L * Elem.size .u8⟩, ⟨av s 6, W * Elem.size .u64⟩, ⟨argAddr s 0, 4 * 7⟩] ∧
      (allRegions (detSig k L W) true s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨sp64 s, 4⟩ :: stackBelow (sp64 s) st : List Region),
        ∀ a ∈ allRegions (detSig k L W) true s, r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (detSig k L W).params (stackArgs (detSig k L W) s), a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (stackArgs (detSig k L W) s) s.mem ∧
      ConstsOk K0 st s := by
  obtain ⟨hs0, hk⟩ := pre_consts.mp hs
  obtain ⟨⟨hst, hfit⟩, hrd, hwr, hpw, hres, hnw, hp⟩ := (pre_stack (det_hl k L W)).mp hs0
  refine ⟨hst, hfit, ?_, by rw [stripConsts_wr] at hwr; rw [hwr, det_all]; rfl, hpw, hres, hnw, hp, hk⟩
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
      ∀ r ∈ (⟨sp64 s, 4⟩ :: stackBelow (sp64 s) st : List Region), (⟨zA s, 8 * 4⟩ : Region).Disjoint r :=
  hk.2.2.1 _ (List.mem_cons_self ..)

end

/-! ## The call's site -/

/-- The frame's base. -/
abbrev fb (s : State) : BitVec 32 := s.gpr .esp - BitVec.ofNat 32 44

/-- The state after the copies. -/
abbrev cpSt (s : State) : State := cwCopied 44 (allocFrame 44 s) 7

/-- The state the call is made from. -/
def siteSt (s : State) : State := stZ (symSt (fixSt (cpSt s)))

/-- The hedged function's argument slot `i` in the frame, from the wrapper's
arguments. -/
def hv (s : State) (i : Nat) : BitVec 32 :=
  if i < 5 then arg s i else if i = 5 then zW s else arg s (i - 1)

theorem fb_64 {s : State} (h : 48 ≤ (s.gpr .esp).toNat) : (fb s).setWidth 64 = sp64 s - BitVec.ofNat 64 44 :=
  Taint.sub_setWidth (by omega_using [h])

theorem fb_toNat {s : State} (h : 48 ≤ (s.gpr .esp).toNat) : (fb s).toNat = (s.gpr .esp).toNat - 44 :=
  sub_toNat (by omega_using [h])

/-- The frame's addresses, in 64 bits. -/
theorem fb_addr {s : State} (h : 48 ≤ (s.gpr .esp).toNat) (hfit : (s.gpr .esp).toNat + 32 ≤ 2 ^ 32)
    {d : Nat} (hd : d < 76) : addr (fb s) d = sp64 s - BitVec.ofNat 64 44 + BitVec.ofNat 64 d := by
  rw [addr_eq (by rw [fb_toNat h]; omega_using [h, hfit, hd]), fb_64 h]

/-- The caller's argument slot `j`, from the frame's base. -/
theorem fb_arg (s : State) (j : Nat) : addr (fb s) (44 + 4 + 4 * j) = argAddr s j := by
  rw [addr, argAddr, show 44 + 4 + 4 * j = 44 + (4 + 4 * j) by omega_using [], sub_add_ofNat]

section
variable {k : KeyArr} {L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- What the frame's allocation and the blocks before the call do. -/
theorem site_facts {s : State} (hs : (detC k L W pre post st leak).pre s) (h48 : 48 ≤ st) :
    execBlock isa setArgs (allocFrame 44 s) =
        some (fixSt (cpSt s), cwCopyTrace 44 (fb s) 7 ++ fixTrace (fb s)) ∧
      Exec isa zeroAddr (fixSt (cpSt s)) (List.replicate 3 (.addr ((fb s - 4).setWidth 64)))
        (symSt (fixSt (cpSt s))) ∧
      execBlock isa [.store ⟨.esp, 20⟩ .eax] (symSt (fixSt (cpSt s))) =
        some (siteSt s, [.addr (addr (fb s) 20)]) ∧
      (siteSt s).gpr .esp = fb s ∧ (siteSt s).rd = s.rd ∧
      (siteSt s).wr = ⟨(fb s).setWidth 64, 44⟩ :: s.wr ∧ (siteSt s).syms = s.syms ∧
      (∀ q, q ≠ .eax → q ≠ .ecx → q ≠ .esp → (siteSt s).gpr q = s.gpr q) ∧
      Frame [⟨sp64 s - BitVec.ofNat 64 48, 48⟩] s.mem (siteSt s).mem ∧
      ∀ i < 8, (siteSt s).mem.readW (addr (fb s) (4 * i)) 32 = hv s i := by
  obtain ⟨hst, hfit, -, hwr, -⟩ := det_pre hs
  have hE := (s.gpr .esp).isLt
  have hu : (allocFrame 44 s).gpr .esp = fb s := allocFrame_esp _ _
  have hA : ∀ {d : Nat}, d < 76 → addr (fb s) d = sp64 s - BitVec.ofNat 64 44 + BitVec.ofNat 64 d :=
    fun hd => fb_addr (s := s) (by omega_using [hst, h48]) (by omega_using [hfit]) hd
  have hfbN := fb_toNat (s := s) (by omega_using [hst, h48])
  have hF64 := fb_64 (s := s) (by omega_using [hst, h48])
  -- Every frame address is in the frame's region.
  have inF : ∀ d, d + 4 ≤ 44 → (⟨(fb s).setWidth 64, 44⟩ : Region).Contains (addr (fb s) d) 4 := fun d hd => by
    rw [hA (by omega_using [hd]), hF64]; exact Offset.contains_base _ hd (by omega_using [hd])
  have hargs : (⟨argAddr s 0, 4 * 7⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  -- The copies.
  have hrun1 := cwCopies_run (bytes := 44) (u := allocFrame 44 s) 7
    (fun j hj => ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hargs), by
      rw [hu, fb_arg, argAddr, argAddr]
      have e : (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * j)).setWidth 64 = sp64 s + BitVec.ofNat 64 (4 + 4 * j) :=
        addr_eq (x := s.gpr .esp) (by omega_using [hfit, hj])
      have e0 : (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64 = sp64 s + BitVec.ofNat 64 4 :=
        addr_eq (x := s.gpr .esp) (by omega_using [hfit])
      rw [e, e0]
      exact Offset.contains _ (by omega_using []) (by omega_using [hj]) (by omega_using [hfit])⟩)
    (fun j hj => ⟨_, List.mem_cons_self .., by rw [hu]; exact inF _ (by omega_using [hj])⟩)
  obtain ⟨fc, hvc⟩ := cwCopied_mem (bytes := 44) (u := allocFrame 44 s) 7
    (by rw [hu, hfbN]; omega_using [hst, h48, hfit]) (by decide)
  rw [hu] at hrun1 fc hvc
  -- The moves.
  have hcp : (cpSt s).gpr .esp = fb s := by rw [cwCopied_esp, hu]
  have hcpw : (cpSt s).wr = ⟨(fb s).setWidth 64, 44⟩ :: s.wr := by rw [cwCopied_wr, allocFrame_wr]
  have hcpr : (cpSt s).rd = s.rd := by rw [cwCopied_rd, allocFrame_rd]
  obtain ⟨hrun2, hg2, hrd2, hwr2, hm2, hsy2, -⟩ := fix_run (a := cpSt s)
    (fun d hd => ⟨_, List.mem_append_right _ (by rw [hcpw]; exact List.mem_cons_self ..), by
      rw [hcp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact inF _ (by decide)⟩)
    (fun d hd => ⟨_, by rw [hcpw]; exact List.mem_cons_self .., by
      rw [hcp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact inF _ (by decide)⟩)
  have hb : (fixSt (cpSt s)).gpr .esp = fb s := by rw [hg2 _ (by decide), hcp]
  -- The table's address.
  obtain ⟨hx3, hp3⟩ := sym_exec (fixSt (cpSt s)) (by rw [hb, hfbN]; omega_using [hst, h48])
  have hc : (symSt (fixSt (cpSt s))).gpr .esp = fb s := by rw [hp3.gpr .esp (by decide), hb]
  have hsiteE : siteSt s = stZ (symSt (fixSt (cpSt s))) := rfl
  have hcw : (symSt (fixSt (cpSt s))).wr = ⟨(fb s).setWidth 64, 44⟩ :: s.wr := by rw [hp3.wr, hwr2, hcpw]
  have hrun4 := stZ_run (c := symSt (fixSt (cpSt s)))
    ⟨_, by rw [hcw]; exact List.mem_cons_self .., by rw [hc]; exact inF _ (by decide)⟩
  rw [hc] at hrun4
  rw [hb] at hx3
  have hrunA : execBlock isa setArgs (allocFrame 44 s) =
      some (fixSt (cpSt s), cwCopyTrace 44 (fb s) 7 ++ fixTrace (fb s)) := by
    rw [setArgs_eq, execBlock_append, hrun1]
    simp only [Option.bind_some]
    rw [hrun2, hcp, Option.map_some]
  -- The slots.
  have sep : ∀ d e, d + 4 ≤ e ∨ e + 4 ≤ d → d < 72 → e < 72 →
      Mem.Sep (addr (fb s) d) (32 / 8) (addr (fb s) e) (32 / 8) := fun d e h hd he => by
    rw [hA (by omega_using [hd]), hA (by omega_using [he])]
    exact Offset.sep _ h (by omega_using [hd]) (by omega_using [he])
  have hsymMem : ∀ d, d + 4 ≤ 44 → (symSt (fixSt (cpSt s))).mem.readW (addr (fb s) d) 32 =
      (fixSt (cpSt s)).mem.readW (addr (fb s) d) 32 := fun d hd => by
    have := sym_slot hp3 (by rw [hb, hfbN]; omega_using [hst, h48]) (d := d)
      (by rw [hb, hfbN]; omega_using [hst, h48, hfit, hd])
    rwa [hb] at this
  have heax : (symSt (fixSt (cpSt s))).gpr .eax = zW s := by
    rw [hp3.addr, hsy2, cwCopied_syms, allocFrame_syms]
  have hcopy : ∀ j < 7, (cpSt s).mem.readW (addr (fb s) (4 * j)) 32 = arg s j := fun j hj => by
    rw [hvc j hj, allocFrame_mem, fb_arg]; rfl
  rw [hsiteE]
  refine ⟨hrunA, hx3, hrun4, by rw [stZ_gpr, hc], ?_, by rw [stZ_wr, hcw], ?_, fun q h1 h2 h3 => ?_, ?_,
    fun i hi => ?_⟩
  · rw [stZ_rd, hp3.rd, hrd2, hcpr]
  · rw [stZ_syms, hp3.syms, hsy2, cwCopied_syms, allocFrame_syms]
  · rw [stZ_gpr, hp3.gpr q (by simp [h1, h2]), hg2 q h2, cwCopied_gpr _ _ h1, allocFrame_gpr _ _ h3]
  · -- The frame's writes, the symbol's word and the copies, all below `esp`.
    rw [stZ_mem, hc]
    have hsub : ∀ d, d + 4 ≤ 44 → (⟨sp64 s - BitVec.ofNat 64 48, 48⟩ : Region).Contains (addr (fb s) d) (32 / 8) :=
      fun d hd => by
        rw [hA (by omega_using [hd])]
        rw [Offset.sub_ofNat_eq (sp64 s) (a := 44) (b := 48) (by decide)]
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact Offset.contains_base _ (by omega_using [hd]) (by omega_using [hd])
    have f1 : Frame [⟨sp64 s - BitVec.ofNat 64 48, 48⟩] s.mem (cpSt s).mem :=
      Frame.sub fc fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hF64, Offset.sub_ofNat_eq (sp64 s) (a := 44) (b := 48) (by decide)]
        exact Offset.sub_base _ (by decide)
    have f2 : Frame [⟨sp64 s - BitVec.ofNat 64 48, 48⟩] s.mem (fixSt (cpSt s)).mem := by
      rw [hm2, fixMem, hcp]
      exact Frame.writeW (Frame.writeW f1 (List.mem_singleton_self _) _ (hsub 28 (by decide)))
        (List.mem_singleton_self _) _ (hsub 24 (by decide))
    have f3 : Frame [⟨sp64 s - BitVec.ofNat 64 48, 48⟩] s.mem (symSt (fixSt (cpSt s))).mem :=
      f2.trans (Frame.sub hp3.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hb, below, Taint.sub_setWidth (by omega_using [hfbN, hst, h48]), hF64, BitVec.sub_sub,
          ← BitVec.ofNat_add]
        exact Offset.sub_below _ (by decide) (by decide))
    exact Frame.writeW f3 (List.mem_singleton_self _) _ (hsub 20 (by decide))
  · rw [stZ_mem, hc]
    by_cases h5 : i = 5
    · subst h5
      rw [show 4 * 5 = 20 from rfl, Mem.readW_writeW_self32, heax]; simp [hv]
    · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h5]) (by omega_using [hi]) (by decide)) (by decide),
        hsymMem _ (by omega_using [hi]), hm2, fixMem, hcp]
      by_cases h6 : i = 6
      · subst h6
        rw [show 4 * 6 = 24 from rfl, Mem.readW_writeW_self32,
          Mem.readW_writeW_sep (sep 20 28 (by decide) (by decide) (by decide)) (by decide),
          show 20 = 4 * 5 from rfl, hcopy 5 (by decide)]
        simp [hv]
      · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h6]) (by omega_using [hi]) (by decide)) (by decide)]
        by_cases h7 : i = 7
        · subst h7
          rw [show 4 * 7 = 28 from rfl, Mem.readW_writeW_self32, show 24 = 4 * 6 from rfl, hcopy 6 (by decide)]
          simp [hv]
        · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h7]) (by omega_using [hi]) (by decide)) (by decide),
            hcopy i (by omega_using [hi, h5, h6, h7])]
          simp only [hv, show i < 5 by omega_using [hi, h5, h6, h7], ↓reduceIte]

end

/-! ## The callee's entry -/

/-- The state the callee is entered in, before its permissions are narrowed. -/
def entrySt (s : State) : State := (siteSt s).callEntry

theorem sb_mem (p : Addr) (n : Nat) : (⟨p - BitVec.ofNat 64 (n + 1), n + 1⟩ : Region) ∈ stackBelow p (n + 1) :=
  List.mem_singleton_self _

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

theorem det_sp {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    stack + 48 ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 32 ≤ 2 ^ 32 := by
  obtain ⟨h1, h2, -⟩ := det_pre hs
  exact ⟨h1, by omega_using [h2]⟩

theorem entry_esp {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    (entrySt s).gpr .esp = fb s - 4 := by
  rw [entrySt, State.callEntry_esp, (site_facts hs (by omega_using [])).2.2.2.1]

theorem entry_esp64 {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ((entrySt s).gpr .esp).setWidth 64 = sp64 s - BitVec.ofNat 64 48 := by
  obtain ⟨h1, -⟩ := det_sp hs
  rw [entry_esp hs, fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  exact Taint.sub_setWidth (by omega_using [h1])

theorem entry_espN {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ((entrySt s).gpr .esp).toNat = (s.gpr .esp).toNat - 48 := by
  obtain ⟨h1, -⟩ := det_sp hs
  rw [entry_esp hs, fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  exact sub_toNat (by omega_using [h1])

theorem entry_arg {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) {i : Nat} (hi : i < 8) :
    arg (entrySt s) i = hv s i := by
  obtain ⟨h1, h2⟩ := det_sp hs
  obtain ⟨-, -, -, hesp, -, -, -, -, -, hsl⟩ := site_facts hs (by omega_using [])
  have hN := fb_toNat (s := s) (by omega_using [h1])
  rw [entrySt, arg_callEntry (by rw [hesp, hN]; omega_using [h1]) (by rw [hesp, hN]; omega_using [h1, h2, hi]), hesp]
  exact hsl i hi

/-- The callee's arguments: the wrapper's, with the table's address inserted as `rnd`. -/
theorem entry_args {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    stackArgs (hedSig k L W) (entrySt s) = ins (stackArgs (detSig k L W) s) (zA s) := by
  rw [hed_args, det_args]
  simp only [av, entry_arg hs (show 0 < 8 by decide), entry_arg hs (show 1 < 8 by decide),
    entry_arg hs (show 2 < 8 by decide), entry_arg hs (show 3 < 8 by decide), entry_arg hs (show 4 < 8 by decide),
    entry_arg hs (show 5 < 8 by decide), entry_arg hs (show 6 < 8 by decide), entry_arg hs (show 7 < 8 by decide)]
  rfl

/-- The callee's regions. -/
theorem entry_all {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    allRegions (hedSig k L W) true (entrySt s) =
      [(⟨av s 0, k.n * k.elem.size⟩, false), (⟨av s 1, (av s 2).toNat * Elem.size .u8⟩, false),
        (⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, false), (⟨zA s, 32 * Elem.size .u8⟩, false),
        (⟨av s 5, L * Elem.size .u8⟩, true), (⟨av s 6, W * Elem.size .u64⟩, true),
        (⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩, true)] := by
  obtain ⟨h1, -⟩ := det_sp hs
  have h := entry_args hs
  rw [hed_args, det_args] at h
  simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := h
  have hA : argAddr (entrySt s) 0 = sp64 s - BitVec.ofNat 64 44 := by
    rw [argAddr, entry_esp hs, show 4 + 4 * 0 = 4 from rfl, show (BitVec.ofNat 32 4 : BitVec 32) = 4 from rfl,
      BitVec.sub_add_cancel]
    exact fb_64 (by omega_using [h1])
  rw [hed_all, e0, e1, e2, e3, e4, e5, e6, e7, hA]

/-- `entrySt` changes memory only in the 48 bytes below the wrapper's `esp`. -/
theorem entry_frame {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    Frame [⟨sp64 s - BitVec.ofNat 64 48, 48⟩] s.mem (entrySt s).mem := by
  obtain ⟨h1, -⟩ := det_sp hs
  obtain ⟨-, -, -, hesp, -, -, -, -, f, -⟩ := site_facts hs (by omega_using [])
  rw [entrySt, State.callEntry_mem, hesp]
  refine Frame.writeW f (List.mem_singleton_self _) _ ?_
  rw [fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
    Taint.sub_setWidth (by omega_using [h1])]
  exact Offset.contains_below _ (a := 48) (b := 48) (Nat.le_refl _) (by omega_using []) (by decide)

/-- The wrapper's stack below `esp`, which its contract reserves, is apart
from its regions. -/
theorem res_disj {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s)
    {R : Region} (hR : Region.Sub R ⟨sp64 s - BitVec.ofNat 64 (stack + 48), stack + 48⟩) :
    ∀ a ∈ allRegions (detSig k L W) true s, R.Disjoint a.1 := by
  obtain ⟨-, -, -, -, -, hres, -⟩ := det_pre hs
  intro a ha
  exact (hres _ (List.mem_cons_of_mem _ (sb_mem _ (stack + 47))) a ha).sub_left hR

/-- So is the table. -/
theorem res_disjZ {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s)
    {R : Region} (hR : Region.Sub R ⟨sp64 s - BitVec.ofNat 64 (stack + 48), stack + 48⟩) :
    R.Disjoint ⟨zA s, 8 * 4⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := det_pre hs
  exact ((zero_apart hk).2.2 _ (List.mem_cons_of_mem _ (sb_mem _ (stack + 47)))).symm.sub_left hR

theorem sub48 (p : Addr) (stack : Nat) {a n : Nat} (h₁ : a ≤ 48) (h₂ : 48 - a + n ≤ 48) :
    Region.Sub ⟨p - BitVec.ofNat 64 a, n⟩ ⟨p - BitVec.ofNat 64 (stack + 48), stack + 48⟩ :=
  Offset.sub_below p (by omega_using [h₁]) (by omega_using [h₁, h₂])

/-- The wrapper's buffers keep their bytes on the callee's entry. -/
theorem entry_agree {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (stackArgs (detSig k L W) s), ∀ a, b.1.Contains a 1 →
      s.mem a = (entrySt s).mem a := by
  intro b hb a ha
  refine (entry_frame hs a fun r hr hc => ?_).symm
  simp only [List.mem_singleton] at hr; subst hr
  exact res_disj hs (sub48 _ stack (Nat.le_refl _) (by omega_using [])) b (List.mem_append_left _ hb) a hc ha

/-- The 32 bytes at `zA s` are zero on the callee's entry. -/
theorem entry_zero {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ∀ i < 32, (entrySt s).mem (zA s + BitVec.ofNat 64 i) = 0 := by
  intro i hi
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := det_pre hs
  rw [← zero_held hk i hi]
  refine (entry_frame hs _ fun r hr hc => ?_)
  simp only [List.mem_singleton] at hr; subst hr
  exact res_disjZ hs (sub48 _ stack (Nat.le_refl _) (by omega_using [])) _ hc
    (Offset.contains_base _ (d := i) (n := 1) (k := 8 * 4) (by omega_using [hi]) (by omega_using [hi]))

/-- The callee's regions are pairwise apart where one is writable. -/
theorem entry_pairwise {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    (allRegions (hedSig k L W) true (entrySt s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) := by
  obtain ⟨-, -, -, hwr, hpw, -, -, -, hk⟩ := det_pre hs
  have hz := (zero_apart hk).2.1
  rw [hwr] at hz
  have hF := res_disj hs (R := ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩) (sub48 _ stack (by decide) (by decide))
  have hFZ := res_disjZ hs (R := ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩) (sub48 _ stack (by decide) (by decide))
  rw [det_all] at hpw hF
  rw [entry_all hs]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and] at hpw hz hF ⊢
  obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩, ⟨c1, c2, -⟩, ⟨d1, -⟩, -⟩ := hpw
  obtain ⟨z4, z5, -⟩ := hz
  obtain ⟨f0, f1, f2, f3, f4, -⟩ := hF
  exact ⟨⟨a1, a2, f0.symm⟩, ⟨b1, b2, f1.symm⟩, ⟨c1, c2, f2.symm⟩, ⟨z4, z5, hFZ.symm⟩, ⟨d1, f3.symm⟩,
    ⟨f4.symm, fun _ => trivial⟩⟩

/-- The callee's reserved stack is apart from its regions. -/
theorem entry_reserved {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ∀ r ∈ (⟨sp64 s - BitVec.ofNat 64 48, 4⟩ :: stackBelow (sp64 s - BitVec.ofNat 64 48) stack : List Region),
      ∀ a ∈ allRegions (hedSig k L W) true (entrySt s), r.Disjoint a.1 := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  have hsub : ∀ r ∈ (⟨sp64 s - BitVec.ofNat 64 48, 4⟩ :: stackBelow (sp64 s - BitVec.ofNat 64 48) stack :
      List Region), Region.Sub r ⟨sp64 s - BitVec.ofNat 64 (stack + 48), stack + 48⟩ ∧
        (r = ⟨sp64 s - BitVec.ofNat 64 48, 4⟩ ∨ r = ⟨sp64 s - BitVec.ofNat 64 (stack + 48), stack⟩) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨sub48 _ stack (by decide) (by decide), .inl rfl⟩
    · rcases stack with _ | n
      · simp [stackBelow] at hr
      · simp only [stackBelow, List.mem_singleton] at hr; subst hr
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 48 + (n + 1) = n + 1 + 48 by omega_using []]
        exact ⟨Region.sub_prefix (by omega_using []), .inr rfl⟩
  intro r hr a ha
  obtain ⟨hR, hr'⟩ := hsub r hr
  have hd := res_disj hs hR
  have hz := res_disjZ hs hR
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
  · show r.Disjoint ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩
    have e : sp64 s - BitVec.ofNat 64 44 = sp64 s - BitVec.ofNat 64 48 + BitVec.ofNat 64 4 := by
      rw [Offset.sub_ofNat_eq (sp64 s) (a := 44) (b := 48) (by decide)]
    rw [e]
    rcases hr' with rfl | rfl
    · exact Offset.base_disjoint _ (by decide) (by omega_using [])
    · have e2 : sp64 s - BitVec.ofNat 64 (stack + 48) = sp64 s - BitVec.ofNat 64 48 - BitVec.ofNat 64 stack := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
      rw [e2]
      exact (Offset.disjoint_below _ (by omega_using [hst])).symm

end

/-! ## The callee's precondition -/

/-- The callee's state, with the permissions of its contract. -/
def narrowD (k : KeyArr) (L W : Nat) (s : State) : State :=
  (entrySt s).withRegions (((allRegions (hedSig k L W) true (entrySt s)).filter (!·.2)).map (·.1))
    (((allRegions (hedSig k L W) true (entrySt s)).filter (·.2)).map (·.1))

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

theorem narrowD_args (s : State) : stackArgs (hedSig k L W) (narrowD k L W s) = stackArgs (hedSig k L W) (entrySt s) :=
  rfl

/-- The wrapper's precondition gives the callee's, in `narrowD`, if the
callee's precondition holds of the wrapper's arguments with the zero bytes
inserted (`hpre`). -/
theorem narrowD_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    ((hedSig k L W).contract abi pre8 post8 true stack leak8).pre (narrowD k L W s) := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  obtain ⟨-, -, -, -, -, -, hb, hp, hk⟩ := det_pre hs
  have hN := entry_espN hs
  have e1 : allRegions (hedSig k L W) true (narrowD k L W s) = allRegions (hedSig k L W) true (entrySt s) := rfl
  have e2 : (narrowD k L W s).gpr .esp = (entrySt s).gpr .esp := rfl
  refine (pre_stack (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩,
    (congrArg (fun l => (l.filter (!·.2)).map (·.1)) e1).symm, (congrArg (fun l => (l.filter (·.2)).map (·.1)) e1).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [e2]; omega_using [hN, hst]
  · rw [e2, hed_slots]; omega_using [hN, hst, hfit]
  · rw [e1]; exact entry_pairwise hs
  · rw [e1, e2, entry_esp64 hs]
    exact entry_reserved hs
  · intro a ha
    have h := entry_args hs
    rw [hed_args, det_args] at h
    simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := h
    rw [narrowD_args, hed_bufs, e0, e1, e2, e3, e4, e5, e6, e7] at ha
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
  · show Curry.apply _ pre8 (stackArgs (hedSig k L W) (narrowD k L W s)) (entrySt s).mem
    rw [narrowD_args, entry_args hs]
    exact hpre _ _ _ _ rfl (entry_agree hs) (entry_zero hs) hp

end

/-! ## The wrapper -/

theorem noEsp {c : Prog isa} (h : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  rw [Code.allInstrs_eq]
  exact List.all_eq_true.mpr fun i hi => by simp [h i hi]

/-- `wrap`'s frame body writes `esp` only if its callee does. -/
theorem wrap_main_noSp {name : String} {c : Prog isa} (hc : NoSp c) :
    NoSp (.seq (.block setArgs) (.seq zeroAddr (.seq (.block [.store ⟨.esp, 20⟩ .eax]) (.call name c))) :
      Prog isa) :=
  NoSp.of_all (by
    simp only [zeroAddr, Code.allInstrs, noEsp hc, Bool.and_true]
    decide)

theorem wrap_noSp {name : String} {c : Prog isa} (hc : NoSp c) : NoSp (wrap name c) :=
  NoSp.of_all (by
    simp only [wrap, zeroAddr, Code.allInstrs, noEsp hc, Bool.and_true]
    decide)

/-- The stack `wrap` and its callee use: its frame, and the callee's with
its return address. -/
theorem stackUse_wrap {name : String} {c : Prog isa} {n : Nat} (h : stackUse c ≤ n) :
    stackUse (wrap name c) ≤ n + 48 := by
  simp only [wrap, zeroAddr, stackUse, frameBytes, Nat.zero_max, Nat.zero_add]
  show max 4 (stackUse c + 4) + 44 ≤ n + 4 + 44
  exact Nat.add_le_add_right (Nat.max_le.mpr ⟨by omega_using [], Nat.add_le_add_right h 4⟩) 44

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The callee's regions are among the call site's. -/
theorem site_covers {s : State} (hs : (detC k L W pre post (stack + 48) leak).pre s) :
    Covers ((((allRegions (hedSig k L W) true (entrySt s)).filter (!·.2)).map (·.1)) ++
        (((allRegions (hedSig k L W) true (entrySt s)).filter (·.2)).map (·.1))) ((siteSt s).rd ++ (siteSt s).wr) ∧
      Covers (((allRegions (hedSig k L W) true (entrySt s)).filter (·.2)).map (·.1)) (siteSt s).wr := by
  obtain ⟨hst, -⟩ := det_sp hs
  obtain ⟨-, -, hrd, hwr, -⟩ := det_pre hs
  obtain ⟨-, -, -, -, hrd', hwr', -⟩ := site_facts hs (by omega_using [])
  have hfr : Covers [⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩] (siteSt s).wr :=
    Covers.one ⟨_, by rw [hwr', fb_64 (by omega_using [hst])]; exact List.mem_cons_self .., by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega_using []⟩
  have hR : ((allRegions (hedSig k L W) true (entrySt s)).filter (!·.2)).map (·.1) =
      [⟨av s 0, k.n * k.elem.size⟩, ⟨av s 1, (av s 2).toNat * Elem.size .u8⟩,
        ⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, ⟨zA s, 8 * 4⟩] := by rw [entry_all hs]; rfl
  have hW : ((allRegions (hedSig k L W) true (entrySt s)).filter (·.2)).map (·.1) =
      [⟨av s 5, L * Elem.size .u8⟩, ⟨av s 6, W * Elem.size .u64⟩, ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩] := by
    rw [entry_all hs]; rfl
  have mW : Covers [⟨av s 5, L * Elem.size .u8⟩, ⟨av s 6, W * Elem.size .u64⟩] (siteSt s).wr :=
    Covers.of_mem fun r hr => by
      rw [hwr', hwr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
  have cW : Covers [⟨av s 5, L * Elem.size .u8⟩, ⟨av s 6, W * Elem.size .u64⟩,
      ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩] (siteSt s).wr := fun a n h => by
    obtain ⟨R, hR', hc⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
    rcases hR' with rfl | rfl | rfl
    · exact mW a n ⟨_, List.mem_cons_self .., hc⟩
    · exact mW a n ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hc⟩
    · exact hfr a n ⟨_, List.mem_cons_self .., hc⟩
  rw [hR, hW]
  refine ⟨Covers.append_left (Covers.of_mem fun r hr => ?_) (Covers.right cW), cW⟩
  rw [hrd', hrd]
  exact List.mem_append_left _ hr
end

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
  {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}

/-- A run of `wrap` from the caller's state `s`. -/
theorem wrap_wp {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hc : NoSp c) (hd : stackUse c ≤ stack)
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
    {s : State} (hs : (detC k L W pre post (stack + 48) (some leak7)).pre s) :
    WP isa (wrap name c) s fun G =>
      abiPreserved s G ∧ (detC k L W pre post (stack + 48) (some leak7)).post s G := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  obtain ⟨-, -, -, hwr, -, hres, -⟩ := det_pre hs
  obtain ⟨hrunA, hx3, hrun4, hesp, -, hwr', -, hg, hfr, -⟩ := site_facts hs (by omega_using [])
  have hE := (s.gpr .esp).isLt
  have hN := fb_toNat (s := s) (by omega_using [hst])
  have hF64 := fb_64 (s := s) (by omega_using [hst])
  obtain ⟨hcv, hcw⟩ := site_covers hs
  refine WP.frameAlloc (by decide) (by decide) (by decide) (by omega_using [hst]) (wrap_main_noSp hc) ?_
  refine WP.seq (WP.block ⟨_, hrunA, ?_⟩)
  refine WP.seq ⟨_, _, hx3, ?_⟩
  refine WP.seq (WP.block ⟨_, hrun4, ?_⟩)
  refine WP.call (k := (hedSig k L W).contract abi pre8 post8 true stack (some leak8)) h.1 hc
    (by rw [hesp, hN]; omega_using [hd, hst]) (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre hs) hcv hcw
    (fun c' hrd' hwr'' hcs hfr' _ ⟨s₂, hm, hg2, hq⟩ => ?_)
  intro mm u fl
  have hfl : Frame [⟨sp64 s - BitVec.ofNat 64 44, 44⟩] c'.mem mm := by
    rwa [below, Taint.sub_setWidth (by omega_using [hst])] at fl
  have hcsR : ∀ q ∈ calleeSaved, q ≠ .esp → c'.gpr q = s.gpr q := fun q hq hq' => by
    rw [hcs q hq]
    exact hg q (by intro e; subst e; simp [calleeSaved] at hq) (by intro e; subst e; simp [calleeSaved] at hq) hq'
  have hesp' : c'.gpr .esp = fb s := by rw [hcs .esp (by simp [calleeSaved]), hesp]
  show abiPreserved s { freed 44 c' with mem := mm, unknowns := u } ∧
    (detC k L W pre post (stack + 48) (some leak7)).post s { freed 44 c' with mem := mm, unknowns := u }
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · -- The callee-saved registers.
    by_cases hq' : q = .esp
    · subst hq'
      show (freed 44 c').gpr .esp = s.gpr .esp
      rw [freed_esp, hesp']; exact BitVec.sub_add_cancel _ _
    · show (freed 44 c').gpr q = s.gpr q
      rw [freed_gpr _ _ hq']; exact hcsR q hq hq'
  · -- The return address: memory changes only below `esp` and in the writable buffers.
    show mm.readW (sp64 s) 32 = s.mem.readW (sp64 s) 32
    rw [hfl.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [])) (by decide)]
    rw [hfr'.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
    · exact hfr.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [])) (by decide)
    · have hd0 := hres _ (List.mem_cons_self ..)
      rw [det_all] at hd0
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd0
      rcases List.mem_append.mp hr with hr | hr
      · have hW : ((allRegions (hedSig k L W) true (entrySt s)).filter (·.2)).map (·.1) =
            [⟨av s 5, L * Elem.size .u8⟩, ⟨av s 6, W * Elem.size .u64⟩, ⟨sp64 s - BitVec.ofNat 64 44, 4 * 8⟩] := by
          rw [entry_all hs]; rfl
        rw [hW] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hd0.2.2.2.1
        · exact hd0.2.2.2.2.1
        · exact (Offset.base_disjoint_below _ (n := 44) (k := 4) (by omega_using [])).sub_right
            (Region.sub_prefix (by decide))
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hesp, below, fb, BitVec.sub_sub, ← BitVec.ofNat_add, Taint.sub_setWidth (by omega_using [hst, hd])]
        exact (Offset.base_disjoint_below _ (n := 44 + (stackUse c + 4)) (k := 4)
          (by omega_using [hd, hst, hE])).sub_right (Region.sub_prefix (by omega_using []))
  · -- The postcondition.
    rw [post_consts, post_stack]
    show Curry.apply _ post (stackArgs (detSig k L W) s) s.mem mm
      (((freed 44 c').gpr .edx ++ (freed 44 c').gpr .eax).setWidth _)
    rw [freed_gpr _ _ (by decide), freed_gpr _ _ (by decide), ← hg2 .edx (by decide), ← hg2 .eax (by decide)]
    rw [post_stack] at hq
    change Curry.apply _ post8 (stackArgs (hedSig k L W) (narrowD k L W s)) (entrySt s).mem s₂.mem _ at hq
    rw [narrowD_args, entry_args hs, hm] at hq
    have hq' := hpost _ _ _ _ _ _ (stackArgs_length (detSig k L W) s) (entry_agree hs) (entry_zero hs) hq
    refine hpostOut _ _ _ _ _ (stackArgs_length (detSig k L W) s) (fun b hb x hx => ?_) hq'
    refine (hfl x fun R hR hc => ?_).symm
    simp only [List.mem_singleton] at hR; subst hR
    exact res_disj hs (sub48 _ stack (by decide) (by decide)) b (List.mem_append_left _ hb) x hc hx

end

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
  {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}

theorem av_setWidth (u : State) (i : Nat) : (av u i).setWidth 32 = arg u i := by
  simp only [av, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

/-- Two runs of `wrap` leak the same. -/
theorem wrap_ct {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m) :
    ConstantTime isa (detC k L W pre post (stack + 48) (some leak7)).pre
      (detC k L W pre post (stack + 48) (some leak7)).pub (wrap name c) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((detC k L W pre post (stack + 48) (some leak7)).pre σ₁ ∧
      (detC k L W pre post (stack + 48) (some leak7)).pre σ₂ ∧
      (detC k L W pre post (stack + 48) (some leak7)).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (detC k L W pre post (stack + 48) (some leak7)).pre σ₁ ∧
      (detC k L W pre post (stack + 48) (some leak7)).pre σ₂ ∧
      (detC k L W pre post (stack + 48) (some leak7)).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  obtain ⟨hp0, hsy⟩ := pub_consts.mp hp
  obtain ⟨⟨hesp, hlk⟩, hpa⟩ := (pubL_stack (det_hl k L W)).mp hp0
  have hfb : fb σ₁ = fb σ₂ := by simp only [fb, hesp]
  have hz : zA σ₁ = zA σ₂ := hsy _ (List.mem_cons_self ..)
  have hA : ∀ i, i < 7 → arg σ₁ i = arg σ₂ i := by
    intro i hi
    have := hpa i (by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi])
    have hw : (widths (detSig k L W)).getD i 64 = 32 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    rw [hw, det_args, det_args] at this
    clear hw
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    all_goals first
      | (simp only [List.getD_cons_zero, List.getD_cons_succ, av_setWidth] at this; exact this)
      | omega_using [hi]
  have hdet : stackArgs (detSig k L W) σ₁ = stackArgs (detSig k L W) σ₂ := by
    rw [det_args, det_args]
    simp only [av, hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
      hA 5 (by decide), hA 6 (by decide)]
  have F₁ := site_facts h₁ (by omega_using [])
  have F₂ := site_facts h₂ (by omega_using [])
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => a = allocFrame 44 σ₁ ∧ b = allocFrame 44 σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  -- The arguments.
  refine RelCT.seq (R := fun a b => a = fixSt (cpSt σ₁) ∧ b = fixSt (cpSt σ₂))
    (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, F₁.1, by rw [F₂.1, hfb], rfl, rfl⟩
  -- The table's address.
  refine RelCT.seq (R := fun a b => a = symSt (fixSt (cpSt σ₁)) ∧ b = symSt (fixSt (cpSt σ₂)))
    (fun a b t₁ t₂ a' b' hab e₁ e₂ => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨rfl, rfl⟩ := Exec.det e₁ F₁.2.1
    obtain ⟨rfl, rfl⟩ := Exec.det e₂ F₂.2.1
    exact ⟨by rw [hfb], rfl, rfl⟩
  -- `rnd`.
  refine RelCT.seq (R := fun a b => a = siteSt σ₁ ∧ b = siteSt σ₂) (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, F₁.2.2.1, by rw [F₂.2.2.1, hfb], rfl, rfl⟩
  -- The call.
  refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨c₁, w₁⟩ := site_covers h₁
  obtain ⟨c₂, w₂⟩ := site_covers h₂
  refine ⟨_, _, _, _, narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₁,
    narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₂, ?_, c₁, w₁, c₂, w₂, by rw [F₁.2.2.2.1, F₂.2.2.2.1, hfb]⟩
  refine (pubL_stack (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩
  · show (entrySt σ₁).gpr .esp = (entrySt σ₂).gpr .esp
    rw [entry_esp h₁, entry_esp h₂, hfb]
  · show Curry.apply _ leak8 (stackArgs (hedSig k L W) (narrowD k L W σ₁)) (entrySt σ₁).mem =
      Curry.apply _ leak8 (stackArgs (hedSig k L W) (narrowD k L W σ₂)) (entrySt σ₂).mem
    rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂,
      hleak _ _ _ _ (stackArgs_length _ _) (entry_agree h₁) (entry_zero h₁),
      hleak _ _ _ _ (stackArgs_length _ _) (entry_agree h₂) (entry_zero h₂)]
    exact hlk
  · show ((stackArgs (hedSig k L W) (narrowD k L W σ₁)).getD i 0).setWidth _ =
      ((stackArgs (hedSig k L W) (narrowD k L W σ₂)).getD i 0).setWidth _
    rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂, hdet, hz]

/-- Code verified against the hedged contract `hedSig`'s is verified, called
by `wrap`, against the deterministic contract `detSig`'s under the calling
convention with the table of zero bytes, with 48 more bytes of stack, if the
hedged precondition, postcondition and leak of the deterministic arguments
with the table's address inserted as `rnd`, in memory that agrees with the
caller's on the deterministic buffers and holds zeros at `rnd`, give the
deterministic ones, and the deterministic postcondition reads the memory on
return only within the buffers (`hpostOut`). -/
theorem verified {name : String} {c : Prog isa}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)))
    (hc : NoSp c) (hd : stackUse c ≤ stack)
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
    (hsat : ∃ s, (detC k L W pre post (stack + 48) (some leak7)).pre s) :
    Verified target (wrap name c) (detC k L W pre post (stack + 48) (some leak7)) :=
  ⟨fun _ hs => wrap_wp h hc hd hpre hpost hpostOut hs, wrap_ct h hpre hleak, hsat⟩

end

end VG.Proof.MlDsa.X86.Det
