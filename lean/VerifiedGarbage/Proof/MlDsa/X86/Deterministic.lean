module

-- separate module: the slot shuffle's proof for any code verified against the hedged contract, which the scrub theorems instantiate

public import VerifiedGarbage.Impl.MlDsa.X86.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Inline
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA on x86 (32-bit), deterministic message signing: the arguments of the hedged code

`.seq (.block fix) c` (`Impl/MlDsa/X86/Deterministic.lean`), in the frame
of `withStackScratch`, runs `c` with the arguments of the hedged signature
(`Det.hedSig`): the deterministic one's (`Det.detSig`), with the address of
the frame's buffer of 32 bytes, zeroed, inserted as `rnd`. It meets the
contract of the deterministic signature with that buffer
(`Sig.scratchContract`) if `c` meets the hedged one (`verified`), whose
precondition, postcondition and leak are the deterministic one's of the same
arguments and memory there: `fix` writes only the argument slots and the
buffer, which `c` reads only as `rnd`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Det

open VG VG.X86 VG.Proof.MlDsa.Det
open VG.Impl.MlDsa.X86.Deterministic (fix)

/-! ## `fix` -/

/-- The memory after `fix` from `u`. -/
def fixMem (u : State) : Mem :=
  let E := u.gpr .esp
  let z := u.mem.readW (addr E 32) 32
  let m₁ := u.mem.writeW (addr E 32) (u.mem.readW (addr E 28) 32)
  let m₂ := m₁.writeW (addr E 28) (m₁.readW (addr E 24) 32)
  let m₃ := m₂.writeW (addr E 24) z
  ((((((((m₃.writeW (addr z 0) (0 : BitVec 32)).writeW (addr z 4) (0 : BitVec 32)).writeW
    (addr z 8) (0 : BitVec 32)).writeW (addr z 12) (0 : BitVec 32)).writeW (addr z 16) (0 : BitVec 32)).writeW
    (addr z 20) (0 : BitVec 32)).writeW (addr z 24) (0 : BitVec 32)).writeW (addr z 28) (0 : BitVec 32))

/-- The addresses `fix` accesses. -/
def fixTrace (u : State) : List Leak :=
  let E := u.gpr .esp
  let z := u.mem.readW (addr E 32) 32
  [.addr (addr E 32), .addr (addr E 28), .addr (addr E 32), .addr (addr E 24), .addr (addr E 28),
    .addr (addr E 24), .addr (addr z 0), .addr (addr z 4), .addr (addr z 8), .addr (addr z 12),
    .addr (addr z 16), .addr (addr z 20), .addr (addr z 24), .addr (addr z 28)]

/-- What `fix` does, where its accesses are permitted. -/
theorem fix_exists (u : State)
    (hr : ∀ d ∈ [24, 28, 32], InRegions (u.rd ++ u.wr) (addr (u.gpr .esp) d) 4)
    (hw : ∀ d ∈ [24, 28, 32], InRegions u.wr (addr (u.gpr .esp) d) 4)
    (hz : ∀ d ∈ [0, 4, 8, 12, 16, 20, 24, 28],
      InRegions u.wr (addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d) 4) :
    ∃ S, execBlock isa fix u = some (S, fixTrace u) ∧
      S.gpr .eax = u.mem.readW (addr (u.gpr .esp) 32) 32 ∧
      (∀ q, q ≠ .eax → q ≠ .ecx → S.gpr q = u.gpr q) ∧
      S.rd = u.rd ∧ S.wr = u.wr ∧ S.mem = fixMem u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hw hz
  obtain ⟨r24, r28, r32⟩ := hr
  obtain ⟨w24, w28, w32⟩ := hw
  obtain ⟨z0, z4, z8, z12, z16, z20, z24, z28⟩ := hz
  simp only [fix, execBlock, isa, reduceExec, readSrc, State.load32, State.store32, ea_mk, r32,
    ite_true, Option.map_some, addrs, srcAddrs]
  simp [State.setReg, r24, r28, w24, w28, w32, z0, z4, z8, z12, z16, z20, z24, z28, fixMem, fixTrace]
  intro q h1 h2
  simp [h1, h2]

/-- The state after `fix` from `u`. -/
def fixSt (u : State) : State := ((execBlock isa fix u).map Prod.fst).getD u

theorem fix_run {u : State}
    (hr : ∀ d ∈ [24, 28, 32], InRegions (u.rd ++ u.wr) (addr (u.gpr .esp) d) 4)
    (hw : ∀ d ∈ [24, 28, 32], InRegions u.wr (addr (u.gpr .esp) d) 4)
    (hz : ∀ d ∈ [0, 4, 8, 12, 16, 20, 24, 28],
      InRegions u.wr (addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d) 4) :
    execBlock isa fix u = some (fixSt u, fixTrace u) ∧
      (∀ q, q ≠ .eax → q ≠ .ecx → (fixSt u).gpr q = u.gpr q) ∧
      (fixSt u).rd = u.rd ∧ (fixSt u).wr = u.wr ∧ (fixSt u).mem = fixMem u := by
  obtain ⟨S, h, -, hg, hrd, hwr, hm⟩ := fix_exists u hr hw hz
  have e : fixSt u = S := by rw [fixSt, h]; rfl
  rw [e]
  exact ⟨h, hg, hrd, hwr, hm⟩

theorem writeW_zero32 (m : Mem) (a x : Addr) :
    m.writeW a (0 : BitVec 32) x = if (x - a).toNat < 4 then 0 else m x := by
  simp only [Mem.writeW, Mem.write]
  split <;> simp

/-- `fixMem` writes only the slots from `esp + 24` and the 32 bytes at `z`. -/
theorem fixMem_frame (u : State) (hE : (u.gpr .esp).toNat + 36 ≤ 2 ^ 32)
    (hZ : (u.mem.readW (addr (u.gpr .esp) 32) 32).toNat + 32 ≤ 2 ^ 32) :
    Frame [⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩,
      ⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩] u.mem (fixMem u) := by
  have hA : ∀ d, d ≤ 32 → addr (u.gpr .esp) d = (u.gpr .esp).setWidth 64 + BitVec.ofNat 64 d :=
    fun d hd => addr_eq (by omega_using [hE, hd])
  have hB : ∀ d, d ≤ 28 → addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d =
      (u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64 + BitVec.ofNat 64 d :=
    fun d hd => addr_eq (by omega_using [hZ, hd])
  have c1 : ∀ d, 24 ≤ d → d + 4 ≤ 36 →
      (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩ : Region).Contains
        (addr (u.gpr .esp) d) (32 / 8) := fun d h₁ h₂ => by
    rw [hA d (by omega_using [h₂])]
    exact Offset.contains _ h₁ (by omega_using [h₂]) (by decide)
  have c2 : ∀ d, d + 4 ≤ 32 →
      (⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩ : Region).Contains
        (addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d) (32 / 8) := fun d h => by
    rw [hB d (by omega_using [h])]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  have m1 := List.mem_cons_self (a := (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩ : Region))
    (l := [⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩])
  have m2 : (⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩ : Region) ∈
      [⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩,
        ⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  simp only [fixMem]
  refine Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW
    (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.refl _ _) m1 _ (c1 32 (by decide) (by decide)))
    m1 _ (c1 28 (by decide) (by decide))) m1 _ (c1 24 (by decide) (by decide)))
    m2 _ (c2 0 (by decide))) m2 _ (c2 4 (by decide))) m2 _ (c2 8 (by decide))) m2 _ (c2 12 (by decide)))
    m2 _ (c2 16 (by decide))) m2 _ (c2 20 (by decide))) m2 _ (c2 24 (by decide))) m2 _ (c2 28 (by decide))

/-- A byte at offset `i < 32` from `Z`, after a zero word written at offset `d ≤ 28`. -/
theorem peel (m : Mem) (Z : Addr) (d : Nat) {i : Nat} (hi : i < 32) (hd : d ≤ 28 := by decide) :
    m.writeW (Z + BitVec.ofNat 64 d) (0 : BitVec 32) (Z + BitVec.ofNat 64 i) =
      if d ≤ i ∧ i < d + 4 then 0 else m (Z + BitVec.ofNat 64 i) := by
  rw [writeW_zero32, Offset.sub_toNat' _ (by omega_using [hd]) (by omega_using [hi])]
  by_cases h : d ≤ i
  · simp only [h, ↓reduceIte, true_and]
    by_cases h' : i < d + 4
    · simp only [show i - d < 4 by omega, h', ↓reduceIte]
    · simp only [show ¬ i - d < 4 by omega, h', ↓reduceIte]
  · simp only [h, ↓reduceIte, false_and]
    simp only [show ¬ 2 ^ 64 + i - d < 4 by omega, ↓reduceIte]

/-- The 32 bytes at `z` are zero after `fix`. -/
theorem fixMem_zero (u : State) (hZ : (u.mem.readW (addr (u.gpr .esp) 32) 32).toNat + 32 ≤ 2 ^ 32) {i : Nat}
    (hi : i < 32) :
    fixMem u ((u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64 + BitVec.ofNat 64 i) = 0 := by
  have hB : ∀ d, d ≤ 28 → addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d =
      (u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64 + BitVec.ofNat 64 d :=
    fun d hd => addr_eq (by omega_using [hZ, hd])
  simp only [fixMem]
  rw [hB 28 (by decide), hB 24 (by decide), hB 20 (by decide), hB 16 (by decide), hB 12 (by decide),
    hB 8 (by decide), hB 4 (by decide), hB 0 (by decide), peel _ _ 28 hi, peel _ _ 24 hi, peel _ _ 20 hi,
    peel _ _ 16 hi, peel _ _ 12 hi, peel _ _ 8 hi, peel _ _ 4 hi, peel _ _ 0 hi]
  repeat' split
  all_goals first | rfl | omega

/-- The memory after `fix`'s moves, before it zeroes the buffer. -/
def slotMem (u : State) : Mem :=
  let E := u.gpr .esp
  let m₁ := u.mem.writeW (addr E 32) (u.mem.readW (addr E 28) 32)
  let m₂ := m₁.writeW (addr E 28) (m₁.readW (addr E 24) 32)
  m₂.writeW (addr E 24) (u.mem.readW (addr E 32) 32)

/-- `m` with the 32 bytes at `z` zeroed, a word at a time. -/
def zeroW (m : Mem) (z : BitVec 32) : Mem :=
  ((((((((m.writeW (addr z 0) (0 : BitVec 32)).writeW (addr z 4) (0 : BitVec 32)).writeW
    (addr z 8) (0 : BitVec 32)).writeW (addr z 12) (0 : BitVec 32)).writeW (addr z 16) (0 : BitVec 32)).writeW
    (addr z 20) (0 : BitVec 32)).writeW (addr z 24) (0 : BitVec 32)).writeW (addr z 28) (0 : BitVec 32))

theorem fixMem_eq (u : State) : fixMem u = zeroW (slotMem u) (u.mem.readW (addr (u.gpr .esp) 32) 32) := rfl

theorem zeroW_frame (m : Mem) {z : BitVec 32} (hZ : z.toNat + 32 ≤ 2 ^ 32) :
    Frame [⟨z.setWidth 64, 32⟩] m (zeroW m z) := by
  have c : ∀ d, d + 4 ≤ 32 → (⟨z.setWidth 64, 32⟩ : Region).Contains (addr z d) (32 / 8) := fun d h => by
    rw [addr_eq (by omega_using [hZ, h])]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  have m2 := List.mem_singleton_self (⟨z.setWidth 64, 32⟩ : Region)
  exact Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW
    (Frame.writeW (Frame.refl _ _) m2 _ (c 0 (by decide))) m2 _ (c 4 (by decide))) m2 _ (c 8 (by decide)))
    m2 _ (c 12 (by decide))) m2 _ (c 16 (by decide))) m2 _ (c 20 (by decide))) m2 _ (c 24 (by decide)))
    m2 _ (c 28 (by decide))

section
variable {u : State} (hE : (u.gpr .esp).toNat + 36 ≤ 2 ^ 32)
include hE

theorem slotAddr {d : Nat} (hd : d ≤ 32) : addr (u.gpr .esp) d = (u.gpr .esp).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by omega_using [hE, hd])

/-- The slots below slot 5 are as they were after the moves. -/
theorem slotMem_low {j : Nat} (hj : j < 5) :
    (slotMem u).readW (addr (u.gpr .esp) (4 + 4 * j)) 32 = u.mem.readW (addr (u.gpr .esp) (4 + 4 * j)) 32 := by
  simp only [slotMem]
  rw [slotAddr hE (d := 4 + 4 * j) (by omega_using [hj]), slotAddr hE (d := 24) (by decide), slotAddr hE (d := 28) (by decide),
    slotAddr hE (d := 32) (by decide)]
  rw [Mem.readW_writeW_sep (Offset.sep _ (d := 4 + 4 * j) (n := 4) (e := 24) (k := 4) (.inl (by omega_using [hj]))
      (by omega_using [hj]) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep _ (d := 4 + 4 * j) (n := 4) (e := 28) (k := 4) (.inl (by omega_using [hj]))
      (by omega_using [hj]) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep _ (d := 4 + 4 * j) (n := 4) (e := 32) (k := 4) (.inl (by omega_using [hj]))
      (by omega_using [hj]) (by decide)) (by decide)]

omit hE in
theorem slotMem_24 : (slotMem u).readW (addr (u.gpr .esp) 24) 32 = u.mem.readW (addr (u.gpr .esp) 32) 32 := by
  simp only [slotMem]
  rw [Mem.readW_writeW_self32]

theorem slotMem_28 : (slotMem u).readW (addr (u.gpr .esp) 28) 32 = u.mem.readW (addr (u.gpr .esp) 24) 32 := by
  simp only [slotMem]
  rw [slotAddr hE (d := 24) (by decide), slotAddr hE (d := 28) (by decide), slotAddr hE (d := 32) (by decide)]
  rw [Mem.readW_writeW_sep (Offset.sep _ (d := 28) (n := 4) (e := 24) (k := 4) (.inr (by decide)) (by decide)
      (by decide)) (by decide),
    Mem.readW_writeW_self32,
    Mem.readW_writeW_sep (Offset.sep _ (d := 24) (n := 4) (e := 32) (k := 4) (.inl (by decide)) (by decide)
      (by decide)) (by decide)]

theorem slotMem_32 : (slotMem u).readW (addr (u.gpr .esp) 32) 32 = u.mem.readW (addr (u.gpr .esp) 28) 32 := by
  simp only [slotMem]
  rw [slotAddr hE (d := 24) (by decide), slotAddr hE (d := 28) (by decide), slotAddr hE (d := 32) (by decide)]
  rw [Mem.readW_writeW_sep (Offset.sep _ (d := 32) (n := 4) (e := 24) (k := 4) (.inr (by decide)) (by decide)
      (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep _ (d := 32) (n := 4) (e := 28) (k := 4) (.inr (by decide)) (by decide)
      (by decide)) (by decide),
    Mem.readW_writeW_self32]

/-- `slotMem` writes only the slots from `esp + 24`. -/
theorem slotMem_frame : Frame [⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩] u.mem (slotMem u) := by
  have c1 : ∀ d, 24 ≤ d → d + 4 ≤ 36 →
      (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩ : Region).Contains
        (addr (u.gpr .esp) d) (32 / 8) := fun d h₁ h₂ => by
    rw [slotAddr hE (by omega_using [h₂])]
    exact Offset.contains _ h₁ (by omega_using [h₂]) (by decide)
  have m1 := List.mem_singleton_self (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩ : Region)
  exact Frame.writeW (Frame.writeW (Frame.writeW (Frame.refl _ _) m1 _ (c1 32 (by decide) (by decide)))
    m1 _ (c1 28 (by decide) (by decide))) m1 _ (c1 24 (by decide) (by decide))

end

/-! ## The signatures -/

/-- The deterministic signature with the frame's buffer as its last argument. -/
abbrev scrSig (k L W : Nat) : Sig := (detSig k L W).withScratch "z" .u8 32

/-- Argument slot `i` of `u`, as a word of the contract. -/
abbrev av (u : State) (i : Nat) : BitVec 64 := (arg u i).setWidth 64

theorem det_slots (k L W : Nat) : slots (detSig k L W) = 7 := rfl
theorem hed_slots (k L W : Nat) : slots (hedSig k L W) = 8 := rfl
theorem scr_slots (k L W : Nat) : slots (scrSig k L W) = 8 := rfl
theorem det_hl (k L W : Nat) : Sig.noLists (detSig k L W).params = true := rfl
theorem hed_hl (k L W : Nat) : Sig.noLists (hedSig k L W).params = true := rfl
theorem scr_hl (k L W : Nat) : Sig.noLists (scrSig k L W).params = true := rfl

theorem det_args (k L W : Nat) (u : State) :
    stackArgs (detSig k L W) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6] := rfl

theorem scr_args (k L W : Nat) (u : State) :
    stackArgs (scrSig k L W) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6, av u 7] := rfl

theorem hed_args (k L W : Nat) (u : State) :
    stackArgs (hedSig k L W) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6, av u 7] := rfl

theorem scr_all (k L W : Nat) (u : State) :
    allRegions (scrSig k L W) true u =
      [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, L * Elem.size .u8⟩, true),
        (⟨av u 6, W * Elem.size .u64⟩, true), (⟨av u 7, 32 * Elem.size .u8⟩, true),
        (⟨argAddr u 0, 4 * 8⟩, true)] := rfl

theorem hed_all (k L W : Nat) (u : State) :
    allRegions (hedSig k L W) true u =
      [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, 32 * Elem.size .u8⟩, false),
        (⟨av u 6, L * Elem.size .u8⟩, true), (⟨av u 7, W * Elem.size .u64⟩, true),
        (⟨argAddr u 0, 4 * 8⟩, true)] := rfl

theorem hed_bufs (k L W : Nat) (u : State) :
    Sig.bufs (hedSig k L W).params (stackArgs (hedSig k L W) u) =
      [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, 32 * Elem.size .u8⟩, false),
        (⟨av u 6, L * Elem.size .u8⟩, true), (⟨av u 7, W * Elem.size .u64⟩, true)] := rfl

theorem scr_bufs (k L W : Nat) (u : State) :
    Sig.bufs (scrSig k L W).params (stackArgs (scrSig k L W) u) =
      [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, L * Elem.size .u8⟩, true),
        (⟨av u 6, W * Elem.size .u64⟩, true), (⟨av u 7, 32 * Elem.size .u8⟩, true)] := rfl

/-! ## From the contract with the buffer -/

section
variable {k L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

theorem arg7 (u : State) : arg u 7 = u.mem.readW (addr (u.gpr .esp) 32) 32 := rfl

/-- The precondition of the contract with the buffer, spelled out. -/
theorem scr_pre {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    (st ≤ (u.gpr .esp).toNat ∧ (u.gpr .esp).toNat + 4 + 4 * 8 ≤ 2 ^ 32) ∧
      u.rd = [⟨av u 0, k * Elem.size .u8⟩, ⟨av u 1, (av u 2).toNat * Elem.size .u8⟩,
        ⟨av u 3, (av u 4).toNat * Elem.size .u8⟩] ∧
      u.wr = [⟨av u 5, L * Elem.size .u8⟩, ⟨av u 6, W * Elem.size .u64⟩, ⟨av u 7, 32 * Elem.size .u8⟩,
        ⟨argAddr u 0, 4 * 8⟩] ∧
      (allRegions (scrSig k L W) true u).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨(u.gpr .esp).setWidth 64, 4⟩ :: stackBelow ((u.gpr .esp).setWidth 64) st : List Region),
        ∀ a ∈ allRegions (scrSig k L W) true u, r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (scrSig k L W).params (stackArgs (scrSig k L W) u), a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (stackArgs (detSig k L W) u) u.mem := by
  obtain ⟨hst, hrd, hwr, hpw, hres, hb, hp⟩ := (pre_stack (scr_hl k L W)).mp hu
  refine ⟨hst, hrd.trans (by rw [scr_all]; rfl), hwr.trans (by rw [scr_all]; rfl), hpw, hres, hb, ?_⟩
  rw [scr_args] at hp
  have e := Curry.apply_withScratch abi.ptrBits "z" .u8 32 (detSig k L W).params pre
    (stackArgs (detSig k L W) u) (av u 7) rfl
  rw [show stackArgs (detSig k L W) u ++ [av u 7] =
    [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6, av u 7] from rfl] at e
  exact (congrFun e u.mem).mp hp

/-- What `fix` needs and gives, from the precondition of the contract with the buffer. -/
theorem scr_fix {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    (u.gpr .esp).toNat + 36 ≤ 2 ^ 32 ∧ (arg u 7).toNat + 32 ≤ 2 ^ 32 ∧
      (⟨av u 7, 32⟩ : Region).Disjoint ⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4, 32⟩ ∧
      execBlock isa fix u = some (fixSt u, fixTrace u) ∧
      (∀ q, q ≠ .eax → q ≠ .ecx → (fixSt u).gpr q = u.gpr q) ∧
      (fixSt u).rd = u.rd ∧ (fixSt u).wr = u.wr ∧ (fixSt u).mem = fixMem u := by
  obtain ⟨⟨-, hfit⟩, -, hwr, hpw, -, hb, -⟩ := scr_pre hu
  have hE : (u.gpr .esp).toNat + 36 ≤ 2 ^ 32 := by omega_using [hfit]
  have hZ' := hb (⟨av u 7, 32 * Elem.size .u8⟩, true) (by rw [scr_bufs]; simp)
  have hZ : (arg u 7).toNat + 32 ≤ 2 ^ 32 := by
    simp only [av, BitVec.toNat_setWidth, Elem.size, Nat.mul_one] at hZ'
    rwa [Nat.mod_eq_of_lt (by have := (arg u 7).isLt; omega_using [this])] at hZ'
  have hA0 : argAddr u 0 = (u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4 := slotAddr hE (d := 4) (by decide)
  rw [scr_all] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.or_true, Bool.true_or, forall_const] at hpw
  have hdis : (⟨av u 7, 32⟩ : Region).Disjoint ⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4, 32⟩ := by
    have := hpw.2.2.2.2.2.1
    rw [hA0] at this
    simpa [Elem.size] using this
  have hRw : (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4, 32⟩ : Region) ∈ u.wr := by
    rw [hwr, hA0]; simp
  have hZw : (⟨av u 7, 32⟩ : Region) ∈ u.wr := by
    rw [hwr]; simp [Elem.size]
  have cR : ∀ d, 4 ≤ d → d + 4 ≤ 36 →
      (⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4, 32⟩ : Region).Contains (addr (u.gpr .esp) d) 4 :=
    fun d h₁ h₂ => by
      rw [slotAddr hE (by omega_using [h₂])]
      exact Offset.contains _ h₁ (by omega_using [h₂]) (by decide)
  have cZ : ∀ d, d + 4 ≤ 32 → (⟨av u 7, 32⟩ : Region).Contains (addr (u.mem.readW (addr (u.gpr .esp) 32) 32) d) 4 :=
    fun d h => by
      rw [← arg7, addr_eq (by omega_using [hZ, h])]
      exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  obtain ⟨hrun, hg, hrd', hwr', hm⟩ := fix_run (u := u)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact ⟨_, List.mem_append_right _ hRw, cR _ (by decide) (by decide)⟩)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact ⟨_, hRw, cR _ (by decide) (by decide)⟩)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, hZw, cZ _ (by decide)⟩)
  exact ⟨hE, hZ, hdis, hrun, hg, hrd', hwr', hm⟩

/-- The pairwise disjointness of the contract with the buffer, spelled out:
each read-only buffer apart from the writable ones, and those apart. -/
theorem scr_disj {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    let A0 : Region := ⟨av u 0, k * Elem.size .u8⟩
    let A1 : Region := ⟨av u 1, (av u 2).toNat * Elem.size .u8⟩
    let A3 : Region := ⟨av u 3, (av u 4).toNat * Elem.size .u8⟩
    let S : Region := ⟨av u 5, L * Elem.size .u8⟩
    let C : Region := ⟨av u 6, W * Elem.size .u64⟩
    let Z : Region := ⟨av u 7, 32 * Elem.size .u8⟩
    let R : Region := ⟨argAddr u 0, 4 * 8⟩
    (A0.Disjoint S ∧ A0.Disjoint C ∧ A0.Disjoint Z ∧ A0.Disjoint R) ∧
      (A1.Disjoint S ∧ A1.Disjoint C ∧ A1.Disjoint Z ∧ A1.Disjoint R) ∧
      (A3.Disjoint S ∧ A3.Disjoint C ∧ A3.Disjoint Z ∧ A3.Disjoint R) ∧
      (S.Disjoint C ∧ S.Disjoint Z ∧ S.Disjoint R) ∧ (C.Disjoint Z ∧ C.Disjoint R) ∧ Z.Disjoint R := by
  obtain ⟨-, -, -, hpw, -, -, -⟩ := scr_pre hu
  rw [scr_all] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
    false_implies, true_and, forall_const, implies_true] at hpw
  exact hpw

/-- After `fix`, the slots hold the hedged function's arguments. -/
theorem fix_args {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    stackArgs (hedSig k L W) (fixSt u) = ins (stackArgs (detSig k L W) u) (av u 7) := by
  obtain ⟨hE, hZ, hdis, -, hg, -, -, hm⟩ := scr_fix hu
  have hesp : (fixSt u).gpr .esp = u.gpr .esp := hg _ (by decide) (by decide)
  have r : ∀ i, i < 8 → arg (fixSt u) i = (slotMem u).readW (addr (u.gpr .esp) (4 + 4 * i)) 32 := by
    intro i hi
    show (fixSt u).mem.readW (addr ((fixSt u).gpr .esp) (4 + 4 * i)) 32 = _
    rw [hesp, hm, fixMem_eq]
    refine (zeroW_frame _ hZ).readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    rw [slotAddr hE (by omega_using [hi])]
    exact (hdis.sub_right (Offset.sub _ (d := 4 + 4 * i) (n := 32 / 8) (e := 4) (k := 32) (by omega_using [])
      (by omega_using [hi]))).symm
  have e0 := (r 0 (by decide)).trans (slotMem_low hE (j := 0) (by decide))
  have e1 := (r 1 (by decide)).trans (slotMem_low hE (j := 1) (by decide))
  have e2 := (r 2 (by decide)).trans (slotMem_low hE (j := 2) (by decide))
  have e3 := (r 3 (by decide)).trans (slotMem_low hE (j := 3) (by decide))
  have e4 := (r 4 (by decide)).trans (slotMem_low hE (j := 4) (by decide))
  have e5 : arg (fixSt u) 5 = arg u 7 := (r 5 (by decide)).trans (slotMem_24 (u := u))
  have e6 : arg (fixSt u) 6 = arg u 5 := (r 6 (by decide)).trans (slotMem_28 hE)
  have e7 : arg (fixSt u) 7 = arg u 6 := (r 7 (by decide)).trans (slotMem_32 hE)
  rw [hed_args, det_args]
  simp only [av, e0, e1, e2, e3, e4, e5, e6, e7]
  rfl

/-- After `fix`, the buffer holds 32 zero bytes. -/
theorem fix_zero {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    ∀ i < 32, (fixSt u).mem (av u 7 + BitVec.ofNat 64 i) = 0 := by
  obtain ⟨-, hZ, -, -, -, -, -, hm⟩ := scr_fix hu
  intro i hi
  rw [hm]
  exact fixMem_zero u hZ hi

/-- `fix` leaves the deterministic function's buffers as they were. -/
theorem fix_agree {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (stackArgs (detSig k L W) u), ∀ a, b.1.Contains a 1 →
      u.mem a = (fixSt u).mem a := by
  obtain ⟨hE, hZ, -, -, -, -, -, hm⟩ := scr_fix hu
  obtain ⟨⟨-, -, a0Z, a0R⟩, ⟨-, -, a1Z, a1R⟩, ⟨-, -, a3Z, a3R⟩, ⟨-, sZ, sR⟩, ⟨cZ, cR⟩, -⟩ := scr_disj hu
  have hA0 : argAddr u 0 = (u.gpr .esp).setWidth 64 + BitVec.ofNat 64 4 := slotAddr hE (d := 4) (by decide)
  have hsub : Region.Sub ⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 24, 12⟩ ⟨argAddr u 0, 4 * 8⟩ := by
    rw [hA0]; exact Offset.sub _ (by decide) (by decide)
  have hZr : (⟨(u.mem.readW (addr (u.gpr .esp) 32) 32).setWidth 64, 32⟩ : Region) = ⟨av u 7, 32 * Elem.size .u8⟩ :=
    rfl
  have key : ∀ B : Region, B.Disjoint ⟨av u 7, 32 * Elem.size .u8⟩ → B.Disjoint ⟨argAddr u 0, 4 * 8⟩ →
      ∀ a, B.Contains a 1 → u.mem a = (fixSt u).mem a := fun B hz hr a ha => by
    rw [hm]
    refine (fixMem_frame u hE hZ a fun r hr hc => ?_).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hr.sub_right hsub) a ha hc
    · rw [hZr] at hc; exact hz a ha hc
  intro b hb
  rw [det_args] at hb
  simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact key _ a0Z a0R
  · exact key _ a1Z a1R
  · exact key _ a3Z a3R
  · exact key _ sZ sR
  · exact key _ cZ cR

/-- The hedged code's state: after `fix`, with the permissions of its
contract, where the buffer is `rnd`, read only. -/
def narrowX (k L W : Nat) (u : State) : State :=
  (fixSt u).withRegions
    [⟨av u 0, k * Elem.size .u8⟩, ⟨av u 1, (av u 2).toNat * Elem.size .u8⟩,
      ⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, ⟨av u 7, 32 * Elem.size .u8⟩]
    [⟨av u 5, L * Elem.size .u8⟩, ⟨av u 6, W * Elem.size .u64⟩, ⟨argAddr u 0, 4 * 8⟩]

theorem narrowX_gpr (u : State) : (narrowX k L W u).gpr = (fixSt u).gpr := rfl
theorem narrowX_mem (u : State) : (narrowX k L W u).mem = (fixSt u).mem := rfl

theorem narrowX_args {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    stackArgs (hedSig k L W) (narrowX k L W u) = ins (stackArgs (detSig k L W) u) (av u 7) :=
  fix_args hu

/-- The hedged contract's regions in `narrowX`. -/
theorem narrowX_all {u : State}
    (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    (narrowX k L W u).gpr .esp = u.gpr .esp ∧
      allRegions (hedSig k L W) true (narrowX k L W u) =
        [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
          (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 7, 32 * Elem.size .u8⟩, false),
          (⟨av u 5, L * Elem.size .u8⟩, true), (⟨av u 6, W * Elem.size .u64⟩, true),
          (⟨argAddr u 0, 4 * 8⟩, true)] ∧
      Sig.bufs (hedSig k L W).params (stackArgs (hedSig k L W) (narrowX k L W u)) =
        [(⟨av u 0, k * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
          (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 7, 32 * Elem.size .u8⟩, false),
          (⟨av u 5, L * Elem.size .u8⟩, true), (⟨av u 6, W * Elem.size .u64⟩, true)] := by
  obtain ⟨-, -, -, -, hg, -, -, -⟩ := scr_fix hu
  have hesp : (narrowX k L W u).gpr .esp = u.gpr .esp := hg _ (by decide) (by decide)
  have hA : argAddr (narrowX k L W u) 0 = argAddr u 0 := by simp only [argAddr, hesp]
  have hl : [av (narrowX k L W u) 0, av (narrowX k L W u) 1, av (narrowX k L W u) 2, av (narrowX k L W u) 3,
      av (narrowX k L W u) 4, av (narrowX k L W u) 5, av (narrowX k L W u) 6, av (narrowX k L W u) 7] =
      [av u 0, av u 1, av u 2, av u 3, av u 4, av u 7, av u 5, av u 6] :=
    (narrowX_args hu).trans rfl
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hl
  refine ⟨hesp, ?_, ?_⟩
  · rw [hed_all, e0, e1, e2, e3, e4, e5, e6, e7, hA]
  · rw [hed_bufs, e0, e1, e2, e3, e4, e5, e6, e7]

/-- The precondition of the contract with the buffer gives the hedged one in
`narrowX`, if the hedged precondition holds of the deterministic arguments
with `rnd` inserted, in memory that agrees on their buffers and holds 32 zero
bytes at `rnd`. -/
theorem narrowX_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    {u : State} (hu : (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st leak).pre u) :
    ((hedSig k L W).contract abi pre8 post8 true st leak8).pre (narrowX k L W u) := by
  obtain ⟨hst, -, -, -, hres, hb, hp⟩ := scr_pre hu
  obtain ⟨⟨a0S, a0C, -, a0R⟩, ⟨a1S, a1C, -, a1R⟩, ⟨a3S, a3C, -, a3R⟩, ⟨sC, sZ, sR⟩, ⟨cZ, cR⟩, zR⟩ := scr_disj hu
  obtain ⟨hesp, hall, hbufs⟩ := narrowX_all hu
  refine (pre_stack (hed_hl k L W)).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hesp]; exact hst
  · rw [hall]; rfl
  · rw [hall]; rfl
  · rw [hall]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
      false_implies, true_and, forall_const, implies_true]
    exact ⟨⟨a0S, a0C, a0R⟩, ⟨a1S, a1C, a1R⟩, ⟨a3S, a3C, a3R⟩, ⟨sZ.symm, cZ.symm, zR⟩, ⟨sC, sR⟩, cR⟩
  · intro r hr a ha
    rw [hesp] at hr
    rw [hall] at ha
    have hd := hres r hr
    rw [scr_all] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd (⟨av u 7, 32 * Elem.size .u8⟩, true) (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
  · intro a ha
    rw [hbufs] at ha
    have hd := hb
    rw [scr_bufs] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd (⟨av u 7, 32 * Elem.size .u8⟩, true) (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
  · rw [narrowX_args hu, narrowX_mem]
    exact hpre _ _ _ _ rfl (fix_agree hu) (fix_zero hu) hp

theorem av_setWidth (u : State) (i : Nat) : (av u i).setWidth 32 = arg u i := by
  simp only [av, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

/-- Code verified against the hedged contract `hedSig`'s is verified, after
`fix`, against the contract of the deterministic one `detSig`'s with the
buffer, if the hedged precondition, postcondition and leak of the
deterministic arguments with the buffer's address inserted as `rnd`, in
memory that agrees with the caller's on the deterministic buffers and holds
zeros at `rnd`, give the deterministic ones. -/
theorem verified {c : Prog isa}
    {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true st (some leak8)))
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
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st (some leak7)).pre s) :
    Verified target (.seq (.block fix) c)
      (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hrun : ∀ u, (Sig.scratchContract abi (detSig k L W) "z" .u8 32 pre post true st (some leak7)).pre u →
      ∃ t s₃, Exec isa c (narrowX k L W u) t s₃ ∧ abiPreserved (narrowX k L W u) s₃ ∧
        ((hedSig k L W).contract abi pre8 post8 true st (some leak8)).post (narrowX k L W u) s₃ ∧
        Exec isa (.seq (.block fix) c) u (fixTrace u ++ t) (s₃.withRegions u.rd u.wr) := by
    intro u hu
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowX_pre (post8 := post8) (leak8 := some leak8) hpre hu)
    obtain ⟨-, -, -, hrun, -, hrd', hwr', -⟩ := scr_fix hu
    obtain ⟨-, hrd, hwr, -, -, -, -⟩ := scr_pre hu
    have hW : Covers (narrowX k L W u).wr u.wr := Covers.of_mem fun r hr => by
      rw [hwr]
      simp only [narrowX, State.withRegions_wr, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
    have hc : Covers ((narrowX k L W u).rd ++ (narrowX k L W u).wr) (u.rd ++ u.wr) := by
      refine Covers.append_left (Covers.of_mem fun r hr => ?_) (Covers.right hW)
      rw [hrd, hwr]
      simp only [narrowX, State.withRegions_rd, List.mem_cons, List.not_mem_nil, or_false, List.mem_append]
        at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
    have he' := Exec.widen he (rd := u.rd) (wr := u.wr) hc hW
    have e₀ : (narrowX k L W u).withRegions u.rd u.wr = fixSt u := by
      rw [narrowX, State.withRegions_withRegions, ← hrd', ← hwr', State.withRegions_self]
    rw [e₀] at he'
    exact ⟨t, s₃, he, ha, hq, Exec.seq (Exec.block hrun) he'⟩
  refine ⟨fun u hu => ?_, fun u₁ u₂ t₁ t₂ u₁' u₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, ha, hq, hex⟩ := hrun u hu
    obtain ⟨hE, hZ, -, -, hg, -, -, hm⟩ := scr_fix hu
    obtain ⟨-, -, -, -, hres, -, -⟩ := scr_pre hu
    have hesp : (narrowX k L W u).gpr .esp = u.gpr .esp := hg _ (by decide) (by decide)
    refine ⟨_, _, hex, ⟨fun r hr => ?_, ?_⟩, ?_⟩
    · have hne : r ≠ .eax ∧ r ≠ .ecx := by revert hr; revert r; decide
      show s₃.gpr r = u.gpr r
      rw [ha.1 r hr, narrowX_gpr, hg r hne.1 hne.2]
    · show s₃.mem.readW ((u.gpr .esp).setWidth 64) 32 = u.mem.readW ((u.gpr .esp).setWidth 64) 32
      have h2 := ha.2
      rw [hesp, narrowX_mem, hm] at h2
      rw [h2]
      refine (fixMem_frame u hE hZ).readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.base_disjoint _ (by decide) (by decide)
      · have := hres _ (List.mem_cons_self ..) (⟨av u 7, 32 * Elem.size .u8⟩, true) (by rw [scr_all]; simp)
        exact this
    · have hq' := (post_stack (sig := hedSig k L W)).mp hq
      rw [narrowX_args hu, narrowX_mem] at hq'
      refine (post_stack (sig := scrSig k L W)).mpr ?_
      have e := Curry.apply_withScratch abi.ptrBits "z" .u8 32 (detSig k L W).params post
        (stackArgs (detSig k L W) u) (av u 7) rfl
      rw [show stackArgs (detSig k L W) u ++ [av u 7] = stackArgs (scrSig k L W) u from rfl] at e
      refine (congrFun (congrFun (congrFun e u.mem) _) _).mpr ?_
      exact hpost _ _ _ _ _ _ rfl (fix_agree hu) (fix_zero hu) hq'
  · obtain ⟨v₁, r₁, f₁, -, -, x₁⟩ := hrun u₁ h₁
    obtain ⟨v₂, r₂, f₂, -, -, x₂⟩ := hrun u₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    obtain ⟨⟨hesp, hlk⟩, hpa⟩ := (pubL_stack (scr_hl k L W)).mp hp
    have hA : ∀ i, i < 8 → arg u₁ i = arg u₂ i := by
      intro i hi
      have := hpa i (by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
        all_goals first | rfl | omega_using [hi])
      have hw : (widths (scrSig k L W)).getD i 64 = 32 := by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
        all_goals first | rfl | omega_using [hi]
      rw [hw, scr_args, scr_args] at this
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, av_setWidth] at this; exact this
    have hdet : stackArgs (detSig k L W) u₁ = stackArgs (detSig k L W) u₂ := by
      rw [det_args, det_args]
      simp only [av, hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
        hA 5 (by decide), hA 6 (by decide)]
    have h7 : av u₁ 7 = av u₂ 7 := by simp only [av, hA 7 (by decide)]
    have hft : fixTrace u₁ = fixTrace u₂ := by
      have h7' : u₁.mem.readW (addr (u₁.gpr .esp) 32) 32 = u₂.mem.readW (addr (u₂.gpr .esp) 32) 32 :=
        hA 7 (by decide)
      simp only [fixTrace]
      rw [h7', hesp]
    rw [hft]
    congr 1
    have hn₁ := narrowX_pre (post8 := post8) (leak8 := some leak8) hpre h₁
    have hn₂ := narrowX_pre (post8 := post8) (leak8 := some leak8) hpre h₂
    refine hct _ _ _ _ _ _ hn₁ hn₂ ((pubL_stack (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩) f₁ f₂
    · rw [(narrowX_all h₁).1, (narrowX_all h₂).1, hesp]
    · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
      rw [narrowX_args h₁, narrowX_args h₂, narrowX_mem, narrowX_mem,
        hleak _ _ _ _ rfl (fix_agree h₁) (fix_zero h₁), hleak _ _ _ _ rfl (fix_agree h₂) (fix_zero h₂)]
      have e₁ := Curry.apply_withScratch abi.ptrBits "z" .u8 32 (detSig k L W).params leak7
        (stackArgs (detSig k L W) u₁) (av u₁ 7) rfl
      have e₂ := Curry.apply_withScratch abi.ptrBits "z" .u8 32 (detSig k L W).params leak7
        (stackArgs (detSig k L W) u₂) (av u₂ 7) rfl
      exact (congrFun e₁ u₁.mem).symm.trans (hlk.trans (congrFun e₂ u₂.mem))
    · rw [narrowX_args h₁, narrowX_args h₂, hdet, h7]

end

end VG.Proof.MlDsa.X86.Det
