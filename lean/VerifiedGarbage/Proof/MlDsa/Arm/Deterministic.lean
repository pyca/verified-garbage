module

-- separate module: the frame's proof for any code verified against the hedged contract, which the scrub theorems instantiate

public import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA on ARMv7, deterministic message signing: the frame of the hedged code

`wrap c` (`Impl/MlDsa/Arm/Deterministic.lean`) runs `c` in a frame of 56
bytes, which `setup` fills with the stack arguments of the hedged signature
(`Det.hedSig`): the deterministic one's (`Det.detSig`), with the address of 32
zero bytes of the frame inserted as `rnd`. It meets the deterministic
contract with 56 more bytes of stack if `c` meets the hedged one (`verified`),
whose precondition, postcondition and leak are the deterministic one's of the
same arguments and memory there.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Det

open VG VG.Arm VG.Proof.MlDsa.Det
open VG.Impl.MlDsa.Arm.Deterministic (setup wrap)
open VG.Arm.FrameStack (addr_sub' sub_toNat')

/-! ## `setup` -/

/-- The memory after `setup`'s copies, from `u`. -/
def slotMem (u : State) : Mem :=
  let F := u.sp
  let m₀ := u.mem.writeW (sa F 48) (u.gpr .lr)
  let m₁ := m₀.writeW (sa F 0) (m₀.readW (sa F 56) 32)
  let m₂ := m₁.writeW (sa F 8) (m₁.readW (sa F 60) 32)
  let m₃ := m₂.writeW (sa F 12) (m₂.readW (sa F 64) 32)
  m₃.writeW (sa F 4) (F + BitVec.ofNat 32 16)

/-- `m` with the 32 bytes at `sp + 16` zeroed, a word at a time. -/
def zeroW (m : Mem) (F : BitVec 32) : Mem :=
  ((((((((m.writeW (sa F 16) (0 : BitVec 32)).writeW (sa F 20) (0 : BitVec 32)).writeW
    (sa F 24) (0 : BitVec 32)).writeW (sa F 28) (0 : BitVec 32)).writeW (sa F 32) (0 : BitVec 32)).writeW
    (sa F 36) (0 : BitVec 32)).writeW (sa F 40) (0 : BitVec 32)).writeW (sa F 44) (0 : BitVec 32))

/-- The addresses `setup` accesses. -/
def setupTrace (F : BitVec 32) : List Leak :=
  [.addr (sa F 48), .addr (sa F 56), .addr (sa F 0), .addr (sa F 60), .addr (sa F 8), .addr (sa F 64),
    .addr (sa F 12), .addr (sa F 4), .addr (sa F 16), .addr (sa F 20), .addr (sa F 24), .addr (sa F 28),
    .addr (sa F 32), .addr (sa F 36), .addr (sa F 40), .addr (sa F 44), .addr (sa F 48)]

/-- What `setup` does, where its accesses are permitted. -/
theorem setup_exists (u : State)
    (hr : ∀ d ∈ [56, 60, 64], InRegions (u.rd ++ u.wr) (sa u.sp d) 4)
    (hw : ∀ d ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48], InRegions u.wr (sa u.sp d) 4) :
    ∃ S, execBlock isa setup u = some (S, setupTrace u.sp) ∧
      S.gpr .lr = (zeroW (slotMem u) u.sp).readW (sa u.sp 48) 32 ∧ S.gpr .r12 = u.sp ∧
      (∀ q, q ≠ .lr → q ≠ .r12 → S.gpr q = u.gpr q) ∧ S.sp = u.sp ∧
      S.rd = u.rd ∧ S.wr = u.wr ∧ S.mem = zeroW (slotMem u) u.sp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hw
  obtain ⟨r56, r60, r64⟩ := hr
  obtain ⟨w0, w4, w8, w12, w16, w20, w24, w28, w32, w36, w40, w44, w48⟩ := hw
  have w0' : InRegions u.wr (State.addr u.sp) 4 := by simpa [sa] using w0
  have rr : InRegions (u.rd ++ u.wr) (State.addr (u.sp + BitVec.ofNat 32 48)) 4 :=
    let ⟨r, hr, hc⟩ := w48; ⟨r, List.mem_append_right _ hr, hc⟩
  have he : encodable (0 : BitVec 32) = true := by decide
  simp only [setup, execBlock, isa, exec, State.load32, State.store32, addrs, Op2.eval, he, ite_true]
  simp [State.setReg, w0', w4, w8, w12, w16, w20, w24, w28, w32, w36, w40, w44, w48, r56, r60, r64, rr,
    slotMem, zeroW, setupTrace, sa]
  intro q h1 h2
  simp [h1, h2]

/-- The state after `setup` from `u`. -/
def setupSt (u : State) : State := ((execBlock isa setup u).map Prod.fst).getD u

theorem setup_run {u : State}
    (hr : ∀ d ∈ [56, 60, 64], InRegions (u.rd ++ u.wr) (sa u.sp d) 4)
    (hw : ∀ d ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48], InRegions u.wr (sa u.sp d) 4) :
    execBlock isa setup u = some (setupSt u, setupTrace u.sp) ∧
      (setupSt u).gpr .lr = (zeroW (slotMem u) u.sp).readW (sa u.sp 48) 32 ∧
      (∀ q, q ≠ .lr → q ≠ .r12 → (setupSt u).gpr q = u.gpr q) ∧ (setupSt u).sp = u.sp ∧
      (setupSt u).rd = u.rd ∧ (setupSt u).wr = u.wr ∧ (setupSt u).mem = zeroW (slotMem u) u.sp := by
  obtain ⟨S, h, hlr, -, hg, hsp, hrd, hwr, hm⟩ := setup_exists u hr hw
  have e : setupSt u = S := by rw [setupSt, h]; rfl
  rw [e]
  exact ⟨h, hlr, hg, hsp, hrd, hwr, hm⟩

/-- A read of a word at offset `b` from `P` after a write of one at offset `a` apart. -/
theorem rdw_sep (P : Addr) (m : Mem) (v : BitVec 32) {a b : Nat} (h : b + 4 ≤ a ∨ a + 4 ≤ b)
    (ha : a < 128) (hb : b < 128) :
    (m.writeW (P + BitVec.ofNat 64 a) v).readW (P + BitVec.ofNat 64 b) 32 = m.readW (P + BitVec.ofNat 64 b) 32 :=
  Mem.readW_writeW_sep (Offset.sep P (d := b) (n := 4) (e := a) (k := 4) h (by omega) (by omega)) (by decide)

theorem writeW_zero32 (m : Mem) (a x : Addr) :
    m.writeW a (0 : BitVec 32) x = if (x - a).toNat < 4 then 0 else m x := by
  simp only [Mem.writeW, Mem.write]
  split <;> simp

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

theorem peel0 (m : Mem) (Z : Addr) {i : Nat} (hi : i < 32) :
    m.writeW Z (0 : BitVec 32) (Z + BitVec.ofNat 64 i) = if i < 4 then 0 else m (Z + BitVec.ofNat 64 i) := by
  have := peel m Z 0 hi
  simp only [BitVec.add_zero, Nat.zero_le, true_and, Nat.zero_add] at this
  exact this

section
variable {F : BitVec 32} (hF : F.toNat + 68 ≤ 2 ^ 32)
include hF

theorem saP {d : Nat} (hd : d ≤ 64) : sa F d = State.addr F + BitVec.ofNat 64 d := sa_eq (by omega_using [hF, hd])

/-- `zeroW` writes only the 32 bytes at `sp + 16`. -/
theorem zeroW_frame (m : Mem) : Frame [⟨sa F 16, 32⟩] m (zeroW m F) := by
  have c : ∀ d, 16 ≤ d → d + 4 ≤ 48 → (⟨sa F 16, 32⟩ : Region).Contains (sa F d) (32 / 8) := fun d h₁ h₂ => by
    rw [saP hF (d := 16) (by decide), saP hF (by omega_using [h₂])]
    exact Offset.contains _ h₁ (by omega_using [h₂]) (by decide)
  have m2 := List.mem_singleton_self (⟨sa F 16, 32⟩ : Region)
  exact Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW
    (Frame.writeW (Frame.refl _ _) m2 _ (c 16 (by decide) (by decide))) m2 _ (c 20 (by decide) (by decide)))
    m2 _ (c 24 (by decide) (by decide))) m2 _ (c 28 (by decide) (by decide))) m2 _ (c 32 (by decide) (by decide)))
    m2 _ (c 36 (by decide) (by decide))) m2 _ (c 40 (by decide) (by decide))) m2 _ (c 44 (by decide) (by decide))

/-- The 32 bytes at `sp + 16` are zero after `zeroW`. -/
theorem zeroW_zero (m : Mem) {i : Nat} (hi : i < 32) : zeroW m F (sa F 16 + BitVec.ofNat 64 i) = 0 := by
  have e : ∀ d, 16 ≤ d → d ≤ 44 → sa F d = sa F 16 + BitVec.ofNat 64 (d - 16) := fun d h₁ h₂ => by
    rw [saP hF (by omega_using [h₂]), saP hF (d := 16) (by decide), BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show 16 + (d - 16) = d by omega_using [h₁]]
  simp only [zeroW]
  rw [e 44 (by decide) (by decide), e 40 (by decide) (by decide), e 36 (by decide) (by decide),
    e 32 (by decide) (by decide), e 28 (by decide) (by decide), e 24 (by decide) (by decide),
    e 20 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [peel _ _ 28 hi, peel _ _ 24 hi, peel _ _ 20 hi, peel _ _ 16 hi, peel _ _ 12 hi, peel _ _ 8 hi,
    peel _ _ 4 hi, peel0 _ _ hi]
  repeat' split
  all_goals first | rfl | omega

/-- A word outside the 32 bytes at `sp + 16`, after `zeroW`. -/
theorem zeroW_read (m : Mem) {d : Nat} (hd : d + 4 ≤ 16 ∨ 48 ≤ d) (hd' : d ≤ 64) :
    (zeroW m F).readW (sa F d) 32 = m.readW (sa F d) 32 := by
  refine (zeroW_frame hF m).readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  rw [saP hF hd', saP hF (d := 16) (by decide)]
  exact Offset.disjoint _ (by omega_using [hd]) (by omega_using [hd']) (by decide)

end

section
variable {u : State} (hF : u.sp.toNat + 68 ≤ 2 ^ 32)
include hF

theorem slotMem_eq :
    (slotMem u).readW (sa u.sp 48) 32 = u.gpr .lr ∧
      (slotMem u).readW (sa u.sp 0) 32 = u.mem.readW (sa u.sp 56) 32 ∧
      (slotMem u).readW (sa u.sp 4) 32 = u.sp + BitVec.ofNat 32 16 ∧
      (slotMem u).readW (sa u.sp 8) 32 = u.mem.readW (sa u.sp 60) 32 ∧
      (slotMem u).readW (sa u.sp 12) 32 = u.mem.readW (sa u.sp 64) 32 := by
  simp only [slotMem]
  rw [saP hF (d := 0) (by decide), saP hF (d := 4) (by decide), saP hF (d := 8) (by decide),
    saP hF (d := 12) (by decide), saP hF (d := 48) (by decide), saP hF (d := 56) (by decide),
    saP hF (d := 60) (by decide), saP hF (d := 64) (by decide)]
  simp (disch := decide) only [rdw_sep, Mem.readW_writeW_self32, and_self]

/-- `setup`'s copies write only the 52 bytes from `sp`. -/
theorem slotMem_frame : Frame [⟨sa u.sp 0, 52⟩] u.mem (slotMem u) := by
  have c : ∀ d, d + 4 ≤ 52 → (⟨sa u.sp 0, 52⟩ : Region).Contains (sa u.sp d) (32 / 8) := fun d h => by
    rw [saP hF (d := 0) (by decide), saP hF (by omega_using [h]), BitVec.add_zero]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  have m1 := List.mem_singleton_self (⟨sa u.sp 0, 52⟩ : Region)
  simp only [slotMem]
  exact Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.writeW (Frame.refl _ _) m1 _
    (c 48 (by decide))) m1 _ (c 0 (by decide))) m1 _ (c 8 (by decide))) m1 _ (c 12 (by decide))) m1 _
    (c 4 (by decide))

end

/-! ## The signatures -/

/-- Register `r` of `s`, as a word of the contract. -/
abbrev rv (s : State) (r : Reg) : BitVec 64 := (s.gpr r).setWidth 64
/-- Stack argument slot `j` of `s`, as a word of the contract. -/
abbrev sv (s : State) (j : Nat) : BitVec 64 := (stackArg s j).setWidth 64

theorem det_nsaa (k L W : Nat) : nsaa (detSig k L W) = 12 := rfl
theorem hed_nsaa (k L W : Nat) : nsaa (hedSig k L W) = 16 := rfl
theorem det_hl (k L W : Nat) : Sig.noLists (detSig k L W).params = true := rfl
theorem hed_hl (k L W : Nat) : Sig.noLists (hedSig k L W).params = true := rfl

theorem det_args (k L W : Nat) (s : State) :
    armArgs (detSig k L W) s = [rv s .r0, rv s .r1, rv s .r2, rv s .r3, sv s 0, sv s 1, sv s 2] := rfl

theorem hed_args (k L W : Nat) (s : State) :
    armArgs (hedSig k L W) s = [rv s .r0, rv s .r1, rv s .r2, rv s .r3, sv s 0, sv s 1, sv s 2, sv s 3] := rfl

theorem det_all (k L W : Nat) (s : State) :
    allRegions (detSig k L W) s =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, L * Elem.size .u8⟩, true),
        (⟨sv s 2, W * Elem.size .u64⟩, true), (⟨stackArgAddr s 0, 12⟩, false)] := rfl

theorem det_bufs (k L W : Nat) (s : State) :
    Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s) =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, L * Elem.size .u8⟩, true),
        (⟨sv s 2, W * Elem.size .u64⟩, true)] := rfl

theorem hed_all (k L W : Nat) (s : State) :
    allRegions (hedSig k L W) s =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, 32 * Elem.size .u8⟩, false),
        (⟨sv s 2, L * Elem.size .u8⟩, true), (⟨sv s 3, W * Elem.size .u64⟩, true),
        (⟨stackArgAddr s 0, 16⟩, false)] := rfl

theorem hed_bufs (k L W : Nat) (s : State) :
    Sig.bufs (hedSig k L W).params (armArgs (hedSig k L W) s) =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sv s 1, 32 * Elem.size .u8⟩, false),
        (⟨sv s 2, L * Elem.size .u8⟩, true), (⟨sv s 3, W * Elem.size .u64⟩, true)] := rfl

/-! ## The entry -/

/-- The frame's base. -/
abbrev fb (s : State) : BitVec 32 := s.sp - BitVec.ofNat 32 56

section
variable {k L W st : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    (st + 56 ≤ s.sp.toNat ∧ s.sp.toNat + 12 ≤ 2 ^ 32) ∧
      s.rd = [⟨rv s .r0, k * Elem.size .u8⟩, ⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩,
        ⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, ⟨stackArgAddr s 0, 12⟩] ∧
      s.wr = [⟨sv s 1, L * Elem.size .u8⟩, ⟨sv s 2, W * Elem.size .u64⟩] ∧
      (allRegions (detSig k L W) s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ stackBelow (State.addr s.sp) (st + 56), ∀ a ∈ allRegions (detSig k L W) s, r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (armArgs (detSig k L W) s) s.mem := by
  obtain ⟨⟨hst, hfit⟩, hrd, hwr, hpw, hres, hb, hp⟩ := (pre_arm (det_hl k L W)).mp hs
  exact ⟨⟨hst.resolve_left (by omega), hfit⟩, hrd.trans (by rw [det_all]; rfl), hwr.trans (by rw [det_all]; rfl),
    hpw, hres, hb, hp⟩

/-- The frame lies in the stack the wrapper's contract reserves. -/
theorem frame_sub {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s)
    {d n : Nat} (h : d + n ≤ 56 + st) :
    Region.Sub ⟨State.addr (fb s) - BitVec.ofNat 64 st + BitVec.ofNat 64 d, n⟩
      ⟨State.addr s.sp - BitVec.ofNat 64 (st + 56), st + 56⟩ := by
  obtain ⟨⟨hst, -⟩, -⟩ := det_pre hs
  rw [addr_sub' (by omega_using [hst]), BitVec.sub_sub, ← BitVec.ofNat_add, show 56 + st = st + 56 by omega]
  exact Offset.sub_base _ (by omega_using [h])

/-- What the frame holds, and how `setup` runs, from the wrapper's precondition. -/
theorem entry {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    (fb s).toNat + 68 ≤ 2 ^ 32 ∧ (fb s).toNat = s.sp.toNat - 56 ∧
      execBlock isa setup (allocState 56 s) = some (setupSt (allocState 56 s), setupTrace (fb s)) ∧
      (setupSt (allocState 56 s)).gpr .lr = s.gpr .lr ∧
      (∀ q, q ≠ .lr → q ≠ .r12 → (setupSt (allocState 56 s)).gpr q = s.gpr q) ∧
      (setupSt (allocState 56 s)).sp = fb s ∧ (setupSt (allocState 56 s)).rd = s.rd ∧
      (setupSt (allocState 56 s)).wr = ⟨State.addr (fb s), 56⟩ :: s.wr ∧
      (setupSt (allocState 56 s)).mem = zeroW (slotMem (allocState 56 s)) (fb s) := by
  obtain ⟨⟨hst, hfit⟩, hrd, -⟩ := det_pre hs
  have hE : (fb s).toNat = s.sp.toNat - 56 := by
    simp only [fb]; exact sub_toNat' (by omega_using [hst])
  have hF : (fb s).toNat + 68 ≤ 2 ^ 32 := by omega_using [hE, hfit, hst]
  have hsrc : ∀ j, sa (fb s) (56 + 4 * j) = stackArgAddr s j := fun j => by
    simp only [sa, fb, stackArgAddr]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hA : (⟨stackArgAddr s 0, 12⟩ : Region) ∈ s.rd := by rw [hrd]; simp
  have hfit' : s.sp.toNat + 12 ≤ 2 ^ 32 := hfit
  have cA : ∀ j < 3, (⟨stackArgAddr s 0, 12⟩ : Region).Contains (stackArgAddr s j) 4 := fun j hj => by
    show (⟨State.addr (s.sp + BitVec.ofNat 32 (4 * 0)), 12⟩ : Region).Contains
      (State.addr (s.sp + BitVec.ofNat 32 (4 * j))) 4
    rw [show s.sp + BitVec.ofNat 32 (4 * 0) = s.sp by simp, addr_add (k := 4 * j) (by omega_using [hfit, hj])]
    exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])
  have cF : ∀ d, d + 4 ≤ 56 → (⟨State.addr (fb s), 56⟩ : Region).Contains (sa (fb s) d) 4 := fun d h => by
    rw [saP hF (by omega_using [h])]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])
  obtain ⟨hrun, hlr, hg, hsp, hrd', hwr', hm⟩ := setup_run (u := allocState 56 s)
    (by
      have h56 : sa (fb s) 56 = stackArgAddr s 0 := hsrc 0
      have h60 : sa (fb s) 60 = stackArgAddr s 1 := hsrc 1
      have h64 : sa (fb s) 64 = stackArgAddr s 2 := hsrc 2
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [allocState_sp]
      rcases hd with rfl | rfl | rfl
      · exact ⟨_, List.mem_append_left _ hA, by rw [h56]; exact cA 0 (by decide)⟩
      · exact ⟨_, List.mem_append_left _ hA, by rw [h60]; exact cA 1 (by decide)⟩
      · exact ⟨_, List.mem_append_left _ hA, by rw [h64]; exact cA 2 (by decide)⟩)
    (by
      intro d hd
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [allocState_sp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact cF _ (by decide))
  have hu : (allocState 56 s).sp = fb s := rfl
  rw [hu] at hrun hlr hm
  refine ⟨hF, hE, hrun, ?_, fun q h1 h2 => (hg q h1 h2).trans rfl, hsp, hrd', hwr', hm⟩
  rw [hlr, zeroW_read hF _ (by decide) (by decide)]
  exact (slotMem_eq (u := allocState 56 s) hF).1

/-- After `setup`, the stack arguments are the hedged function's. -/
theorem entry_args {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    armArgs (hedSig k L W) (setupSt (allocState 56 s)) = ins (armArgs (detSig k L W) s) (sa (fb s) 16) := by
  obtain ⟨hF, -, -, -, hg, hsp, -, -, hm⟩ := entry hs
  have hsrc : ∀ j, sa (fb s) (56 + 4 * j) = stackArgAddr s j := fun j => by
    simp only [sa, fb, stackArgAddr]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  obtain ⟨-, s0, s4, s8, s12⟩ := slotMem_eq (u := allocState 56 s) hF
  have a : ∀ j, j < 4 → stackArg (setupSt (allocState 56 s)) j =
      (slotMem (allocState 56 s)).readW (sa (fb s) (4 * j)) 32 := fun j hj => by
    show (setupSt (allocState 56 s)).mem.readW
      (State.addr ((setupSt (allocState 56 s)).sp + BitVec.ofNat 32 (4 * j))) 32 = _
    rw [hsp, hm]
    exact zeroW_read hF _ (by omega_using [hj]) (by omega_using [hj])
  have h56 : sa (fb s) 56 = stackArgAddr s 0 := hsrc 0
  have h60 : sa (fb s) 60 = stackArgAddr s 1 := hsrc 1
  have h64 : sa (fb s) 64 = stackArgAddr s 2 := hsrc 2
  have e0 : stackArg (setupSt (allocState 56 s)) 0 = stackArg s 0 := (a 0 (by decide)).trans (s0.trans (by
    rw [show (allocState 56 s).sp = fb s from rfl, h56]; rfl))
  have e1 : stackArg (setupSt (allocState 56 s)) 1 = fb s + BitVec.ofNat 32 16 := (a 1 (by decide)).trans s4
  have e2 : stackArg (setupSt (allocState 56 s)) 2 = stackArg s 1 := (a 2 (by decide)).trans (s8.trans (by
    rw [show (allocState 56 s).sp = fb s from rfl, h60]; rfl))
  have e3 : stackArg (setupSt (allocState 56 s)) 3 = stackArg s 2 := (a 3 (by decide)).trans (s12.trans (by
    rw [show (allocState 56 s).sp = fb s from rfl, h64]; rfl))
  rw [hed_args, det_args]
  simp only [rv, sv, e0, e1, e2, e3, hg .r0 (by decide) (by decide), hg .r1 (by decide) (by decide),
    hg .r2 (by decide) (by decide), hg .r3 (by decide) (by decide)]
  rfl

/-- After `setup`, 32 zero bytes are at `rnd`. -/
theorem entry_zero {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    ∀ i < 32, (setupSt (allocState 56 s)).mem (sa (fb s) 16 + BitVec.ofNat 64 i) = 0 := by
  obtain ⟨hF, -, -, -, -, -, -, -, hm⟩ := entry hs
  intro i hi
  rw [hm]
  exact zeroW_zero hF _ hi

/-- `setup` writes only the frame. -/
theorem entry_frame {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    Frame [⟨State.addr (fb s), 56⟩] s.mem (setupSt (allocState 56 s)).mem := by
  obtain ⟨hF, -, -, -, -, -, -, -, hm⟩ := entry hs
  rw [hm]
  have f1 := slotMem_frame (u := allocState 56 s) hF
  have f2 := zeroW_frame hF (slotMem (allocState 56 s))
  have s1 : Region.Sub ⟨sa (fb s) 0, 52⟩ ⟨State.addr (fb s), 56⟩ := by
    rw [saP hF (d := 0) (by decide), BitVec.add_zero]
    exact fun x hx => by simp only [Region.Contains] at hx ⊢; omega
  have s2 : Region.Sub ⟨sa (fb s) 16, 32⟩ ⟨State.addr (fb s), 56⟩ := by
    rw [saP hF (d := 16) (by decide)]
    exact Offset.sub_base _ (by decide)
  refine Frame.trans (Frame.sub f1 fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    (Frame.sub f2 fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
  · simp only [List.mem_singleton] at hr; subst hr; exact s1
  · simp only [List.mem_singleton] at hr; subst hr; exact s2

/-- The hedged code's state: after `setup`, with the permissions of its
contract: the buffers, the zero bytes and the stack arguments in the frame
read only. -/
def narrowA (k L W : Nat) (s : State) : State :=
  (setupSt (allocState 56 s)).withRegions
    [⟨rv s .r0, k * Elem.size .u8⟩, ⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩,
      ⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, ⟨sa (fb s) 16, 32 * Elem.size .u8⟩, ⟨sa (fb s) 0, 16⟩]
    [⟨sv s 1, L * Elem.size .u8⟩, ⟨sv s 2, W * Elem.size .u64⟩]

theorem narrowA_gpr (s : State) : (narrowA k L W s).gpr = (setupSt (allocState 56 s)).gpr := rfl
theorem narrowA_mem (s : State) : (narrowA k L W s).mem = (setupSt (allocState 56 s)).mem := rfl
theorem narrowA_sp (s : State) : (narrowA k L W s).sp = (setupSt (allocState 56 s)).sp := rfl

theorem narrowA_args {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    armArgs (hedSig k L W) (narrowA k L W s) = ins (armArgs (detSig k L W) s) (sa (fb s) 16) := by
  rw [hed_args, narrowA]
  simp only [rv, sv, State.withRegions_gpr, stackArg_withRegions]
  rw [← entry_args hs, hed_args]

/-- The hedged contract's regions in `narrowA`. -/
theorem narrowA_all {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    allRegions (hedSig k L W) (narrowA k L W s) =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sa (fb s) 16, 32 * Elem.size .u8⟩, false),
        (⟨sv s 1, L * Elem.size .u8⟩, true), (⟨sv s 2, W * Elem.size .u64⟩, true), (⟨sa (fb s) 0, 16⟩, false)] ∧
      Sig.bufs (hedSig k L W).params (armArgs (hedSig k L W) (narrowA k L W s)) =
      [(⟨rv s .r0, k * Elem.size .u8⟩, false), (⟨rv s .r1, (rv s .r2).toNat * Elem.size .u8⟩, false),
        (⟨rv s .r3, (sv s 0).toNat * Elem.size .u8⟩, false), (⟨sa (fb s) 16, 32 * Elem.size .u8⟩, false),
        (⟨sv s 1, L * Elem.size .u8⟩, true), (⟨sv s 2, W * Elem.size .u64⟩, true)] := by
  obtain ⟨-, -, -, -, -, hsp, -⟩ := entry hs
  have hA : stackArgAddr (narrowA k L W s) 0 = sa (fb s) 0 := by
    simp only [stackArgAddr, narrowA_sp, hsp]
  have hl := narrowA_args hs
  rw [hed_args, det_args] at hl
  simp only [ins, List.take, List.drop, List.cons_append, List.nil_append] at hl
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hl
  refine ⟨?_, ?_⟩
  · rw [hed_all, e0, e1, e2, e3, e4, e5, e6, e7, hA]
  · rw [hed_bufs, e0, e1, e2, e3, e4, e5, e6, e7]

/-- The wrapper's precondition gives the hedged one in `narrowA`. -/
theorem narrowA_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    ((hedSig k L W).contract abi pre8 post8 true st leak8).pre (narrowA k L W s) := by
  obtain ⟨⟨hst, hfit⟩, -, -, hpw, hres, hb, hp⟩ := det_pre hs
  obtain ⟨hF, hE, -, -, -, hsp, -⟩ := entry hs
  obtain ⟨hall, hbufs⟩ := narrowA_all hs
  rw [det_all] at hpw hres
  rw [det_bufs] at hb
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
    false_implies, true_and, forall_const, implies_true] at hpw
  obtain ⟨⟨a0S, a0C⟩, ⟨a1S, a1C⟩, ⟨a3S, a3C⟩, ⟨sC, -⟩, -⟩ := hpw
  -- The reserved stack of the wrapper.
  have hsb : stackBelow (State.addr s.sp) (st + 56) = [⟨State.addr s.sp - BitVec.ofNat 64 (st + 56), st + 56⟩] := by
    rw [show st + 56 = (st + 55) + 1 by omega]; simp [stackBelow]
  have hR := hres _ (by rw [hsb]; exact List.mem_singleton_self _)
  have hP : State.addr (fb s) = State.addr s.sp - BitVec.ofNat 64 56 := addr_sub' (by omega_using [hst])
  -- The frame's regions are in the reserved stack.
  have fsub : ∀ d n, d + n ≤ 56 → Region.Sub ⟨sa (fb s) d, n⟩ ⟨State.addr s.sp - BitVec.ofNat 64 (st + 56), st + 56⟩ :=
    fun d n h => by
      rw [saP hF (by omega_using [h]), hP]
      rw [show State.addr s.sp - BitVec.ofNat 64 56 = State.addr s.sp - BitVec.ofNat 64 (st + 56) +
        BitVec.ofNat 64 st by
          rw [Offset.sub_ofNat_eq _ (show 56 ≤ st + 56 by omega), show st + 56 - 56 = st by omega],
        BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact Offset.sub_base _ (by omega_using [h])
  have fdis : ∀ d n, d + n ≤ 56 → ∀ a ∈ allRegions (detSig k L W) s, (⟨sa (fb s) d, n⟩ : Region).Disjoint a.1 :=
    fun d n h a ha => (hR a ha).sub_left (fsub d n h)
  have hZ : ∀ a ∈ allRegions (detSig k L W) s, (⟨sa (fb s) 16, 32 * Elem.size .u8⟩ : Region).Disjoint a.1 :=
    fdis 16 32 (by decide)
  have hAr : ∀ a ∈ allRegions (detSig k L W) s, (⟨sa (fb s) 0, 16⟩ : Region).Disjoint a.1 := fdis 0 16 (by decide)
  refine (pre_arm (hed_hl k L W)).mpr ⟨⟨.inr ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [narrowA_sp, hsp, hE]; omega_using [hst]
  · rw [narrowA_sp, hsp, hed_nsaa]; omega_using [hF]
  · rw [hall]; rfl
  · rw [hall]; rfl
  · rw [hall]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
      false_implies, true_and, forall_const, implies_true]
    have zS := hZ (⟨sv s 1, L * Elem.size .u8⟩, true) (by rw [det_all]; simp)
    have zC := hZ (⟨sv s 2, W * Elem.size .u64⟩, true) (by rw [det_all]; simp)
    have rS := hAr (⟨sv s 1, L * Elem.size .u8⟩, true) (by rw [det_all]; simp)
    have rC := hAr (⟨sv s 2, W * Elem.size .u64⟩, true) (by rw [det_all]; simp)
    exact ⟨⟨a0S, a0C⟩, ⟨a1S, a1C⟩, ⟨a3S, a3C⟩, ⟨zS, zC⟩, ⟨sC, rS.symm⟩, rC.symm⟩
  · intro r hr a ha
    rw [narrowA_sp, hsp] at hr
    rw [hall] at ha
    have hrs : r = ⟨State.addr (fb s) - BitVec.ofNat 64 st, st⟩ := by
      cases st with
      | zero => simp [stackBelow] at hr
      | succ n => simpa [stackBelow] using hr
    subst hrs
    have hsub : Region.Sub ⟨State.addr (fb s) - BitVec.ofNat 64 st, st⟩
        ⟨State.addr s.sp - BitVec.ofNat 64 (st + 56), st + 56⟩ := by
      have := frame_sub (st := st) hs (d := 0) (n := st) (by omega)
      simpa using this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hR _ (by simp)).sub_left hsub
    · exact (hR _ (by simp)).sub_left hsub
    · exact (hR _ (by simp)).sub_left hsub
    · rw [saP hF (d := 16) (by decide)]
      exact (Offset.disjoint_below _ (by simp only [Elem.size]; omega_using [hF, hst, hE])).symm
    · exact (hR _ (by simp)).sub_left hsub
    · exact (hR _ (by simp)).sub_left hsub
    · rw [saP hF (d := 0) (by decide)]
      exact (Offset.disjoint_below _ (by omega_using [hF, hst, hE])).symm
  · intro a ha
    rw [hbufs] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · rw [saP hF (d := 16) (by decide)]
      simp only [Elem.size, Nat.mul_one, BitVec.toNat_add, BitVec.toNat_ofNat, State.addr, BitVec.toNat_setWidth]
      omega_using [hF]
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · rw [narrowA_args hs, narrowA_mem]
    exact hpre _ _ _ _ rfl (fun b hb' a ha => ((entry_frame hs) a fun r hr hc => by
        simp only [List.mem_singleton] at hr; subst hr
        exact fdis 0 56 (by decide) b (by rw [det_all]; rw [det_args] at hb'; exact List.mem_append_left _ hb') a
          (by rw [saP hF (d := 0) (by decide), BitVec.add_zero]; exact hc) ha).symm)
      (entry_zero hs) hp

/-- The frame lies apart from the wrapper's buffers. -/
theorem frame_bufs {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s),
      (⟨State.addr (fb s), 56⟩ : Region).Disjoint b.1 := by
  obtain ⟨⟨hst, -⟩, -, -, -, hres, -, -⟩ := det_pre hs
  have hsb : stackBelow (State.addr s.sp) (st + 56) =
      [⟨State.addr s.sp - BitVec.ofNat 64 (st + 56), st + 56⟩] := by
    rw [show st + 56 = (st + 55) + 1 by omega]; simp [stackBelow]
  have hR := hres _ (by rw [hsb]; exact List.mem_singleton_self _)
  have hsub := frame_sub (st := st) hs (d := st) (n := 56) (by omega)
  rw [BitVec.sub_add_cancel] at hsub
  intro b hb
  exact (hR b (by rw [det_all]; rw [det_bufs] at hb; exact List.mem_append_left _ hb)).sub_left hsub

/-- `setup` leaves the wrapper's buffers as they were. -/
theorem entry_agree {s : State} (hs : ((detSig k L W).contract abi pre post true (st + 56) leak).pre s) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (armArgs (detSig k L W) s), ∀ a, b.1.Contains a 1 →
      s.mem a = (setupSt (allocState 56 s)).mem a := fun b hb a ha =>
  ((entry_frame hs) a fun r hr hc => by
    simp only [List.mem_singleton] at hr; subst hr
    exact frame_bufs hs b hb a hc ha).symm

theorem setWidth_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

/-- Code verified against the hedged contract `hedSig`'s, with `st` bytes of
stack, is verified against the deterministic one `detSig`'s with `st + 56` in
`wrap`'s frame, if the callee's precondition, postcondition and leak of the
wrapper's arguments with the frame's 32 zero bytes inserted as `rnd`, in
memory that agrees with the caller's on the wrapper's buffers, give the
wrapper's: the frame's bytes are lost on return. -/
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
    (hpost : ∀ vs z m m' m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₂ r)
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, ((detSig k L W).contract abi pre post true (st + 56) (some leak7)).pre s) :
    Verified target (wrap c) ((detSig k L W).contract abi pre post true (st + 56) (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hrun : ∀ s, ((detSig k L W).contract abi pre post true (st + 56) (some leak7)).pre s →
      ∃ t s₃, Exec isa c (narrowA k L W s) t s₃ ∧ abiPreserved (narrowA k L W s) s₃ ∧
        ((hedSig k L W).contract abi pre8 post8 true st (some leak8)).post (narrowA k L W s) s₃ ∧
        Exec isa (wrap c) s (setupTrace (fb s) ++ t) (popState 56 s s₃) := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowA_pre (post8 := post8) (leak8 := some leak8) hpre hs)
    obtain ⟨hF, -, hsrun, -, -, hsp, hrd', hwr', -⟩ := entry hs
    obtain ⟨⟨hst, -⟩, hrd, hwr, -⟩ := det_pre hs
    have hpush : isa.push (.alloc 56) s = some (allocState 56 s) := by
      simp only [isa, push]
      exact ite_eq_left ⟨by decide, by decide, by decide, by decide, by omega_using [hst]⟩
    have hfr : ∀ d n, d + n ≤ 56 → Region.Sub ⟨sa (fb s) d, n⟩ ⟨State.addr (fb s), 56⟩ := fun d n hd => by
      rw [saP hF (by omega_using [hd])]
      exact Offset.sub_base _ hd
    have hW : Covers (narrowA k L W s).wr (⟨State.addr (fb s), 56⟩ :: s.wr) := Covers.of_mem fun r hr => by
      rw [hwr]
      simp only [narrowA, State.withRegions_wr, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hc : Covers ((narrowA k L W s).rd ++ (narrowA k L W s).wr)
        (s.rd ++ ⟨State.addr (fb s), 56⟩ :: s.wr) := by
      refine Covers.append_left (Covers.of_forall fun r hr => ?_) (Covers.right hW)
      simp only [narrowA, State.withRegions_rd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Covers.left (Covers.of_mem fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; rw [hrd]; simp)
      · exact Covers.left (Covers.of_mem fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; rw [hrd]; simp)
      · exact Covers.left (Covers.of_mem fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; rw [hrd]; simp)
      · refine Covers.right (Covers.one ⟨_, List.mem_cons_self .., ?_⟩)
        rw [saP hF (d := 16) (by decide)]
        exact Offset.contains_base _ (by decide) (by decide)
      · refine Covers.right (Covers.one ⟨_, List.mem_cons_self .., ?_⟩)
        have := Offset.contains_base (State.addr (fb s)) (d := 0) (n := 16) (k := 56) (by decide) (by decide)
        rw [BitVec.add_zero] at this
        rw [saP hF (d := 0) (by decide), BitVec.add_zero]
        exact this
    have hw := Exec.widen he (rd := s.rd) (wr := ⟨State.addr (fb s), 56⟩ :: s.wr) hc hW
    rw [show (narrowA k L W s).withRegions s.rd (⟨State.addr (fb s), 56⟩ :: s.wr) =
        setupSt (allocState 56 s) by
      rw [narrowA, State.withRegions_withRegions, ← hrd', ← hwr', State.withRegions_self]] at hw
    have hsp₃ : s₃.sp = fb s := ha.2.trans (by rw [narrowA_sp, hsp])
    have hpop : isa.pop (.free 56) (allocState 56 s)
        (s₃.withRegions s.rd (⟨State.addr (fb s), 56⟩ :: s.wr)) = some (popState 56 s s₃) := by
      simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, allocState_sp, allocState_wr,
        hsp₃, List.head?_cons, fb, show 0 < 56 by decide, show (56 : Nat) < 4096 by decide,
        show 56 % 8 = 0 by decide, show encodable (BitVec.ofNat 32 56) = true by decide, and_self, ite_true,
        List.tail_cons, BitVec.sub_add_cancel]
      rfl
    have hex := Exec.frame hpush (Exec.seq (Exec.block hsrun) hw) hpop
    simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] at hex
    exact ⟨t, s₃, he, ha, hq, hex⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, ha, hq, hex⟩ := hrun s hs
    obtain ⟨-, -, -, hlr, hg, -⟩ := entry hs
    refine ⟨_, _, hex, ⟨fun q hq' => ?_, rfl⟩, ?_⟩
    · show s₃.gpr q = s.gpr q
      rw [ha.1 q hq', narrowA_gpr]
      by_cases hql : q = .lr
      · subst hql; exact hlr
      · exact hg q hql (by intro h; subst h; simp [preserved] at hq')
    · have hq' := (post_arm (sig := hedSig k L W)).mp hq
      rw [narrowA_args hs, narrowA_mem] at hq'
      refine (post_arm (sig := detSig k L W)).mpr ?_
      refine hpost _ _ _ _ _ _ _ rfl (entry_agree hs) (entry_zero hs) (fun b hb a ha' => ?_) hq'
      exact ((lose_frame _ _ _ _) a fun r hr hc => by
        simp only [List.mem_singleton] at hr; subst hr
        exact frame_bufs hs b hb a hc ha').symm
  · obtain ⟨u₁, r₁, f₁, -, -, x₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, -, x₂⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    obtain ⟨⟨hsp, hlk⟩, hpa⟩ := (pubL_arm (det_hl k L W)).mp hp
    have hw32 : ∀ i, i < 7 → (widths (detSig k L W)).getD i 64 = 32 := by
      intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    have hP : ∀ i, i < 7 → ((detSig k L W).params.flatMap (·.2.pubs)).getD i false = true := by
      intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    have hR : ∀ i, i < 7 → ((armArgs (detSig k L W) s₁).getD i 0).setWidth 32 =
        ((armArgs (detSig k L W) s₂).getD i 0).setWidth 32 := fun i hi => by
      have := hpa i (hP i hi); rwa [hw32 i hi] at this
    rw [det_args, det_args] at hR
    have g0 := hR 0 (by decide); have g1 := hR 1 (by decide); have g2 := hR 2 (by decide)
    have g3 := hR 3 (by decide); have g4 := hR 4 (by decide); have g5 := hR 5 (by decide)
    have g6 := hR 6 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, rv, sv, setWidth_32] at g0 g1 g2 g3 g4 g5 g6
    have hA : armArgs (detSig k L W) s₁ = armArgs (detSig k L W) s₂ := by
      rw [det_args, det_args]; simp only [rv, sv, g0, g1, g2, g3, g4, g5, g6]
    have hF : fb s₁ = fb s₂ := by simp only [fb, hsp]
    rw [hF]
    congr 1
    refine hct _ _ _ _ _ _ (narrowA_pre hpre h₁) (narrowA_pre hpre h₂)
      ((pubL_arm (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩) f₁ f₂
    · rw [narrowA_sp, narrowA_sp, (entry h₁).2.2.2.2.2.1, (entry h₂).2.2.2.2.2.1, hF]
    · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
      rw [narrowA_args h₁, narrowA_args h₂, narrowA_mem, narrowA_mem,
        hleak _ _ _ _ rfl (entry_agree h₁) (entry_zero h₁), hleak _ _ _ _ rfl (entry_agree h₂) (entry_zero h₂)]
      exact hlk
    · rw [narrowA_args h₁, narrowA_args h₂, hA, hF]

end

end VG.Proof.MlDsa.Arm.Det
