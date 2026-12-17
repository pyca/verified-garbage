module

public import VerifiedGarbage.Impl.ICall.ArmWrap
public import VerifiedGarbage.Proof.Framework.Arm.ViaReg
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
import VerifiedGarbage.Proof.Rsa.Arm.PrivSetupCT
import VerifiedGarbage.Proof.Bignum.Arm.StackCT

/-!
# A wrapper around a body with a `Sig` contract, on ARMv7

`sigWrap k n bodyN body` (`Impl/ICall/ArmWrap.lean`) calls `body`, which
keeps the address of `n` its caller leaves in `r10`, with the `k` words of
stack arguments copied below its two frames. If `body` meets a contract that
`Sig.contract` derives, with `stack` bytes of stack and `n`'s address in
`r10` (`Contract.reg`), then the wrapper meets the same contract with
`stack + 8 + wrapBytes k` bytes (`sigWrap_verified`): the body's entry state
is the wrapper's moved down the stack (`Moved`): the same argument registers,
stack arguments and statics, and memory but in the bytes below the stack
pointer, which the contract reserves and no buffer overlaps. So the
contract's parts that read memory, read only within the buffers
(`SigLocal`), hold of it as of the wrapper's (`pre_moved`, `post_moved`), and
two runs whose public data agree enter the body with public data that
agree (`pub_moved`).
-/

@[expose] public section

namespace VG.Proof.Arm.SigWrap

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Arm

/-! ## Where the calling convention puts the arguments -/

/-- A location `classify` gives, with `total` bytes of stack arguments: a
register argument is in `r0`–`r3`, and a stack argument in the words below
`total`, at a word's offset. -/
def LocOk (total : Nat) : Loc → Prop
  | .reg r => r ∈ argRegs
  | .pair lo hi => lo ∈ argRegs ∧ hi ∈ argRegs
  | .stack off b => off % 4 = 0 ∧ off + (if b = 64 then 8 else 4) ≤ total

theorem argRegs_get {n : Nat} {r : Reg} (h : argRegs[n]? = some r) : r ∈ argRegs :=
  List.mem_of_getElem? h

theorem classify_ok : ∀ (ws : List Nat) (ncrn nsaa : Nat), nsaa % 4 = 0 →
    nsaa ≤ (classify ws ncrn nsaa).2 ∧ (classify ws ncrn nsaa).2 % 4 = 0 ∧
      ∀ l ∈ (classify ws ncrn nsaa).1, LocOk (classify ws ncrn nsaa).2 l
  | [], _, nsaa, h => ⟨Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil⟩
  | w :: ws, ncrn, nsaa, h => by
    simp only [classify]
    split
    · split
      · next lo hi hlo hhi =>
        obtain ⟨h₁, h₂, h₃⟩ := classify_ok ws (ncrn + ncrn % 2 + 2) nsaa h
        refine ⟨h₁, h₂, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨argRegs_get hlo, argRegs_get hhi⟩
        · exact h₃ l hl
      · obtain ⟨h₁, h₂, h₃⟩ := classify_ok ws argRegs.length ((nsaa + 7) / 8 * 8 + 8) (by omega)
        refine ⟨by omega, h₂, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨by omega, by simp only [↓reduceIte]; omega⟩
        · exact h₃ l hl
    · split
      · next r hr =>
        obtain ⟨h₁, h₂, h₃⟩ := classify_ok ws (ncrn + 1) nsaa h
        refine ⟨h₁, h₂, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact argRegs_get hr
        · exact h₃ l hl
      · obtain ⟨h₁, h₂, h₃⟩ := classify_ok ws argRegs.length (nsaa + 4) (by omega)
        refine ⟨by omega, h₂, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨h, by simp only [show (32 : Nat) ≠ 64 by decide, ↓reduceIte]; omega⟩
        · exact h₃ l hl

/-- The total bytes of stack arguments of the widths `ws`. -/
abbrev total (ws : List Nat) : Nat := (classify ws 0 0).2

/-- A location's value is the same in two states with the same argument
registers and words of stack arguments. -/
theorem Loc.val_eq {T : Nat} {s b : State} (hr : ∀ r ∈ argRegs, b.gpr r = s.gpr r)
    (ha : ∀ i, 4 * i + 4 ≤ T → stackArg b i = stackArg s i) : ∀ {l : Loc}, LocOk T l → Loc.val b l = Loc.val s l
  | .reg r, h => by simp only [Loc.val, hr r h]
  | .pair lo hi, h => by simp only [Loc.val, hr lo h.1, hr hi h.2]
  | .stack off bits, h => by
    obtain ⟨h4, hT⟩ := h
    by_cases hb : bits = 64
    · subst hb
      simp only [↓reduceIte] at hT
      simp only [Loc.val, ha (off / 4) (by omega), ha (off / 4 + 1) (by omega)]
    · simp only [hb, ↓reduceIte] at hT
      have e : Loc.val b (.stack off bits) = (stackArg b (off / 4)).setWidth 64 := by
        cases bits with
        | zero => rfl
        | succ k =>
          by_cases hk : k = 63
          · subst hk; exact absurd rfl hb
          · simp only [Loc.val]
      have e' : Loc.val s (.stack off bits) = (stackArg s (off / 4)).setWidth 64 := by
        cases bits with
        | zero => rfl
        | succ k =>
          by_cases hk : k = 63
          · subst hk; exact absurd rfl hb
          · simp only [Loc.val]
      rw [e, e', ha (off / 4) (by omega)]

/-- The arguments' values, in two states with the same argument registers
and words of stack arguments. -/
theorem args_eq {ws : List Nat} {vals : State → List (BitVec 64)} (hv : abi.args ws = some vals) {s b : State}
    (hr : ∀ r ∈ argRegs, b.gpr r = s.gpr r)
    (ha : ∀ i, 4 * i + 4 ≤ total ws → stackArg b i = stackArg s i) : vals b = vals s := by
  simp only [abi] at hv
  split at hv
  · cases hv
    obtain ⟨-, -, hl⟩ := classify_ok ws 0 0 rfl
    exact List.map_congr_left fun l hl' => Loc.val_eq hr ha (hl l hl')
  · cases hv


/-! ## The body's entry state -/

/-- `b` is `s` moved `d` bytes down the stack: the same argument registers,
the same words of stack arguments below `T` bytes (now from `b`'s stack
pointer), statics, and memory but in the `d` bytes below `s`'s stack
pointer. -/
structure Moved (d T : Nat) (s b : State) : Prop where
  room : d ≤ s.sp.toNat
  sp : b.sp = s.sp - BitVec.ofNat 32 d
  regs : ∀ r ∈ argRegs, b.gpr r = s.gpr r
  args : ∀ i, 4 * i + 4 ≤ T → stackArg b i = stackArg s i
  syms : b.syms = s.syms
  mem : Frame [belowA s.sp d] s.mem b.mem

/-- Two memories agree within the regions `rs`. -/
def Agree (rs : List Region) (m m' : Mem) : Prop := ∀ r ∈ rs, ∀ a, r.Contains a 1 → m a = m' a

/-- The buffers and the lists of the arguments `vs`, with the memory `m`. -/
abbrev regionsOf (pb : Nat) (sig : Sig) (m : Mem) (vs : List (BitVec 64)) : List Region :=
  (Sig.bufs sig.params vs).map (·.1) ++ Sig.lists pb m sig.params vs

/-- What the contract's parts that read memory read: only the buffers and the
lists of the arguments, which do not themselves depend on memory (no lists
of slices). -/
structure SigLocal (pb : Nat) (sig : Sig) (pre : Curry (sig.words pb) (Mem → Prop)) (post : sig.Post pb)
    (leak : Option (Curry (sig.words pb) (Mem → List Nat))) : Prop where
  lists : ∀ m m' vs, Sig.lists pb m sig.params vs = Sig.lists pb m' sig.params vs
  descs : ∀ vs, Sig.descs pb sig.params vs = []
  preIn : ∀ vs m m', vs.length = (sig.words pb).length → Agree (regionsOf pb sig m vs) m m' →
    Curry.apply _ pre vs m → Curry.apply _ pre vs m'
  postIn : ∀ vs m m' m₁ r, vs.length = (sig.words pb).length → Agree (regionsOf pb sig m vs) m m' →
    Curry.apply _ pre vs m' → Curry.apply _ post vs m m₁ r → Curry.apply _ post vs m' m₁ r
  postOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words pb).length → Curry.apply _ pre vs m →
    Agree ((Sig.bufs sig.params vs).map (·.1)) m₁ m₂ →
    Curry.apply _ post vs m m₁ r → Curry.apply _ post vs m m₂ r
  leak : ∀ f, leak = some f → ∀ vs m m', vs.length = (sig.words pb).length →
    Agree (regionsOf pb sig m vs) m m' → Curry.apply _ pre vs m' → Curry.apply _ f vs m = Curry.apply _ f vs m'

/-- The widths of `sig`'s arguments, with pointers of `pb` bits. -/
abbrev widthsOf (pb : Nat) (sig : Sig) : List Nat := (sig.words pb).map (·.bits pb)

/-- The arguments' values, as `abi` reads them. -/
def argsOf (ws : List Nat) (s : State) : List (BitVec 64) :=
  match abi.args ws with
  | some v => v s
  | none => []

/-- The lists of `sig`'s arguments in `s` are apart from the `d` bytes below
its stack pointer. -/
def ListsApart (pb : Nat) (sig : Sig) (d : Nat) (s : State) : Prop :=
  ∀ r ∈ Sig.lists pb s.mem sig.params (argsOf (widthsOf pb sig) s), r.Disjoint (belowA s.sp d)

/-- What the wrapper needs of the calling convention `A`, which is `abi` with
`n`'s address public (`Abi.withFns`) and possibly tables of functions: it
places and reads everything as `abi` does, and what it adds to `abi`'s
conditions and public data holds of a state moved down the stack as of the
state, if its tables are apart from where it moved. -/
structure WrapAbi (A : Abi isa) (sig : Sig) (n : String) : Prop where
  ptrBits : A.ptrBits = 32
  args : A.args = abi.args
  argArea : A.argArea = abi.argArea
  reserved : A.reserved = abi.reserved
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s, A.rd s = s.rd
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = abi.ret s
  aligns : A.alignsBufs = false
  base : ∀ ws k s, A.wf ws k s → abi.wf ws k s
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  core : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.syms n = s₂.syms n
  wf : ∀ (stack d : Nat) (s b : State), Moved d (total (widthsOf A.ptrBits sig)) s b →
    ListsApart A.ptrBits sig d s → A.wf (widthsOf A.ptrBits sig) (stack + d) s →
      A.wf (widthsOf A.ptrBits sig) stack b
  pub : ∀ (d : Nat) (s₁ s₂ b₁ b₂ : State), Moved d (total (widthsOf A.ptrBits sig)) s₁ b₁ →
    Moved d (total (widthsOf A.ptrBits sig)) s₂ b₂ → ListsApart A.ptrBits sig d s₁ →
    ListsApart A.ptrBits sig d s₂ → A.pub s₁ s₂ → A.pub b₁ b₂

theorem abi_wf_moved {ws : List Nat} {stack d : Nat} {s b : State} (hm : Moved d (total ws) s b)
    (h : abi.wf ws (stack + d) s) : abi.wf ws stack b := by
  have hb : b.sp.toNat = s.sp.toNat - d := by rw [hm.sp, sub_toNat' hm.room]
  have hr := hm.room
  have key : s.sp.toNat + (classify ws 0 0).2 ≤ 2 ^ 32 ∧ (stack + d ≠ 0 → stack + d ≤ s.sp.toNat) := by
    simp only [abi] at h
    split at h
    · next he => exact ⟨h, fun hn => absurd he hn⟩
    · exact ⟨h.2, fun _ => h.1⟩
  simp only [abi]
  split
  · omega
  · next hn =>
    exact ⟨by have := key.2 (by omega); omega, by omega⟩

theorem syms_of_fnAddr {s₁ s₂ : State} {f : String} (h : isa.fnAddr s₁ f = isa.fnAddr s₂ f) :
    s₁.syms f = s₂.syms f := by
  apply BitVec.eq_of_toNat_eq
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at e
  have := (s₁.syms f).isLt
  have := (s₂.syms f).isLt
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

/-- `abi` with the addresses of `fns`, among them `n`'s, public. -/
theorem WrapAbi.withFns {fns : List String} {n : String} (hn : n ∈ fns) (sig : Sig) :
    WrapAbi (abi.withFns fns) sig n := by
  cases fns with
  | nil => exact absurd hn List.not_mem_nil
  | cons f fs =>
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ _ h => h, fun _ _ h => h.1,
      fun s₁ s₂ h => syms_of_fnAddr (h.2 n hn), fun stack d s b hm _ h =>
      abi_wf_moved hm h, fun d s₁ s₂ b₁ b₂ m₁ m₂ _ _ h => ⟨?_, fun g hg => ?_⟩⟩
    · show b₁.sp = b₂.sp
      rw [m₁.sp, m₂.sp, show s₁.sp = s₂.sp from h.1]
    · show (b₁.syms g).setWidth 64 = (b₂.syms g).setWidth 64
      rw [m₁.syms, m₂.syms]; exact h.2 g hg


/-! ## The contract, from the wrapper's state to the body's -/

/-- The buffers and lists of `sig`'s arguments in `s`, as `Sig.contract`
lists them, each with whether it may be written. -/
def bufsAll (pb : Nat) (sig : Sig) (s : State) : List (Region × Bool) :=
  Sig.bufs sig.params (argsOf (widthsOf pb sig) s) ++
    (Sig.lists pb s.mem sig.params (argsOf (widthsOf pb sig) s)).map fun r => (r, false)

/-- The regions of a list that may only be read. -/
abbrev rdOf (l : List (Region × Bool)) : List Region := (l.filter (!·.2)).map (·.1)

/-- The regions of a list that may be written. -/
abbrev wrOf (l : List (Region × Bool)) : List Region := (l.filter (·.2)).map (·.1)

/-- The body's readable regions: the wrapper's buffers and lists it may only
read (in the wrapper's entry state `s`), and the copy of the stack arguments
at the body's stack pointer `sp`. -/
def bodyRd (pb : Nat) (sig : Sig) (s : State) (sp : BitVec 32) : List Region :=
  rdOf (bufsAll pb sig s) ++ [⟨State.addr sp, total (widthsOf pb sig)⟩]

/-- The body's writable regions: the wrapper's writable buffers. -/
def bodyWr (pb : Nat) (sig : Sig) (s : State) : List Region := wrOf (bufsAll pb sig s)

theorem argsOf_eq {ws : List Nat} {vals : State → List (BitVec 64)} (hv : abi.args ws = some vals) (s : State) :
    argsOf ws s = vals s := by
  simp only [argsOf, hv]

theorem argArea_eq {ws : List Nat} (hT : 0 < total ws) (s : State) :
    abi.argArea ws s = [(⟨State.addr s.sp, total ws⟩, false)] := by
  simp only [abi, Nat.pos_iff_ne_zero.mp hT, ↓reduceIte, stackArgAddr, Nat.mul_zero, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero]

theorem reserved_eq {k : Nat} (hk : 0 < k) (s : State) :
    abi.reserved k s = [⟨State.addr s.sp - BitVec.ofNat 64 k, k⟩] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem belowA_eq {sp : BitVec 32} {d : Nat} (h : d ≤ sp.toNat) :
    belowA sp d = ⟨State.addr sp - BitVec.ofNat 64 d, d⟩ := by
  simp only [belowA, addr_sub' h]

/-- The `d` bytes below `s`'s stack pointer are in the `k ≥ d` the contract reserves. -/
theorem below_sub {sp : BitVec 32} {d k : Nat} (hd : d ≤ k) (h : d ≤ sp.toNat) :
    Region.Sub (belowA sp d) ⟨State.addr sp - BitVec.ofNat 64 k, k⟩ := by
  rw [belowA_eq h]; exact Offset.sub_below _ hd (by omega)

/-- The filters of a list followed by one read-only region. -/
theorem rdOf_snoc (l : List (Region × Bool)) (r : Region) : rdOf (l ++ [(r, false)]) = rdOf l ++ [r] := by
  simp only [rdOf, List.filter_append, List.map_append, List.filter_cons, Bool.not_false, ↓reduceIte,
    List.filter_nil, List.map_cons, List.map_nil]

theorem wrOf_snoc (l : List (Region × Bool)) (r : Region) : wrOf (l ++ [(r, false)]) = wrOf l := by
  simp only [wrOf, List.filter_append, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
    List.filter_nil, List.append_nil]

variable {A : Abi isa} {sig : Sig} {n : String}
  {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- The buffers and lists of `sig`'s arguments in `s`, and its stack
arguments, as `Sig.contract` lists them. -/
abbrev allOf (pb : Nat) (sig : Sig) (s : State) : List (Region × Bool) :=
  bufsAll pb sig s ++ [(⟨State.addr s.sp, total (widthsOf pb sig)⟩, false)]

/-- What the contract's precondition says, with `k > 0` bytes of stack, unfolded. -/
structure PreW (A : Abi isa) (sig : Sig) (pre : Curry (sig.words A.ptrBits) (Mem → Prop)) (k : Nat) (s : State) :
    Prop where
  wf : A.wf (widthsOf A.ptrBits sig) k s
  rd : s.rd = rdOf (allOf A.ptrBits sig s)
  wr : s.wr = wrOf (allOf A.ptrBits sig s)
  pw : (allOf A.ptrBits sig s).Pairwise fun a b => (a.2 || b.2) → a.1.Disjoint b.1
  res : ∀ a ∈ allOf A.ptrBits sig s, (⟨State.addr s.sp - BitVec.ofNat 64 k, k⟩ : Region).Disjoint a.1
  fit : ∀ a ∈ bufsAll A.ptrBits sig s, a.1.base.toNat + a.1.len ≤ 2 ^ A.ptrBits
  pre : Curry.apply _ pre (argsOf (widthsOf A.ptrBits sig) s) s.mem

/-- `abi`'s arguments of widths `ws`, all of 32 or 64 bits. -/
theorem argsOf_val {ws : List Nat} (hall : ws.all (fun w => w = 32 ∨ w = 64) = true) (s : State) :
    argsOf ws s = (classify ws 0 0).1.map (Loc.val s) := by
  simp only [argsOf, abi, hall, ↓reduceIte]

theorem args_some {ws : List Nat} (hall : ws.all (fun w => w = 32 ∨ w = 64) = true) :
    abi.args ws = some fun s => (classify ws 0 0).1.map (Loc.val s) := by
  simp only [abi, hall, ↓reduceIte]

/-- The contract's precondition, with `k > 0` bytes of stack and stack
arguments, is `PreW`. -/
theorem preW_iff (hA : WrapAbi A sig n) (hall : (widthsOf A.ptrBits sig).all (fun w => w = 32 ∨ w = 64) = true)
    {k : Nat} (hk : 0 < k) (hT : 0 < total (widthsOf A.ptrBits sig)) (s : State) :
    (sig.contract A pre post wa k leak).pre s ↔ PreW A sig pre k s := by
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hA.args]; exact args_some hall
  simp only [Sig.contract, hv, hA.rd, hA.wr, hA.mem, hA.argArea, hA.reserved, hA.aligns, Bool.cond_false,
    argArea_eq hT, reserved_eq hk, List.mem_singleton, forall_eq]
  rw [← argsOf_val hall]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩


theorem regionsOf_mem {pb : Nat} {sig : Sig} {s : State} {r : Region}
    (h : r ∈ regionsOf pb sig s.mem (argsOf (widthsOf pb sig) s)) : ∃ a ∈ bufsAll pb sig s, a.1 = r := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a, List.mem_append_left _ ha, rfl⟩
  · exact ⟨(r, false), List.mem_append_right _ (List.mem_map.mpr ⟨r, h, rfl⟩), rfl⟩

theorem classify_length : ∀ (ws : List Nat) (ncrn nsaa : Nat), (classify ws ncrn nsaa).1.length = ws.length
  | [], _, _ => rfl
  | w :: ws, ncrn, nsaa => by
    simp only [classify]
    split
    · split <;> simp only [List.length_cons, classify_length]
    · split <;> simp only [List.length_cons, classify_length]

theorem argsOf_len {pb : Nat} {sig : Sig} (hall : (widthsOf pb sig).all (fun w => w = 32 ∨ w = 64) = true)
    (s : State) : (argsOf (widthsOf pb sig) s).length = (sig.words pb).length := by
  rw [argsOf_val hall, List.length_map, classify_length, List.length_map]

/-- The regions of the body's entry, against the `stack + d` bytes below the
wrapper's stack pointer: the copy of the stack arguments, and the body's
`stack` bytes, are among them, and apart. -/
theorem moved_regions {stack d T : Nat} {s b : State} (hm : Moved d T s b) (hTd : T ≤ d)
    (hs : stack + d < 2 ^ 32) :
    Region.Sub ⟨State.addr b.sp, T⟩ ⟨State.addr s.sp - BitVec.ofNat 64 (stack + d), stack + d⟩ ∧
    Region.Sub ⟨State.addr b.sp - BitVec.ofNat 64 stack, stack⟩
      ⟨State.addr s.sp - BitVec.ofNat 64 (stack + d), stack + d⟩ ∧
    Region.Disjoint ⟨State.addr b.sp - BitVec.ofNat 64 stack, stack⟩ ⟨State.addr b.sp, T⟩ ∧
    Region.Sub (belowA s.sp d) ⟨State.addr s.sp - BitVec.ofNat 64 (stack + d), stack + d⟩ := by
  have hb : State.addr b.sp = State.addr s.sp - BitVec.ofNat 64 d := by rw [hm.sp, addr_sub' hm.room]
  refine ⟨?_, ?_, (Offset.base_disjoint_below _ (by omega)).symm, below_sub (by omega) hm.room⟩
  · rw [hb]; exact Offset.sub_below _ (by omega) (by omega)
  · rw [hb, BitVec.sub_sub, ← BitVec.ofNat_add]; exact Offset.sub_below _ (by omega) (by omega)

/-- **The body's precondition, from the wrapper's**, in the state the
wrapper moved down the stack, with the regions it gives the body. -/
theorem pre_moved (hA : WrapAbi A sig n) (hl : SigLocal A.ptrBits sig pre post leak)
    (hall : (widthsOf A.ptrBits sig).all (fun w => w = 32 ∨ w = 64) = true) {stack d : Nat}
    (hTd : total (widthsOf A.ptrBits sig) ≤ d) (hs : stack + d < 2 ^ 32) {s b : State}
    (h : PreW A sig pre (stack + d) s) (hm : Moved d (total (widthsOf A.ptrBits sig)) s b)
    (hrd : b.rd = bodyRd A.ptrBits sig s b.sp) (hwr : b.wr = bodyWr A.ptrBits sig s) :
    PreW A sig pre stack b := by
  have hvb : argsOf (widthsOf A.ptrBits sig) b = argsOf (widthsOf A.ptrBits sig) s := by
    rw [argsOf_val hall, argsOf_val hall]
    exact args_eq (args_some hall) hm.regs hm.args
  have hbufs : bufsAll A.ptrBits sig b = bufsAll A.ptrBits sig s := by
    simp only [bufsAll, hvb, hl.lists b.mem s.mem]
  obtain ⟨hNA, hRb, hRbNA, hbelow⟩ := moved_regions (stack := stack) hm hTd hs
  have hres := fun a (ha : a ∈ bufsAll A.ptrBits sig s) => h.res a (List.mem_append_left _ ha)
  have hapart : ∀ a ∈ bufsAll A.ptrBits sig s, (belowA s.sp d).Disjoint a.1 :=
    fun a ha => (hres a ha).sub_left hbelow
  refine ⟨hA.wf stack d s b hm (fun r hr => (hapart (r, false)
      (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).symm) h.wf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd, allOf, hbufs, rdOf_snoc]; rfl
  · rw [hwr, allOf, hbufs, wrOf_snoc]; rfl
  · rw [allOf, hbufs]
    have hp := (List.pairwise_append.mp h.pw).1
    refine List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun a ha x hx => ?_⟩
    rw [List.mem_singleton] at hx; subst hx
    exact fun _ => ((hres a ha).sub_left hNA).symm
  · rw [allOf, hbufs]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hres a ha).sub_left hRb
    · rw [List.mem_singleton] at ha; subst ha; exact hRbNA
  · rw [hbufs]; exact h.fit
  · rw [hvb]
    refine hl.preIn _ _ _ (argsOf_len hall s) (fun r hr a ha => ?_) h.pre
    obtain ⟨x, hx, rfl⟩ := regionsOf_mem hr
    exact (hm.mem a fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact fun hb => hapart x hx a hb ha).symm


/-! ## The copy of the stack arguments -/

/-- What the copy of the words `j` to `j + k` leaves: the registers but
`lr`, the regions, `sp` and statics as they were; memory but those words'
destinations, and those destinations holding their sources' words. -/
structure Copied (src j k : Nat) (t t' : State) : Prop where
  sp : t'.sp = t.sp
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  syms : t'.syms = t.syms
  gpr : ∀ r, r ≠ .lr → t'.gpr r = t.gpr r
  frame : Frame [⟨State.addr t.sp + BitVec.ofNat 64 (4 * j), 4 * k⟩] t.mem t'.mem
  words : ∀ i, j ≤ i → i < j + k →
    t'.mem.readW (State.addr t.sp + BitVec.ofNat 64 (4 * i)) 32 =
      t.mem.readW (State.addr t.sp + BitVec.ofNat 64 (src + 4 * i)) 32

/-- The copy of the words `j` to `j + k` of stack arguments at `sp + src` to
`sp`, with `r12 = sp`, below them. -/
theorem copy_wp {src : Nat} : ∀ (k j : Nat) {t : State} {is : List Instr} {Q : State → Prop},
    src + 4 * (j + k) < 4096 → 4 * (j + k) ≤ src → t.sp.toNat + src + 4 * (j + k) ≤ 2 ^ 32 →
    t.gpr .r12 = t.sp →
    (∀ i, j ≤ i → i < j + k → InRegions t.wr (State.addr t.sp + BitVec.ofNat 64 (4 * i)) 4) →
    (∀ i, j ≤ i → i < j + k → InRegions (t.rd ++ t.wr) (State.addr t.sp + BitVec.ofNat 64 (src + 4 * i)) 4) →
    (∀ t', Copied src j k t t' → WP isa (.block is) t' Q) →
    WP isa (.block (copyArgs src j k ++ is)) t Q
  | 0, j, t, is, Q, _, _, _, _, _, _, hk => by
    refine hk t ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun i h₁ h₂ => ?_⟩
    omega
  | k + 1, j, t, is, Q, ho, hd, hn, h12, hw, hr, hk => by
    have hsp := t.sp.isLt
    have aS : State.addr (t.sp + BitVec.ofNat 32 (src + 4 * j)) =
        State.addr t.sp + BitVec.ofNat 64 (src + 4 * j) := addr_add (by omega)
    have aD : State.addr (t.gpr .r12 + BitVec.ofNat 32 (4 * j)) = State.addr t.sp + BitVec.ofNat 64 (4 * j) := by
      rw [h12]; exact addr_add (by omega)
    -- `ldr lr, [sp, #src + 4 j]`
    refine Steps.WP.cons (s' := t.setReg .lr (t.mem.readW (State.addr t.sp + BitVec.ofNat 64 (src + 4 * j)) 32))
      (by simp only [reduceExec, show src + 4 * j < 4096 by omega, ite_true, State.load32, aS,
        hr j (Nat.le_refl _) (by omega), Option.map_some]) ?_
    -- `str lr, [r12, #4 j]`
    refine Steps.wp_str (by omega) (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact aD)
      (hw j (Nat.le_refl _) (by omega)) fun t₁ m₁ => ?_
    rw [RegUpd.gpr_setReg_self, RegUpd.mem_setReg] at m₁
    have hsp₁ : t₁.sp = t.sp := m₁.sp
    have hsep : ∀ i, j + 1 ≤ i → i < j + 1 + k →
        Mem.Sep (State.addr t.sp + BitVec.ofNat 64 (src + 4 * i)) (32 / 8)
          (State.addr t.sp + BitVec.ofNat 64 (4 * j)) (32 / 8) := fun i h₁ h₂ =>
      Offset.sep _ (by omega) (by omega) (by omega)
    refine copy_wp k (j + 1) (t := t₁) (by omega) (by omega) (by rw [hsp₁]; omega)
      (by rw [m₁.gpr, RegUpd.gpr_setReg_of_ne _ _ (by decide), h12, hsp₁])
      (fun i h₁ h₂ => by rw [m₁.wr, hsp₁]; exact hw i (by omega) (by omega))
      (fun i h₁ h₂ => by rw [m₁.wr, m₁.rd, hsp₁]; exact hr i (by omega) (by omega)) fun t' hc => hk t' ?_
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := hc
    rw [hsp₁] at c₆ c₇
    refine ⟨c₁.trans hsp₁, c₂.trans m₁.rd, c₃.trans m₁.wr, c₄.trans m₁.syms, fun r hr => ?_, ?_, fun i h₁ h₂ => ?_⟩
    · rw [c₅ r hr, m₁.gpr, RegUpd.gpr_setReg_of_ne _ _ hr]
    · have f₁ : Frame [⟨State.addr t.sp + BitVec.ofNat 64 (4 * j), 4 * (k + 1)⟩] t.mem t₁.mem := by
        rw [m₁.mem]
        exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega) (by omega)
          (by omega))
      refine f₁.trans (c₆.sub fun r hr => ?_)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩
    · rcases Nat.eq_or_lt_of_le h₁ with heq | hlt
      · subst heq
        rw [c₆.readW (r := ⟨State.addr t.sp + BitVec.ofNat 64 (4 * j), 4⟩) (Region.contains_self _ _)
          (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide),
          m₁.mem, Mem.readW_writeW_self32]
      · rw [c₇ i hlt (by omega), m₁.mem, Mem.readW_writeW_sep (hsep i hlt (by omega)) (by decide)]


/-! ## The wrapper's frames and the body's arguments -/

/-- The state after the wrapper's frames, as the code leaves them: `push
{r10, lr}`, then `wrapBytes k` bytes. -/
abbrev framed (k : Nat) (s : State) : State := allocated (wrapBytes k) (pushed [.r10, .lr] s)

/-- What the wrapper leaves for the call of the body, from its entry state
`s`: its frames, the `k` words of stack arguments copied to the stack
pointer, `n`'s address in `r10`, and the registers but `r10`, `r12` and
`lr` as they were. -/
structure Setup (k : Nat) (n : String) (s c : State) : Prop where
  sp : c.sp = (framed k s).sp
  rd : c.rd = s.rd
  wr : c.wr = (framed k s).wr
  syms : c.syms = s.syms
  gpr : ∀ r, r ≠ .r10 → r ≠ .r12 → r ≠ .lr → c.gpr r = s.gpr r
  r10 : c.gpr .r10 = s.syms n
  frame : Frame [belowA s.sp (8 + wrapBytes k)] s.mem c.mem
  args : ∀ i, i < k → c.mem.readW (State.addr c.sp + BitVec.ofNat 64 (4 * i)) 32 = stackArg s i
  slot0 : c.mem.readW (State.addr s.sp - BitVec.ofNat 64 8) 32 = s.gpr .r10
  slot4 : c.mem.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32 = s.gpr .lr

theorem wrapBytes_ge (k : Nat) : 4 * k ≤ wrapBytes k := by unfold wrapBytes; omega
theorem wrapBytes_le (k : Nat) : wrapBytes k ≤ 4 * k + 4 := by unfold wrapBytes; omega
theorem wrapBytes_mod (k : Nat) : wrapBytes k % 8 = 0 := by unfold wrapBytes; omega

theorem framed_sp {k : Nat} {s : State} :
    (framed k s).sp = s.sp - BitVec.ofNat 32 (8 + wrapBytes k) := by
  show s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 (wrapBytes k) = _
  rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]

/-- The base of the wrapper's frames, `8 + wrapBytes k` bytes below `sp`. -/
abbrev baseL (k : Nat) (s : State) : Addr := State.addr s.sp - BitVec.ofNat 64 (8 + wrapBytes k)

theorem framed_addr {k : Nat} {s : State} (h : 8 + wrapBytes k ≤ s.sp.toNat) :
    State.addr (framed k s).sp = baseL k s := by
  rw [framed_sp, addr_sub' h]

theorem push_addr {k : Nat} {s : State} :
    State.addr s.sp - BitVec.ofNat 64 8 = baseL k s + BitVec.ofNat 64 (wrapBytes k) := by
  rw [Offset.sub_ofNat_eq _ (show 8 ≤ 8 + wrapBytes k by omega), show 8 + wrapBytes k - 8 = wrapBytes k by omega]

theorem arg_addr {k : Nat} {s : State} (x : Nat) :
    State.addr s.sp + BitVec.ofNat 64 x = baseL k s + BitVec.ofNat 64 (8 + wrapBytes k + x) := by
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem stackArg_eq {s : State} {i : Nat} (h : s.sp.toNat + 4 * i < 2 ^ 32) :
    stackArg s i = s.mem.readW (State.addr s.sp + BitVec.ofNat 64 (4 * i)) 32 := by
  simp only [stackArg, stackArgAddr, addr_add h]

theorem pushed_slot0 (s : State) (h : 8 ≤ s.sp.toNat) :
    (pushed [.r10, .lr] s).mem.readW (State.addr s.sp - BitVec.ofNat 64 8) 32 = s.gpr .r10 := by
  show ((s.mem.writeW (State.addr (s.sp - BitVec.ofNat 32 8)) (s.gpr .r10)).writeW
    (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) (s.gpr .lr)).readW _ 32 = _
  rw [show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
    addr_add (by rw [sub_toNat' h]; have := s.sp.isLt; omega), addr_sub' h,
    Mem.readW_writeW_sep (Offset.sep_base _ (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]

theorem pushed_slot4 (s : State) (h : 8 ≤ s.sp.toNat) :
    (pushed [.r10, .lr] s).mem.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32 = s.gpr .lr := by
  show ((s.mem.writeW (State.addr (s.sp - BitVec.ofNat 32 8)) (s.gpr .r10)).writeW
    (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) (s.gpr .lr)).readW _ 32 = _
  rw [show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
    addr_add (by rw [sub_toNat' h]; have := s.sp.isLt; omega), addr_sub' h, Mem.readW_writeW_self32]

theorem framed_wr_mem {k : Nat} {s : State} :
    (⟨State.addr (framed k s).sp, wrapBytes k⟩ : Region) ∈ (framed k s).wr := List.mem_cons_self ..

/-- **The wrapper's setup of the call**: from its frames, the copy of the
stack arguments and `n`'s address in `r10`. -/
theorem setup_wp {k : Nat} {n : String} {s : State} {Q : State → Prop}
    (hroom : 8 + wrapBytes k ≤ s.sp.toNat) (hT : s.sp.toNat + 4 * k ≤ 2 ^ 32) (hk : 8 * k + 16 < 4096)
    (hin : (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd) (hq : ∀ c, Setup k n s c → Q c) :
    WP isa (.block (wrapArgs k n)) (framed k s) Q := by
  have hW := wrapBytes_ge k
  have hW' := wrapBytes_le k
  have hsp := s.sp.isLt
  have hA := framed_addr hroom
  have hfs : (framed k s).sp.toNat = s.sp.toNat - (8 + wrapBytes k) := by rw [framed_sp, sub_toNat' hroom]
  unfold wrapArgs
  refine Steps.wp_addSp (by decide) fun t₀ u₀ => ?_
  rw [BitVec.add_zero] at u₀
  refine copy_wp (src := wrapBytes k + 8) k 0 (t := t₀) (is := [.adrSym .r10 n]) (by omega) (by omega) (by rw [u₀.sp, hfs]; omega) (by rw [u₀.gpr, u₀.sp])
    (fun i _ hi => ⟨_, by rw [u₀.wr]; exact framed_wr_mem, by
      rw [u₀.sp, hA]; exact Offset.contains_base _ (by omega) (by omega)⟩)
    (fun i _ hi => ⟨_, List.mem_append_left _ (by rw [u₀.rd]; exact hin), by
      rw [u₀.sp, hA, show wrapBytes k + 8 + 4 * i = 8 + wrapBytes k + 4 * i by omega, ← arg_addr]
      exact Offset.contains_base _ (by omega) (by omega)⟩) fun t₁ c₁ => ?_
  refine Steps.WP.cons (s' := t₁.setReg .r10 (t₁.syms n)) rfl (WP.block_nil (hq _ ?_))
  obtain ⟨c₁sp, c₁rd, c₁wr, c₁sy, c₁g, c₁f, c₁w⟩ := c₁
  rw [u₀.sp, hA] at c₁f c₁w
  have hpf : Frame [belowA s.sp 8] s.mem (framed k s).mem :=
    pushed_frameA (rs := [.r10, .lr]) (s := s) (by show 8 ≤ _; omega)
  have hcf : Frame [⟨baseL k s, 4 * k⟩] (framed k s).mem t₁.mem := by
    rw [← u₀.mem]; simpa only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add] using c₁f
  have hsub8 : Region.Sub (belowA s.sp 8) (belowA s.sp (8 + wrapBytes k)) := by
    rw [belowA_eq (by omega), belowA_eq hroom]; exact Offset.sub_below _ (by omega) (by omega)
  have hsubC : Region.Sub ⟨baseL k s, 4 * k⟩ (belowA s.sp (8 + wrapBytes k)) := by
    rw [belowA_eq hroom]; exact Offset.sub_below _ (Nat.le_refl _) (by omega)
  have hdC : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8, 4⟩ ⟨baseL k s, 4 * k⟩ := by
    rw [push_addr]; exact Offset.disjoint_base _ (by omega) (by omega)
  have hdC4 : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4, 4⟩ ⟨baseL k s, 4 * k⟩ := by
    rw [push_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact Offset.disjoint_base _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun r h10 h12 hlr => ?_, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [RegUpd.sp_setReg, c₁sp, u₀.sp]
  · rw [RegUpd.rd_setReg, c₁rd, u₀.rd]; rfl
  · rw [RegUpd.wr_setReg, c₁wr, u₀.wr]
  · rw [RegUpd.syms_setReg, c₁sy, u₀.syms]; rfl
  · rw [RegUpd.gpr_setReg_of_ne _ _ h10, c₁g r hlr, u₀.other r h12, allocated_gpr _ _ h12]; rfl
  · rw [RegUpd.gpr_setReg_self, c₁sy, u₀.syms]; rfl
  · rw [RegUpd.mem_setReg]
    exact (hpf.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsub8⟩).trans
      (hcf.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsubC⟩)
  · rw [RegUpd.mem_setReg, RegUpd.sp_setReg, c₁sp, u₀.sp, hA, c₁w i (Nat.zero_le _) (by omega), u₀.mem,
      show wrapBytes k + 8 + 4 * i = 8 + wrapBytes k + 4 * i by omega, ← arg_addr, stackArg_eq (by omega)]
    refine hpf.readW (r := ⟨State.addr s.sp + BitVec.ofNat 64 (4 * i), 4⟩) (Region.contains_self _ _)
      (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    rw [belowA_eq (by omega)]; exact Offset.disjoint_below _ (by omega)
  · rw [RegUpd.mem_setReg, hcf.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hdC) (by decide)]
    exact pushed_slot0 s (by omega)
  · rw [RegUpd.mem_setReg, hcf.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hdC4) (by decide)]
    exact pushed_slot4 s (by omega)


/-- The body's entry state is the wrapper's moved down the stack. -/
theorem moved_of_setup {k : Nat} {n : String} {s c : State} {T : Nat} (hroom : 8 + wrapBytes k ≤ s.sp.toNat)
    (hT : T = 4 * k) (h : Setup k n s c) (rd wr : List Region) :
    Moved (8 + wrapBytes k) T s (c.callEntry.withRegions rd wr) := by
  have hsp := s.sp.isLt
  have hW := wrapBytes_ge k
  have hcs : c.sp.toNat = s.sp.toNat - (8 + wrapBytes k) := by rw [h.sp, framed_sp, sub_toNat' hroom]
  refine ⟨hroom, by rw [State.withRegions_sp, State.callEntry_sp, h.sp, framed_sp], fun r hr => ?_, fun i hi => ?_,
    h.syms, by rw [State.withRegions_mem, State.callEntry_mem]; exact h.frame⟩
  · simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide)]
    exact h.gpr r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  · rw [stackArg_eq (by rw [State.withRegions_sp, State.callEntry_sp, hcs]; omega), State.withRegions_mem,
      State.callEntry_mem, State.withRegions_sp, State.callEntry_sp]
    exact h.args i (by omega)

/-- Memories that differ only in regions apart from `rs'` agree on them. -/
theorem agree_of_frame {rs rs' : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs', ∀ q ∈ rs, r.Disjoint q) : Agree rs' m m' :=
  fun r hr a ha => (hf a fun q hq hq' => hd r hr q hq a ha hq').symm

theorem Agree.symm {rs : List Region} {m m' : Mem} (h : Agree rs m m') : Agree rs m' m :=
  fun r hr a ha => (h r hr a ha).symm

/-- The contract's postcondition, unfolded. -/
theorem post_eq (hA : WrapAbi A sig n) (hall : (widthsOf A.ptrBits sig).all (fun w => w = 32 ∨ w = 64) = true)
    {k : Nat} (s s' : State) :
    (sig.contract A pre post wa k leak).post s s' =
      Curry.apply _ post (argsOf (widthsOf A.ptrBits sig) s) s.mem s'.mem ((abi.ret s').setWidth _) := by
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hA.args]; exact args_some hall
  simp only [Sig.contract, hv, hA.mem, hA.ret]
  rw [← argsOf_val hall]


theorem abi_room {ws : List Nat} {K : Nat} {s : State} (h : abi.wf ws K s) (hK : 0 < K) :
    K ≤ s.sp.toNat ∧ s.sp.toNat + total ws ≤ 2 ^ 32 := by
  simp only [abi] at h
  split at h
  · omega
  · exact ⟨h.1, h.2⟩

/-- The reserved stack, `K` bytes below `sp`. -/
abbrev resR (K : Nat) (s : State) : Region := ⟨State.addr s.sp - BitVec.ofNat 64 K, K⟩

theorem bufs_apart {K : Nat} {s : State} (h : PreW A sig pre K s) :
    ∀ a ∈ bufsAll A.ptrBits sig s, (resR K s).Disjoint a.1 :=
  fun a ha => h.res a (List.mem_append_left _ ha)

theorem lists_apart {K d : Nat} {s : State} (h : PreW A sig pre K s) (hd : d ≤ K) (hr : d ≤ s.sp.toNat) :
    ListsApart A.ptrBits sig d s := fun r hr' =>
  ((bufs_apart h (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr', rfl⟩))).sub_left
    (below_sub hd hr)).symm

theorem rdwr_split {K : Nat} {s : State} (h : PreW A sig pre K s) :
    s.rd = rdOf (bufsAll A.ptrBits sig s) ++ [⟨State.addr s.sp, total (widthsOf A.ptrBits sig)⟩] ∧
      s.wr = wrOf (bufsAll A.ptrBits sig s) := by
  rw [h.rd, h.wr, allOf, rdOf_snoc, wrOf_snoc]; exact ⟨rfl, rfl⟩

theorem popped_gpr_self (r : Reg) (n : Nat) (s : State) :
    (popped r n s).gpr r = s.mem.readW (State.addr s.sp) 32 := RegUpd.gpr_setReg_self _ _ _

theorem exec_ldrSp' {t : Reg} {off : Nat} (s : State) {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.sp + BitVec.ofNat 32 off) = a) (hin : InRegions (s.rd ++ s.wr) a 4) :
    exec (.ldrSp t off) s = some (s.setReg t (s.mem.readW a 32)) := by
  subst ha; simp only [reduceExec, ho, ite_true, State.load32, hin, Option.map_some]

theorem wrOf_mem {l : List (Region × Bool)} {r : Region} (h : r ∈ wrOf l) : (r, true) ∈ l := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb⟩ := List.mem_filter.mp ha
  rwa [show a = (a.1, true) from Prod.ext rfl (by simpa using hb)] at ha

/-- The copy and `adrSym` keep `r12`, and leak only addresses from `sp` and `r12`. -/
private theorem copy_ok (src : Nat) (n : String) : ∀ (k j : Nat), ∀ i ∈ copyArgs src j k ++ ([.adrSym .r10 n] : List Instr),
    clobbers i .r12 = false ∧ ∀ s t : State, VG.Proof.Rsa.Arm.StackBaseEq s t → addrs i s = addrs i t
  | 0, _, i, hi => by
    simp only [copyArgs, List.nil_append, List.mem_singleton] at hi; subst hi
    exact ⟨rfl, fun _ _ _ => rfl⟩
  | k + 1, j, i, hi => by
    simp only [copyArgs, List.cons_append, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact ⟨rfl, fun s t h => by simp only [addrs, h.1]⟩
    · exact ⟨rfl, fun s t h => by simp only [addrs, h.2]⟩
    · exact copy_ok src n k (j + 1) i hi

/-- Two runs of code that keeps `sp` from the start to the end. -/
theorem RelCT.keepSp {P : State → State → Prop} {c : Prog isa} (h : RelCT isa P c fun _ _ => True)
    (hsp : ∀ a b, P a b → a.sp = b.sp) : RelCT isa P c fun a b => a.sp = b.sp := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  exact ⟨(h _ _ _ _ _ _ hp e₁ e₂).1, by show s₁'.sp = s₂'.sp; rw [(Exec.rdwr e₁).2.2, (Exec.rdwr e₂).2.2]; exact hsp _ _ hp⟩

theorem push_r10 {s a : State} (h : isa.push (.push [.r10, .lr]) s = some a) : a = pushed [.r10, .lr] s := by
  have hn : 4 * [Reg.r10, Reg.lr].length ≤ s.sp.toNat := by
    simp only [isa, push] at h; split at h <;> [skip; cases h]
    rename_i hc; exact hc.2
  rw [push_pushed (by decide) hn] at h
  exact (Option.some.inj h).symm

/-- What the wrapper needs: the calling convention and the contract's parts
that read memory as `WrapAbi` and `SigLocal` say, arguments of 32 or 64
bits, `k > 0` words of stack arguments, which make a frame of the model, and
a body with some stack. -/
structure WrapOk (A : Abi isa) (sig : Sig) (n : String) (pre : Curry (sig.words A.ptrBits) (Mem → Prop))
    (post : sig.Post A.ptrBits) (leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))) (k stack : Nat) :
    Prop where
  abi : WrapAbi A sig n
  loc : SigLocal A.ptrBits sig pre post leak
  all : (widthsOf A.ptrBits sig).all (fun w => w = 32 ∨ w = 64) = true
  tk : total (widthsOf A.ptrBits sig) = 4 * k
  k0 : 0 < k
  kb : 8 * k + 16 < 4096
  enc : encodable (BitVec.ofNat 32 (wrapBytes k)) = true
  st0 : 0 < stack

section
variable {k stack : Nat} (hw : WrapOk A sig n pre post leak k stack)
include hw

/-- What the wrapper's precondition gives. -/
theorem entry_facts {s : State} (h : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s) :
    PreW A sig pre (stack + (8 + wrapBytes k)) s ∧ stack + (8 + wrapBytes k) ≤ s.sp.toNat ∧
      s.sp.toNat + 4 * k ≤ 2 ^ 32 := by
  have hp := (preW_iff hw.abi hw.all (by omega) (by rw [hw.tk]; exact Nat.mul_pos (by decide) hw.k0) s).mp h
  obtain ⟨hK, hna⟩ := abi_room (hw.abi.base _ _ _ hp.wf) (by omega)
  exact ⟨hp, hK, by rw [← hw.tk]; exact hna⟩

/-- The body's entry: its precondition, and its regions within the wrapper's. -/
theorem body_entry {s c : State} (h : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s)
    (hS : Setup k n s c) :
    (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre
      (c.callEntry.withRegions (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)) ∧
    Covers (bodyRd A.ptrBits sig s c.sp ++ bodyWr A.ptrBits sig s) (c.rd ++ c.wr) ∧
    Covers (bodyWr A.ptrBits sig s) c.wr := by
  have hW := wrapBytes_ge k
  have hW' := wrapBytes_le k
  obtain ⟨hp, hK, hna⟩ := entry_facts hw h
  have hroom : 8 + wrapBytes k ≤ s.sp.toNat := by omega
  obtain ⟨hrd, hwr⟩ := rdwr_split hp
  have hm := moved_of_setup hroom hw.tk hS (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)
  refine ⟨⟨(preW_iff hw.abi hw.all hw.st0 (by rw [hw.tk]; exact Nat.mul_pos (by decide) hw.k0) _).mpr
    (pre_moved hw.abi hw.loc hw.all (by rw [hw.tk]; omega) (by have := s.sp.isLt; omega) hp hm rfl rfl), ?_⟩, ?_, ?_⟩
  · show (c.callEntry.withRegions _ _).gpr .r10 = c.syms n
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hS.r10, hS.syms]
  · refine Covers.of_sub fun r hr => ?_
    rw [bodyRd, bodyWr, List.mem_append, List.mem_append] at hr
    rw [hS.rd, hS.wr, hrd]
    rcases hr with (hr | hr) | hr
    · exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), 0, (BitVec.add_zero _).symm, by omega⟩
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ framed_wr_mem, 0, by rw [BitVec.add_zero]; exact congrArg State.addr hS.sp, by
        simp only; rw [hw.tk]; omega⟩
    · exact ⟨r, List.mem_append_right _ (.tail _ (.tail _ (by rw [hwr]; exact hr))), 0, (BitVec.add_zero _).symm,
        by omega⟩
  · rw [hS.wr]; exact Covers.of_mem fun r hr => .tail _ (.tail _ (by rw [hwr]; exact hr))

/-- **The wrapper is correct**, from its body's correctness. -/
theorem sigWrap_wp {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre s → ∃ t s', Exec isa body s t s' ∧
      abiPreserved s s' ∧ (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).post s s')
    (hst : armStack body ≤ stack) {s : State}
    (h : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s) :
    WP isa (sigWrap k n bodyN body) s fun s' =>
      abiPreserved s s' ∧ (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).post s s' := by
  have hA := hw.abi
  have hl := hw.loc
  have hall := hw.all
  have hTk := hw.tk
  have hW := wrapBytes_ge k
  have hW' := wrapBytes_le k
  obtain ⟨hp, hK, hna⟩ := entry_facts hw h
  have hsp := s.sp.isLt
  have hroom : 8 + wrapBytes k ≤ s.sp.toNat := by omega
  obtain ⟨hrd, hwr⟩ := rdwr_split hp
  have hin : (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd := by
    rw [hrd, ← hTk]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hBK := bufs_apart hp
  -- The wrapper's frames, in the stack the contract reserves.
  have sPush : Region.Sub ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩ (resR (stack + (8 + wrapBytes k)) s) :=
    Offset.sub_below _ (by omega) (by omega)
  have sAlloc : Region.Sub ⟨baseL k s, wrapBytes k⟩ (resR (stack + (8 + wrapBytes k)) s) :=
    Offset.sub_below _ (by omega) (by omega)
  unfold sigWrap
  refine WP.frame (rs := [.r10, .lr]) (r := .r10) (by decide) (by show 8 ≤ _; omega) (by decide) ?_
  refine WP.seq_iff.mpr ?_
  have hps : (pushed [.r10, .lr] s).sp.toNat = s.sp.toNat - 8 := by
    show (s.sp - BitVec.ofNat 32 8).toNat = _; exact sub_toNat' (by omega)
  refine WP.alloc (s := pushed [.r10, .lr] s) ⟨by have := hw.k0; omega, by have := hw.kb; omega, wrapBytes_mod k,
    hw.enc⟩ (by rw [hps]; omega) ?_
  refine WP.seq_iff.mpr (setup_wp hroom hna hw.kb hin fun c hS => ?_)
  have hm := moved_of_setup hroom hTk hS (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)
  have hcs : c.sp.toNat = s.sp.toNat - (8 + wrapBytes k) := by rw [hS.sp, framed_sp, sub_toNat' hroom]
  have hcA : State.addr c.sp = baseL k s := by rw [hS.sp]; exact framed_addr hroom
  obtain ⟨hpre, hc₁, hc₂⟩ := body_entry hw h hS
  refine WP.callF hv hpre hc₁ hc₂ (by rw [hcs]; omega) fun s' hrd' hwr' hsp' hf' hpres' hpost' => ?_
  intro m u hfm
  -- The slots of `r10` and `lr`, at the base of the first frame.
  have hL0 : State.addr s.sp - BitVec.ofNat 64 8 = baseL k s + BitVec.ofNat 64 (wrapBytes k) := push_addr
  have hL4 : State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = baseL k s + BitVec.ofNat 64 (wrapBytes k + 4) := by
    rw [hL0, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hSlot : ∀ x, x + 4 ≤ 8 → ∀ m₁ m₂ : Mem, Frame [⟨baseL k s, wrapBytes k⟩] m₁ m₂ →
      m₂.readW (baseL k s + BitVec.ofNat 64 (wrapBytes k + x)) 32 =
        m₁.readW (baseL k s + BitVec.ofNat 64 (wrapBytes k + x)) 32 := fun x hx m₁ m₂ hf =>
    hf.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint_base _ (by omega) (by omega)) (by decide)
  have hSub : ∀ x, x + 4 ≤ 8 → Region.Sub ⟨baseL k s + BitVec.ofNat 64 (wrapBytes k + x), 4⟩
      (resR (stack + (8 + wrapBytes k)) s) := fun x hx => by
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, ← hL0]
    exact fun a ha => sPush a (Offset.sub_base _ (by omega) a ha)
  have hCall : ∀ x, x + 4 ≤ 8 → s'.mem.readW (baseL k s + BitVec.ofNat 64 (wrapBytes k + x)) 32 =
      c.mem.readW (baseL k s + BitVec.ofNat 64 (wrapBytes k + x)) 32 := fun x hx =>
    hf'.readW (Region.contains_self _ _) (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact ((hBK _ (wrOf_mem hr)).sub_left (hSub x hx))
      · rw [List.mem_singleton] at hr; subst hr
        rw [belowA_eq (by omega), hcA]; exact Offset.disjoint_below _ (by omega)) (by decide)
  have hAl : (⟨State.addr ((pushed [.r10, .lr] s).sp - BitVec.ofNat 32 (wrapBytes k)), wrapBytes k⟩ : Region) =
      ⟨baseL k s, wrapBytes k⟩ := by rw [← framed_addr hroom]; rfl
  rw [hAl] at hfm
  have v4 : m.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32 = s.gpr .lr := by
    rw [hL4, hSlot 4 (by decide) _ _ hfm, hCall 4 (by decide), ← hL4]; exact hS.slot4
  have v0 : m.readW (State.addr s.sp - BitVec.ofNat 64 8) 32 = s.gpr .r10 := by
    rw [hL0, show wrapBytes k = wrapBytes k + 0 from rfl, hSlot 0 (by decide) _ _ hfm, hCall 0 (by decide),
      ← show wrapBytes k = wrapBytes k + 0 from rfl, ← hL0]; exact hS.slot0
  have hfsp : s'.sp + BitVec.ofNat 32 (wrapBytes k) = s.sp - BitVec.ofNat 32 8 := by
    rw [hsp', hS.sp]; exact BitVec.sub_add_cancel _ _
  have a84 : State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4) =
      State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4 := by
    rw [addr_add (by rw [sub_toNat' (by omega)]; omega), addr_sub' (by omega)]
  have hpw : (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region) ∈ s'.wr.tail := by
    rw [hwr', hS.wr]; exact List.mem_cons_self ..
  have hpc : (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region).Contains
      (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 4 := by
    rw [addr_sub' (show 8 ≤ s.sp.toNat by omega)]; exact Offset.contains_base _ (by decide) (by decide)
  refine Steps.WP.cons (exec_ldrSp' _ (t := .lr) (a := State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4)
    (by decide) (by
      show State.addr (s'.sp + BitVec.ofNat 32 (wrapBytes k) + BitVec.ofNat 32 4) = _
      rw [hfsp]; exact a84)
    ⟨_, List.mem_append_right _ hpw, hpc⟩) (WP.block_nil ?_)
  intro m' u' hfm'
  have hLen : ∀ s₀ : State, (argsOf (widthsOf A.ptrBits sig) s₀).length = (sig.words A.ptrBits).length :=
    argsOf_len hall
  have hargs : argsOf (widthsOf A.ptrBits sig) (c.callEntry.withRegions (bodyRd A.ptrBits sig s c.sp)
      (bodyWr A.ptrBits sig s)) = argsOf (widthsOf A.ptrBits sig) s := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm.regs hm.args
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · dsimp only
    have h12 : r ≠ .r12 := fun e => by subst e; exact absurd hr (by decide)
    by_cases h10 : r = .r10
    · subst h10
      rw [popped_gpr_self, RegUpd.mem_setReg, RegUpd.sp_setReg]
      show m.readW (State.addr (s'.sp + BitVec.ofNat 32 (wrapBytes k))) 32 = _
      rw [hfsp, addr_sub' (by omega)]; exact v0
    · rw [popped_gpr h10]
      by_cases hl : r = .lr
      · subst hl; rw [RegUpd.gpr_setReg_self]; exact v4
      · rw [RegUpd.gpr_setReg_of_ne _ _ hl]
        show s'.gpr r = s.gpr r
        rw [hpres' r hr hl, hS.gpr r h10 h12 hl]
  · show s'.sp + BitVec.ofNat 32 (wrapBytes k) + BitVec.ofNat 32 8 = s.sp
    rw [hfsp]; exact BitVec.sub_add_cancel _ _
  · have hq := hpost'
    simp only [Contract.reg] at hq
    rw [post_eq hA hall, hargs] at hq
    rw [post_eq hA hall]
    have hret : abi.ret { popped .r10 (4 * [Reg.r10, Reg.lr].length)
        ({ freed (wrapBytes k) s' with mem := m, unknowns := u }.setReg .lr
          (m.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32)) with mem := m', unknowns := u' } =
        abi.ret (s'.withRegions (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)) := by
      show _ ++ _ = _ ++ _
      rw [popped_gpr (by decide), popped_gpr (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide),
        RegUpd.gpr_setReg_of_ne _ _ (by decide)]
      rfl
    rw [hret]
    have hdB : ∀ r ∈ regionsOf A.ptrBits sig s.mem (argsOf (widthsOf A.ptrBits sig) s),
        ∀ q ∈ [belowA s.sp (8 + wrapBytes k)], r.Disjoint q := fun r hr q hq => by
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨a, ha, rfl⟩ := regionsOf_mem hr
      exact (hBK a ha).symm.sub_right (below_sub (by omega) hroom)
    have hq₁ := hl.postIn _ _ s.mem _ _ (hLen s) (by
      unfold regionsOf; rw [hl.lists _ s.mem]; exact (agree_of_frame hm.mem hdB).symm) hp.pre hq
    refine hl.postOut _ _ _ _ _ (hLen s) hp.pre ?_ hq₁
    have hpushR : (⟨State.addr (s.sp - BitVec.ofNat 32 (4 * [Reg.r10, Reg.lr].length)),
        4 * [Reg.r10, Reg.lr].length⟩ : Region) = ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩ := by
      show (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region) = _
      rw [addr_sub' (by omega)]
    rw [hpushR] at hfm'
    refine agree_of_frame (rs := [⟨baseL k s, wrapBytes k⟩, ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩])
      ((hfm.mono fun r hr => by simp at hr; simp [hr]).trans (hfm'.mono fun r hr => by simp at hr; simp [hr]))
      fun r hr q hq => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have ha' : a ∈ bufsAll A.ptrBits sig s := List.mem_append_left _ ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (hBK a ha').symm.sub_right sAlloc
    · exact (hBK a ha').symm.sub_right sPush

/-- The wrapper's public data includes the calling convention's. -/
theorem pub_abi {K : Nat} {s₁ s₂ : State} (hp : (sig.contract A pre post wa K leak).pub s₁ s₂) : A.pub s₁ s₂ := by
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hw.abi.args]; exact args_some hw.all
  simp only [Sig.contract, hv] at hp
  cases leak with
  | none => exact hp.1
  | some f => exact hp.1.1

/-- **The body's public data**, in two runs entered from wrapper's states
whose public data agree. -/
theorem pub_body {s₁ s₂ c₁ c₂ : State}
    (h₁ : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s₁)
    (h₂ : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s₂)
    (hp : (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pub s₁ s₂)
    (hS₁ : Setup k n s₁ c₁) (hS₂ : Setup k n s₂ c₂) :
    (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pub
      (c₁.callEntry.withRegions (bodyRd A.ptrBits sig s₁ c₁.sp) (bodyWr A.ptrBits sig s₁))
      (c₂.callEntry.withRegions (bodyRd A.ptrBits sig s₂ c₂.sp) (bodyWr A.ptrBits sig s₂)) := by
  have hA := hw.abi
  have hl := hw.loc
  have hall := hw.all
  have hW := wrapBytes_ge k
  obtain ⟨hp₁, hK₁, -⟩ := entry_facts hw h₁
  obtain ⟨hp₂, hK₂, -⟩ := entry_facts hw h₂
  have hm₁ := moved_of_setup (by omega) hw.tk hS₁ (bodyRd A.ptrBits sig s₁ c₁.sp) (bodyWr A.ptrBits sig s₁)
  have hm₂ := moved_of_setup (by omega) hw.tk hS₂ (bodyRd A.ptrBits sig s₂ c₂.sp) (bodyWr A.ptrBits sig s₂)
  have hApub := pub_abi hw hp
  generalize hb₁ : c₁.callEntry.withRegions (bodyRd A.ptrBits sig s₁ c₁.sp) (bodyWr A.ptrBits sig s₁) = b₁ at hm₁
  generalize hb₂ : c₂.callEntry.withRegions (bodyRd A.ptrBits sig s₂ c₂.sp) (bodyWr A.ptrBits sig s₂) = b₂ at hm₂
  have ha₁ : argsOf (widthsOf A.ptrBits sig) b₁ = argsOf (widthsOf A.ptrBits sig) s₁ := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm₁.regs hm₁.args
  have ha₂ : argsOf (widthsOf A.ptrBits sig) b₂ = argsOf (widthsOf A.ptrBits sig) s₂ := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm₂.regs hm₂.args
  have hag : ∀ {s b : State}, PreW A sig pre (stack + (8 + wrapBytes k)) s → Moved (8 + wrapBytes k)
      (total (widthsOf A.ptrBits sig)) s b →
      Agree (regionsOf A.ptrBits sig b.mem (argsOf (widthsOf A.ptrBits sig) s)) b.mem s.mem := by
    intro s b hp hm
    unfold regionsOf; rw [hl.lists _ s.mem]
    exact (agree_of_frame hm.mem fun r hr q hq => by
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨a, ha, rfl⟩ := regionsOf_mem hr
      exact (bufs_apart hp a ha).symm.sub_right (below_sub (by omega) hm.room)).symm
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hA.args]; exact args_some hall
  refine ⟨?_, by rw [hm₁.syms, hm₂.syms]; exact hA.core _ _ hApub⟩
  have hp' := hp
  simp only [Sig.contract, hv, hA.mem] at hp' ⊢
  simp only [← argsOf_val hall] at hp' ⊢
  rw [ha₁, ha₂]
  obtain ⟨p₁, p₂, -⟩ := hp'
  refine ⟨?_, p₂, fun r hr => by rw [hl.descs] at hr; exact absurd hr List.not_mem_nil⟩
  have hAb := hA.pub _ _ _ _ _ hm₁ hm₂ (lists_apart hp₁ (by omega) hm₁.room) (lists_apart hp₂ (by omega) hm₂.room)
    hApub
  cases leak with
  | none => exact hAb
  | some f =>
    refine ⟨hAb, ?_⟩
    rw [hl.leak f rfl _ b₁.mem s₁.mem (argsOf_len hall s₁) (hag hp₁ hm₁) hp₁.pre,
      hl.leak f rfl _ b₂.mem s₂.mem (argsOf_len hall s₂) (hag hp₂ hm₂) hp₂.pre]
    exact p₁.2

/-- **The wrapper is constant time**, from its body's correctness and constant time. -/
theorem sigWrap_ct {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre s → ∃ t s', Exec isa body s t s' ∧
      abiPreserved s s' ∧ (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).post s s')
    (hct : ConstantTime isa (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre
      (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pub body) :
    ConstantTime isa (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre
      (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pub (sigWrap k n bodyN body) := by
  have hpsp : ∀ {s₁ s₂ : State}, (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pub s₁ s₂ →
      s₁.sp = s₂.sp := fun hp => hw.abi.pubSp _ _ (pub_abi hw hp)
  -- The setup and the call, from the frames of two entries.
  have inner : ∀ σ₁ σ₂, (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre σ₁ →
      (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre σ₂ →
      (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pub σ₁ σ₂ →
      RelCT isa (fun a b => a = framed k σ₁ ∧ b = framed k σ₂) (.seq (.block (wrapArgs k n)) (.call bodyN body))
        fun _ _ => True := by
    intro σ₁ σ₂ h₁ h₂ hp
    obtain ⟨hp₁, hK₁, hn₁⟩ := entry_facts hw h₁
    obtain ⟨hp₂, hK₂, hn₂⟩ := entry_facts hw h₂
    have hW := wrapBytes_ge k
    have hin : ∀ {s : State}, PreW A sig pre (stack + (8 + wrapBytes k)) s →
        (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd := fun hp => by
      rw [(rdwr_split hp).1, ← hw.tk]; exact List.mem_append_right _ (List.mem_singleton_self _)
    refine RelCT.seq (R := fun c₁ c₂ : State => c₁.sp = c₂.sp ∧ Setup k n σ₁ c₁ ∧ Setup k n σ₂ c₂) ?_ ?_
    · refine ((Proof.Rsa.Arm.setupBlock_ct _ (fun i hi => (copy_ok _ n k 0 i hi).1)
        (fun i hi => (copy_ok _ n k 0 i hi).2)).mono (P' := fun a b => a = framed k σ₁ ∧ b = framed k σ₂)
        (fun a b h => by rw [h.1, h.2, framed_sp, framed_sp, hpsp hp])
        fun _ _ h => h).wp (F₁ := Setup k n σ₁) (F₂ := Setup k n σ₂) fun a b h => ⟨?_, ?_⟩
      · rw [h.1]; exact setup_wp (by omega) hn₁ hw.kb (hin hp₁) fun _ h => h
      · rw [h.2]; exact setup_wp (by omega) hn₂ hw.kb (hin hp₂) fun _ h => h
    · refine RelCT.callEx hv hct fun c₁ c₂ h => ⟨_, _, _, _, (body_entry hw h₁ h.2.1).1, (body_entry hw h₂ h.2.2).1,
        pub_body hw h₁ h₂ hp h.2.1 h.2.2, (body_entry hw h₁ h.2.1).2.1, (body_entry hw h₁ h.2.1).2.2,
        (body_entry hw h₂ h.2.2).2.1, (body_entry hw h₂ h.2.2).2.2⟩
  unfold sigWrap
  refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.frame (fun s₁ s₂ h => hpsp h.2.2) ?_)
  refine RelCT.seq (R := fun a b : State => a.sp = b.sp) ?_ ((VG.Proof.Bignum.Arm.stackLoads_ct [(.lr, 4)]).mono
    (fun _ _ h => h) fun _ _ _ => trivial)
  refine RelCT.keepSp (RelCT.allocFrame ?_) fun a b ⟨s₁, s₂, hp, pa, pb⟩ => by
    rw [push_r10 pa, push_r10 pb, pushed_sp, pushed_sp, hpsp hp.2.2]
  intro a b t₁ t₂ a' b' ⟨p₁, p₂, ⟨σ₁, σ₂, ⟨h₁, h₂, hp⟩, e₁, e₂⟩, ha, hb⟩ x₁ x₂
  rw [push_r10 e₁] at ha
  rw [push_r10 e₂] at hb
  exact inner σ₁ σ₂ h₁ h₂ hp _ _ _ _ _ _ ⟨ha, hb⟩ x₁ x₂


/-- The wrapper meets the body's contract, with its own frames' bytes more of
stack, from the body's (`hv`, `hct`) and a state that meets it (`sat`). -/
theorem sigWrap_verified {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre s → ∃ t s', Exec isa body s t s' ∧
      abiPreserved s s' ∧ (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).post s s')
    (hct : ConstantTime isa (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pre
      (Contract.reg n .r10 (sig.contract A pre post wa stack leak)).pub body)
    (hst : armStack body ≤ stack)
    (sat : ∃ s, (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak).pre s) :
    Verified target (sigWrap k n bodyN body) (sig.contract A pre post wa (stack + (8 + wrapBytes k)) leak) :=
  ⟨fun _ h => let ⟨t, s', e, ha, hq⟩ := sigWrap_wp hw hv hst h; ⟨t, s', e, ha, hq⟩, sigWrap_ct hw hv hct, sat⟩

end

/-- The wrapper's stack: the body's, its frame's and its own two words. -/
theorem armStack_sigWrap (k : Nat) (n bodyN : String) (body : Prog isa) :
    armStack (sigWrap k n bodyN body) = armStack body + wrapBytes k + 8 := by
  simp only [sigWrap, armStack, Nat.max_zero, Nat.zero_max, List.length_cons, List.length_nil]

/-- The public data of a contract that also makes `n`'s address public. -/
theorem pub_withFns {sig : Sig} {n : String} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract (abi.withFns [n]) pre post wa stack leak).pub s₁ s₂) :
    (sig.contract abi pre post wa stack leak).pub s₁ s₂ ∧ s₁.syms n = s₂.syms n := by
  cases leak with
  | none =>
    simp only [Sig.contract, Abi.withFns] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨⟨h.1.1, h.2⟩, syms_of_fnAddr (h.1.2 n (List.mem_singleton_self _))⟩
  | some f =>
    simp only [Sig.contract, Abi.withFns] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, syms_of_fnAddr (h.1.1.2 n (List.mem_singleton_self _))⟩

/-- The public data of a contract with tables that also makes `n`'s address
public. -/
theorem pub_withFnsT {sig : Sig} {n : String} {t : String × List FnTable} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract ((abi.withFns [n]).withTables sig (t :: ts)) pre post wa stack leak).pub s₁ s₂) :
    (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak).pub s₁ s₂ ∧ s₁.syms n = s₂.syms n := by
  cases leak with
  | none =>
    simp only [Sig.contract, Abi.withFns, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, syms_of_fnAddr (h.1.1.2 n (List.mem_singleton_self _))⟩
  | some f =>
    simp only [Sig.contract, Abi.withFns, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, syms_of_fnAddr (h.1.1.1.2 n (List.mem_singleton_self _))⟩

/-- Parameters without lists of slices or tables, whose arguments name no
region but their buffers. -/
def noLists : List (String × Param) → Bool
  | [] => true
  | (_, .slices ..) :: _ => false
  | (_, .table _) :: _ => false
  | _ :: ps => noLists ps

theorem lists_nil (pb : Nat) (m : Mem) : ∀ (ps : List (String × Param)) (vs : List (BitVec 64)),
    noLists ps = true → Sig.lists pb m ps vs = []
  | [], _, _ => rfl
  | (_, .int ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact lists_nil pb m ps vs h
  | (_, .array ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact lists_nil pb m ps vs h
  | (_, .slice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
    · rfl
    · rfl
    · exact lists_nil pb m ps vs h
  | (_, .inOutSlice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact lists_nil pb m ps vs h
  | (_, .slices ..) :: _, _, h => by simp only [noLists, Bool.false_eq_true] at h
  | (_, .table _) :: _, _, h => by simp only [noLists, Bool.false_eq_true] at h

theorem descs_nil (pb : Nat) : ∀ (ps : List (String × Param)) (vs : List (BitVec 64)),
    noLists ps = true → Sig.descs pb ps vs = []
  | [], _, _ => rfl
  | (_, .int ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact descs_nil pb ps vs h
  | (_, .array ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact descs_nil pb ps vs h
  | (_, .slice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
    · rfl
    · rfl
    · exact descs_nil pb ps vs h
  | (_, .inOutSlice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact descs_nil pb ps vs h
  | (_, .slices ..) :: _, _, h => by simp only [noLists, Bool.false_eq_true] at h
  | (_, .table _) :: _, _, h => by simp only [noLists, Bool.false_eq_true] at h

/-- A buffer's bytes agree where the regions of the arguments do. -/
theorem Agree.buf {pb : Nat} {sig : Sig} {m m' : Mem} {vs : List (BitVec 64)}
    (h : Agree (regionsOf pb sig m vs) m m') {b : Region × Bool} (hb : b ∈ Sig.bufs sig.params vs) :
    ∀ a, b.1.Contains a 1 → m a = m' a :=
  h b.1 (List.mem_append_left _ (List.mem_map_of_mem hb))

/-! ## Tables of functions

A table parameter's region is among `Sig.lists` whatever the memory, so a
wrapper whose stack is apart from the lists leaves every table its caller
holds where it was (`held_moved`): `WrapAbi.withTables`. -/

theorem table_mem_lists {pb : Nat} {m : Mem} {x : String} {I : TableIface} :
    ∀ (ps : List (String × Param)) (vs : List (BitVec 64)) (k : Nat),
      ps.lookup x = some (.table I) → Sig.wordIndex ps x = some k →
      (ps.flatMap fun p => p.2.words 64).length ≤ vs.length →
      Sig.tableRegion pb (vs.getD k 0) I.words ∈ Sig.lists pb m ps vs
  | [], _, _, h, _, _ => by simp at h
  | (y, p) :: ps, vs, k, hl, hk, hlen => by
    by_cases hy : y = x
    · subst hy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      simp only [Sig.wordIndex, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      match vs, hlen with
      | v :: vs, _ => simp [Sig.lists]
    · have hxy : (x == y) = false := by simpa using Ne.symm hy
      simp only [List.lookup, hxy] at hl
      simp only [Sig.wordIndex, hy, ↓reduceIte, Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      simp only [List.flatMap_cons, List.length_append] at hlen
      cases p with
      | int ty b =>
        have e : (Param.words 64 (.int ty b)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact table_mem_lists ps vs k' hl hk' (by omega)
      | array w e n =>
        have e : (Param.words 64 (.array w e n)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact table_mem_lists ps vs k' hl hk' (by omega)
      | slice w e l =>
        have e : (Param.words 64 (.slice w e l)).length = 2 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact table_mem_lists ps vs k' hl hk' (by omega)
      | slices e c =>
        have e : (Param.words 64 (.slices e c)).length = 2 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (table_mem_lists ps vs k' hl hk' (by omega)))
      | table J =>
        have e : (Param.words 64 (.table J)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact List.mem_cons_of_mem _ (table_mem_lists ps vs k' hl hk' (by omega))
      | inOutSlice e d l =>
        have e : (Param.words 64 (.inOutSlice e d l)).length = 3 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact table_mem_lists ps vs k' hl hk' (by omega)

theorem param_words_length (p : Param) (w w' : Nat) : (p.words w).length = (p.words w').length := by
  cases p <;> rfl

theorem flatMap_words_length (ps : List (String × Param)) (w w' : Nat) :
    (ps.flatMap fun q => q.2.words w).length = (ps.flatMap fun q => q.2.words w').length := by
  induction ps with
  | nil => rfl
  | cons q ps ih => simp only [List.flatMap_cons, List.length_append, ih, param_words_length q.2 w w']

/-- Each table of `ts` is a parameter of `sig` of an interface whose words
hold all of the table's. -/
def TablesFit (sig : Sig) (ts : List (String × List FnTable)) : Prop :=
  ∀ t ∈ ts, ∃ I, sig.params.lookup t.1 = some (.table I) ∧ ∀ T ∈ t.2, T.fns.length + T.data.length ≤ I.words

theorem fnAddr_moved {d T : Nat} {s b : State} (hm : Moved d T s b) (f : String) :
    isa.fnAddr b f = isa.fnAddr s f := by
  show (b.syms f).setWidth 64 = (s.syms f).setWidth 64
  rw [hm.syms]

theorem words_moved {d T : Nat} {s b : State} (hm : Moved d T s b) (F : FnTable) :
    F.words isa b = F.words isa s := by
  show F.fns.map (isa.fnAddr b) ++ F.data = F.fns.map (isa.fnAddr s) ++ F.data
  rw [funext (fnAddr_moved hm)]

/-- `s` holds a table of `ts` iff `b` does, if `b` is `s` moved down the
stack and `sig`'s lists are apart from where it moved. -/
theorem held_moved {sig : Sig} {ts : List (String × List FnTable)} (hT : TablesFit sig ts) {d : Nat}
    {s b : State} (hm : Moved d (total (widthsOf 32 sig)) s b) (hl : ListsApart 32 sig d s)
    {vals : State → List (BitVec 64)} (hv : abi.args (widthsOf 32 sig) = some vals)
    {t : String × List FnTable} (ht : t ∈ ts) {p : Addr}
    (hp : (Sig.wordIndex sig.params t.1).map (fun k => (vals s).getD k 0) = some p)
    {F : FnTable} (hF : F ∈ t.2) :
    Abi.tableHeld 32 s.mem p (F.words isa s) ↔ Abi.tableHeld 32 b.mem p (F.words isa b) := by
  obtain ⟨I, hI, hw⟩ := hT t ht
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hall : (widthsOf 32 sig).all (fun w => w = 32 ∨ w = 64) = true := by
    simp only [abi] at hv; split at hv
    · next h => exact h
    · cases hv
  have hlen : (sig.params.flatMap fun q => q.2.words 64).length ≤ (vals s).length := by
    rw [← argsOf_eq hv, argsOf_len hall, flatMap_words_length _ 64 32]; exact Nat.le_refl _
  have hr := table_mem_lists (pb := 32) (m := s.mem) sig.params (vals s) k hI hk hlen
  have hag : Agree [Sig.tableRegion 32 ((vals s).getD k 0) I.words] s.mem b.mem :=
    agree_of_frame hm.mem fun r hr' q hq => by
      rw [List.mem_singleton] at hr' hq; subst hr' hq
      exact hl _ (by rw [argsOf_eq hv]; exact hr)
  rw [words_moved hm]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [Mem.readW_congr (m' := b.mem) fun j hj => ?_]
  refine hag _ List.mem_cons_self _ ?_
  have hi' : i < F.fns.length + F.data.length := by
    simpa only [FnTable.words, List.length_append, List.length_map] using hi
  have hj' : j < 4 := hj
  show ((_ : Addr) - (vals s).getD k 0).toNat + 1 ≤ I.words * (32 / 8)
  rw [show ((vals s).getD k 0 + BitVec.ofNat 64 (32 / 8 * i) + BitVec.ofNat 64 j) - (vals s).getD k 0 =
    BitVec.ofNat 64 (32 / 8 * i) + BitVec.ofNat 64 j by bv_omega]
  have := hw F hF
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 := Nat.mod_le (32 / 8 * i) (2 ^ 64)
  have e2 := Nat.mod_le j (2 ^ 64)
  have e3 := Nat.mod_le ((32 / 8 * i) % 2 ^ 64 + j % 2 ^ 64) (2 ^ 64)
  omega

theorem WrapAbi.withTables {A : Abi isa} {sig : Sig} {n : String} (hA : WrapAbi A sig n)
    {ts : List (String × List FnTable)} (hT : TablesFit sig ts) : WrapAbi (A.withTables sig ts) sig n := by
  match ts, hT with
  | [], _ => exact hA
  | t :: ts, hT =>
  have hp : A.ptrBits = 32 := hA.ptrBits
  have hargs := hA.args
  have hmem := hA.mem
  refine ⟨hA.ptrBits, hA.args, hA.argArea, hA.reserved, hA.mem, hA.rd, hA.wr, hA.ret, hA.aligns,
    fun ws k s h => hA.base ws k s h.1, fun s₁ s₂ h => hA.pubSp s₁ s₂ h.1, fun s₁ s₂ h => hA.core s₁ s₂ h.1,
    fun stack d s b hm hl h => ?_, fun d s₁ s₂ b₁ b₂ m₁ m₂ l₁ l₂ h => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h
    refine ⟨hA.wf stack d s b hm hl h0, ?_, ?_⟩
    · revert h1 hm hl
      show ∀ _ : Moved d (total (widthsOf A.ptrBits sig)) s b, ListsApart A.ptrBits sig d s → _ → _
      rw [hp, hargs]
      intro hm hl h1
      split at h1
      · exact h1.elim
      · next vals hv =>
        rw [show (A.withTables sig (t :: ts)).ptrBits = 32 from hp] at hv
        intro u hu
        obtain ⟨q, hq, F, hF, hh⟩ := h1 u hu
        have e := args_eq hv hm.regs hm.args
        refine ⟨q, by rw [e]; exact hq, F, hF, ?_⟩
        rw [hmem, ← held_moved hT hm hl hv hu hq hF, ← hmem]; exact hh
    · simpa only [hm.syms] using h2
  · obtain ⟨h0, h1, h2⟩ := h
    refine ⟨hA.pub d s₁ s₂ b₁ b₂ m₁ m₂ l₁ l₂ h0, fun f hf => ?_, ?_⟩
    · rw [fnAddr_moved m₁, fnAddr_moved m₂]; exact h1 f hf
    · revert h2 m₁ m₂ l₁ l₂
      show ∀ _ : Moved d (total (widthsOf A.ptrBits sig)) s₁ b₁, ∀ _ : Moved d (total (widthsOf A.ptrBits sig)) s₂ b₂,
        ListsApart A.ptrBits sig d s₁ → ListsApart A.ptrBits sig d s₂ → _ → _
      rw [hp, hargs]
      intro m₁ m₂ l₁ l₂ h2
      split at h2
      · exact h2.elim
      · next vals hv =>
        intro u hu p₁ p₂ hp₁ hp₂ F hF
        have e₁ := args_eq hv m₁.regs m₁.args
        have e₂ := args_eq hv m₂.regs m₂.args
        rw [e₁] at hp₁; rw [e₂] at hp₂
        rw [hmem, hmem, ← held_moved hT m₁ l₁ hv hu hp₁ hF, ← held_moved hT m₂ l₂ hv hu hp₂ hF, ← hmem, ← hmem]
        exact h2 u hu p₁ p₂ hp₁ hp₂ F hF

/-- Whether no parameter is a list of slices (tables may be). -/
def noSlices : List (String × Param) → Bool
  | [] => true
  | (_, .slices ..) :: _ => false
  | _ :: ps => noSlices ps

theorem lists_indep (pb : Nat) (m m' : Mem) : ∀ (ps : List (String × Param)) (vs : List (BitVec 64)),
    noSlices ps = true → Sig.lists pb m ps vs = Sig.lists pb m' ps vs
  | [], _, _ => rfl
  | (_, .int ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact lists_indep pb m m' ps vs h
  | (_, .array ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact lists_indep pb m m' ps vs h
  | (_, .table _) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => simp only [Sig.lists, lists_indep pb m m' ps vs h]
  | (_, .slice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
    · rfl
    · rfl
    · exact lists_indep pb m m' ps vs h
  | (_, .inOutSlice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact lists_indep pb m m' ps vs h
  | (_, .slices ..) :: _, _, h => by simp only [noSlices, Bool.false_eq_true] at h

theorem descs_nil' (pb : Nat) : ∀ (ps : List (String × Param)) (vs : List (BitVec 64)),
    noSlices ps = true → Sig.descs pb ps vs = []
  | [], _, _ => rfl
  | (_, .int ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact descs_nil' pb ps vs h
  | (_, .array ..) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact descs_nil' pb ps vs h
  | (_, .table _) :: ps, vs, h => by
    cases vs with
    | nil => rfl
    | cons _ vs => exact descs_nil' pb ps vs h
  | (_, .slice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
    · rfl
    · rfl
    · exact descs_nil' pb ps vs h
  | (_, .inOutSlice ..) :: ps, vs, h => by
    rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact descs_nil' pb ps vs h
  | (_, .slices ..) :: _, _, h => by simp only [noSlices, Bool.false_eq_true] at h

end VG.Proof.Arm.SigWrap
