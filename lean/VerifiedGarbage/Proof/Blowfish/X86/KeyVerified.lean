module

public import VerifiedGarbage.Proof.Blowfish.X86.KeyMain
public import VerifiedGarbage.Proof.Blowfish.X86.Lit
public import VerifiedGarbage.Proof.Framework.X86.Taint
public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86.StackScratchConsts
public import VerifiedGarbage.Spec.Blowfish.Contract
public import VerifiedGarbage.Proof.Blowfish.Scratch
import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Blowfish on x86 (32-bit): key expansion's contract

`keyX n st`: key expansion with a working space of `n` 64-bit words as the
fourth argument, `st` bytes of stack and the table of the initial schedule,
as the proofs of the two functions (the baseline's and that over the block
function by `pshufb`) state it. It implies the contract generated from the
signature (`key_implies`), and `τK` is its taint once the code has the
table's address (`τK_agree`, `expandKeyWith_ct`).
-/

@[expose] public section

namespace VG.Proof.Blowfish.X86

open VG VG.X86 VG.Impl.Blowfish.X86 VG.Spec.Blowfish VG.Proof.Blowfish

/-- `vg_blowfish_expand_key` with `scratch: *mut [u64; n]`. -/
def keySig (n : Nat) : Sig where
  params := [("key", .slice false .u8 "key_len"), ("schedule", .array true .u8 4168),
    ("scratch", .array true .u64 n)]

/-- `expandKeyContract` with the table of the initial schedule, whatever `scratch` is. -/
def keyScratch (n st : Nat) : Contract isa :=
  (keySig n).contract (X86.abi.withConsts initConsts)
    (pre := fun key keyLen schedule _scratch => expandKeyPre X86.abi.ptrBits key keyLen schedule)
    (post := fun key keyLen schedule _scratch => expandKeyPost X86.abi.ptrBits key keyLen schedule)
    (stack := st)

/-- The facts of the precondition: key expansion's (`KeyPre`), and the `st`
bytes below the stack pointer apart from everything. -/
structure KeyXPre (n st : Nat) (s : State) : Prop where
  pre : KeyPre s (n * 8)
  lo : st ≤ (s.gpr .esp).toNat
  stK : (below (s.gpr .esp) st).Disjoint (keyR s)
  stS : (below (s.gpr .esp) st).Disjoint (kSchR s)
  stB : (below (s.gpr .esp) st).Disjoint (kBufR s (n * 8))
  stT : (below (s.gpr .esp) st).Disjoint (tblR s)

def keyX (n st : Nat) : Contract isa where
  pre := KeyXPre n st
  post s s' := scheduleAt s'.mem ((arg s 2).setWidth 64) =
    expandKey (bytesAt s.mem ((arg s 0).setWidth 64) (arg s 1).toNat)
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ (∀ i < 4, arg s₁ i = arg s₂ i) ∧ s₁.syms initSym = s₂.syms initSym

/-! ## Taint -/

/-- The taint of key expansion once the table's address is in `eax`
(`expandKeyFrom`): `eax` and the stack pointer, and the schedule and the working space, the writable regions, at the arguments 12 and 16
bytes up; `st` bytes of stack. -/
def τK (n st : Nat) : VG.X86.Taint.T :=
  { regs := .ofList [.esp, .eax], flags := false, lens := [4168, n * 8], argLen := 20, argBases := [(12, 0), (16, 1)],
    room := st }

theorem τK_wf {n st : Nat} {s : State} (h : KeyXPre n st s) : VG.X86.Taint.Wf (τK n st) s := by
  have hwr := h.pre.wr
  have fsp := h.pre.fsp
  refine VG.X86.Taint.Wf.entryRoom rfl ⟨fun _ => ⟨?_, ?_, ?_⟩,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => ⟨fsp, ?_⟩, ?_⟩ ?_
  · rw [hwr]
    exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
  · simp only [hwr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨h.pre.sb, fun _ h => h.elim⟩
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only [BitVec.toNat_setWidth]
    · have := h.pre.fSch; omega_arith
    · have := h.pre.fBuf; omega_arith
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [fsp]) h.pre.rs h.pre.as
    · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [fsp]) h.pre.rb h.pre.ab
  · intro p hp
    simp only [τK, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by show _ ≤ 20; decide, ?_⟩ <;>
      simp [VG.X86.Taint.region, hwr, addr, arg, argAddr]
  · intro _
    refine ⟨h.lo, fun r hr => ?_⟩
    have e : (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 st = (s.gpr .esp - BitVec.ofNat 32 st).setWidth 64 :=
      (VG.X86.Taint.sub_setWidth h.lo).symm
    change (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 st, st⟩ : Region).Disjoint r
    rw [e]
    simp only [hwr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [h.stS, h.stB]

/-- `keyX` once the table's address is in `eax`. -/
def KeyFromPre (n st : Nat) (s : State) : Prop := KeyXPre n st s ∧ s.gpr .eax = s.syms initSym

theorem τK_agree {n st : Nat} {s t : State} (hs : KeyFromPre n st s) (ht : KeyFromPre n st t)
    (hp : (keyX n st).pub s t) : VG.X86.Taint.Agree (τK n st) s t := by
  obtain ⟨sp, args, sy⟩ := hp
  obtain ⟨hs, as⟩ := hs
  obtain ⟨ht, at'⟩ := ht
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, τK_wf hs, τK_wf ht,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [τK, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact sp
    · rw [as, at', sy]
  · rw [hs.pre.wr, ht.pre.wr, kSchR, kSchR, kBufR, kBufR, args 2 (by decide), args 3 (by decide)]
  · simp only [τK] at hk
    rw [show VG.X86.Taint.depth (τK n st).stk = 0 from rfl, Nat.zero_add]
    rw [VG.X86.Taint.argByte_eq hs.pre.fsp h4 hk, VG.X86.Taint.argByte_eq ht.pre.fsp h4 hk,
      Mem.readW_byte s.mem _ (Nat.mod_lt _ (by decide)),
      Mem.readW_byte t.mem _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (args ((k - 4) / 4) (by omega_using [hk]))

/-- The address of the table leaves the precondition as it was. -/
theorem KeyXPre.sym {n st : Nat} (h4 : 4 ≤ st) {s u : State} (h : KeyXPre n st s) (P : SymAddrPost initSym s u) :
    KeyFromPre n st u := by
  have hlo := Nat.le_trans h4 h.lo
  have ea := symArg P hlo h.pre.fsp
  have esp : u.gpr .esp = s.gpr .esp := P.gpr _ (by decide)
  have e0 := ea 0 (by decide)
  have e1 := ea 1 (by decide)
  have e2 := ea 2 (by decide)
  have e3 := ea 3 (by decide)
  refine ⟨⟨h.pre.sym P hlo (h.stT.sub_left fun _ hx => Scrub.below_sub h4 h.lo hx), ?_, ?_, ?_, ?_, ?_⟩,
    by rw [P.addr, P.syms]⟩
  · rw [esp]; exact h.lo
  · rw [esp, keyR, e0, e1]; exact h.stK
  · rw [esp, kSchR, e2]; exact h.stS
  · rw [esp, kBufR, e3]; exact h.stB
  · rw [esp, tblR, P.syms]; exact h.stT

/-- Key expansion is constant time if it is once it has the table's address. -/
theorem expandKeyWith_ct {n st : Nat} (h4 : 4 ≤ st) {blk : Prog isa}
    (h : ConstantTime isa (KeyFromPre n st) (keyX n st).pub (expandKeyFrom blk)) :
    ConstantTime isa (keyX n st).pre (keyX n st).pub (expandKeyWith blk) := by
  intro s t tr₁ tr₂ s' t' hs ht hp e₁ e₂
  have ls := Nat.le_trans h4 hs.lo
  have lt := Nat.le_trans h4 ht.lo
  unfold expandKeyWith at e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  obtain ⟨_, u, ea, P⟩ := symFrame_ok initSym s ls
  obtain ⟨_, v, eb, Q⟩ := symFrame_ok initSym t lt
  obtain ⟨-, rfl⟩ := Exec.det a₁ ea
  obtain ⟨-, rfl⟩ := Exec.det a₂ eb
  rw [symFrame_trace ls a₁, symFrame_trace lt a₂, hp.1]
  congr 1
  refine h _ _ _ _ _ _ (hs.sym h4 P) (ht.sym h4 Q) ⟨?_, fun i hi => ?_, ?_⟩ b₁ b₂
  · rw [P.gpr _ (by decide), Q.gpr _ (by decide)]; exact hp.1
  · rw [symArg P ls hs.pre.fsp i hi, symArg Q lt ht.pre.fsp i hi]; exact hp.2.1 i hi
  · rw [P.syms, Q.syms]; exact hp.2.2

/-! ## The generated contract -/

theorem initConsts_eq : initConsts = [(initSym, Impl.Blowfish.initWords)] := rfl

theorem initWords_length : Impl.Blowfish.initWords.length = 521 := by simp [Impl.Blowfish.initWords]

theorem key_implies_pre {n st : Nat} (hn : 8 ≤ n) (hst : 0 < st) (s : State) (h : (keyScratch n st).pre s) :
    (keyX n st).pre s := by
  obtain ⟨k, rfl⟩ : ∃ k, st = k + 1 := ⟨st - 1, by omega_arith⟩
  sig_pre [keyScratch, keySig, expandKeyPre, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, initConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, initWords_length] at h
  obtain ⟨h4, hsp, hdrop, held, fitT, dTw, -, dTB, -, htake, hwr, dkK, dkS, dKS, dKA, dSA, -, dRK, dRS, -, dBk, dBK,
    dBS, -, fk, fK, fS, hv⟩ := h
  have be : below (s.gpr .esp) (k + 1) = ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (k + 1), k + 1⟩ := by
    simp only [below, Taint.sub_setWidth h4]
  have hrd : s.rd = [keyR s, argR s, tblR s] := by
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, htake, hdrop]; rfl
  have mK : kSchR s ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have mS : kBufR s (n * 8) ∈ s.wr := by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨⟨hrd, hwr, dkK, dkS, dKS, dKA.symm, dSA.symm, dRK, dRS, fk, fK, fS, hsp, hv, by omega_arith, fitT, held,
    dTw _ mK, dTw _ mS⟩, h4, by rw [be]; exact dBk, by rw [be]; exact dBK, by rw [be]; exact dBS,
    by rw [be]; exact dTB.symm⟩

/-- The arguments of the witness at `0x8004`: a key of 4 bytes at `0x1000`,
the schedule at `0x2000` and the working space at `0x4000`. -/
def keyArgs : Mem := fun a =>
  if a = 0x8005 then 0x10 else if a = 0x8008 then 4 else if a = 0x800d then 0x20 else if a = 0x8011 then 0x40
  else 0

/-- The memory of the contracts' witnesses: the table at `0x100000`, the
arguments elsewhere (irreducible: unfolding it in a definitional check would
evaluate the table). -/
@[irreducible] def keySatMem : Mem := fun a =>
  if (a - 0x100000).toNat < 4168 then constMem 0x100000 Impl.Blowfish.initWords a else keyArgs a

theorem keySatMem_held : ∀ i < 521,
    keySatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = Impl.Blowfish.initWords.getD i 0 := by
  intro i hi
  have hm : keySatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 =
      (constMem 0x100000 Impl.Blowfish.initWords).readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 := by
    apply Mem.readW_congr
    intro j hj
    have e : ((0x100000 : Addr) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - 0x100000).toNat = 8 * i + j := by
      rw [Offset.add_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi, hj])]
    unfold keySatMem
    rw [e, ite_eq_left (show 8 * i + j < 4168 by omega_using [hi, hj])]
  exact hm.trans (constMem_held 0x100000 _ (by rw [initWords_length]; decide) i (by rw [initWords_length]; exact hi))

/-- A state satisfying the preconditions, with the arguments' region of `a`
bytes and the writable regions `wr`. -/
def keySat (a : Nat) (wr : List Region) : State where
  gpr r := match r with | .esp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := keySatMem
  rd := [⟨0x1000, 4⟩, ⟨0x8004, a⟩, ⟨0x100000, 4168⟩]
  wr := wr
  syms _ := 0x100000

theorem keySat_arg {a : Nat} {wr : List Region} (j : Nat) (hj : j < 4) :
    arg (keySat a wr) j = keyArgs.readW ((0x8000 + BitVec.ofNat 32 (4 + 4 * j) : BitVec 32).setWidth 64) 32 := by
  unfold arg
  apply Mem.readW_congr
  intro b hb
  change keySatMem _ = _
  unfold keySatMem
  have : ∀ j < 4, ∀ b < 4, ¬ ((0x8000 + BitVec.ofNat 32 (4 + 4 * j) : BitVec 32).setWidth 64 +
      BitVec.ofNat 64 b - 0x100000).toNat < 4168 := by decide
  exact ite_eq_right (this j hj b (by omega_using [hb]))

theorem key_sat {n st : Nat} (h : n = 8 ∧ st = 4 ∨ n = 48 ∧ st = 8) :
    (keyScratch n st).pre (keySat 16 [⟨0x2000, 4168⟩, ⟨0x4000, n * 8⟩]) := by
  have a0 : arg (keySat 16 [⟨0x2000, 4168⟩, ⟨0x4000, n * 8⟩]) 0 = 0x1000 := (keySat_arg 0 (by decide)).trans (by decide)
  have a1 : arg (keySat 16 [⟨0x2000, 4168⟩, ⟨0x4000, n * 8⟩]) 1 = 4 := (keySat_arg 1 (by decide)).trans (by decide)
  have a2 : arg (keySat 16 [⟨0x2000, 4168⟩, ⟨0x4000, n * 8⟩]) 2 = 0x2000 := (keySat_arg 2 (by decide)).trans (by decide)
  have a3 : arg (keySat 16 [⟨0x2000, 4168⟩, ⟨0x4000, n * 8⟩]) 3 = 0x4000 := (keySat_arg 3 (by decide)).trans (by decide)
  have held := keySatMem_held
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    generalize e : keySat 16 _ = s at a0 a1 a2 a3 ⊢
    sig_pre [keyScratch, keySig, expandKeyPre, validKey, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, initConsts_eq,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, initWords_length]
    rw [a0, a1, a2, a3]
    subst s
    refine ⟨by decide, by decide, rfl, held, by decide, ?_, ?_⟩
    · intro r hr
      simp only [keySat, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
    · repeat' apply And.intro
      all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl

theorem key_implies {n st : Nat} (h : n = 8 ∧ st = 4 ∨ n = 48 ∧ st = 8) : (keyX n st).Implies (keyScratch n st) where
  pre s hs := key_implies_pre (by omega_arith) (by omega_arith) s hs
  post := by
    intro s t _ h
    sig_post [keyScratch, keySig, expandKeyPost, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, initConsts_eq,
      Abi.withConsts]
    exact h
  pub s t _ _ h := by
    sig_pub [keyScratch, keySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, initConsts_eq,
      Abi.withConsts] at h
    obtain ⟨hsp, hsy, h0, h1, h2, h3⟩ := h
    refine ⟨hsp, fun i hi => ?_, hsy⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3]
  sat := ⟨_, key_sat h⟩

/-- The entry points' precondition, without the working space, holds of a state. -/
theorem keyFrame_sat {W : Nat} (h : W = 88 ∨ W = 424) :
    ∃ s, (expandKeyContract (X86.abi.withConsts initConsts) W).pre s := by
  refine ⟨keySat 12 [⟨0x2000, 4168⟩], ?_⟩
  have a0 : arg (keySat 12 [⟨0x2000, 4168⟩]) 0 = 0x1000 := (keySat_arg 0 (by decide)).trans (by decide)
  have a1 : arg (keySat 12 [⟨0x2000, 4168⟩]) 1 = 4 := (keySat_arg 1 (by decide)).trans (by decide)
  have a2 : arg (keySat 12 [⟨0x2000, 4168⟩]) 2 = 0x2000 := (keySat_arg 2 (by decide)).trans (by decide)
  have held := keySatMem_held
  rcases h with rfl | rfl
  all_goals
    generalize e : keySat 12 _ = s at a0 a1 a2 ⊢
    sig_pre [expandKeyContract, expandKeySig, expandKeyPre, validKey, X86.abi, X86.argSlots, X86.argVal, X86.argBytes,
      initConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, initWords_length]
    rw [a0, a1, a2]
    subst s
    refine ⟨by decide, by decide, rfl, held, by decide, ?_, ?_⟩
    · intro r hr
      simp only [keySat, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact Region.disjoint_of_sep (by decide)
    · repeat' apply And.intro
      all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl

/-- Key expansion with its working space on the stack. -/
theorem expandKey_framedOf {c : Prog isa} {n st bytes words : Nat} (h : Verified X86.target c (keyScratch n st))
    (hb : 20 + n * 8 ≤ bytes ∧ bytes < 4096 ∧ bytes % 4 = 0)
    (hsp : c.allInstrs (fun i => !Taint.clobbers i .esp) = true) (hd : stackUse c ≤ st) (hw : 4 * words ≤ n * 8)
    (hW : st + bytes = 88 ∨ st + bytes = 424) :
    Verified X86.target (Impl.StackScratch.X86.withStackScratchWiped bytes 3 words c)
      (expandKeyContract (X86.abi.withConsts initConsts) (st + bytes)) :=
  X86.Verified.stackScratchWipedC (c₀ := (initSym, Impl.Blowfish.initWords)) (cs := []) (sig := expandKeySig)
    (nm := "scratch") (e := .u64) (n := n)
    (pre := expandKeyPre X86.abi.ptrBits) (post := expandKeyPost X86.abi.ptrBits)
    (wa := false) (stack := st) (bytes := bytes)
    h hb hsp hd hw (expandKeyPre_local _) (expandKeyPost_local _) (expandKeyPostOut_local _) (keyFrame_sat hW)

end VG.Proof.Blowfish.X86
