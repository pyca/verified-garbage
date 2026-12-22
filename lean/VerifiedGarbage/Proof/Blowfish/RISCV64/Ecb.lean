module

public import VerifiedGarbage.Proof.Blowfish.RISCV64.Cipher
public import VerifiedGarbage.Proof.Blowfish.RISCV64.Scan
public import VerifiedGarbage.Proof.Framework.RISCV64.Spill
public import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Blowfish.Blocks
import VerifiedGarbage.Proof.Blowfish.Schedule
import VerifiedGarbage.Proof.Blowfish.F
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.RISCV64.Loops
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Impl.Blowfish.RISCV64
public import VerifiedGarbage.Proof.Framework.RISCV64.Alloc
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RISCV64.Keep
import VerifiedGarbage.Proof.Framework.RISCV64.Call

/-! ### `Blowfish.RISCV64.Frame`, which this module and modules that import it used -/

section

/-!
# Blowfish on RISC-V: the frame holding the schedule

`inFrame` allocates 4176 bytes below the stack pointer in three frames
(2032, 2032 and 112 bytes); its body runs from `inner s`, with the stack
pointer at their base, `frameBase s` (`inFrame_wp`), and an access of `n`
bytes at an offset `o` of the base that does not cross a 16-byte boundary
lies in one of them (`frame_in`). `Zeroed`: the frame zeroed, as the code
leaves it before freeing it.
-/

@[expose] public section

namespace VG.Proof.Blowfish.RISCV64

open VG VG.RISCV64 VG.Impl.Blowfish.RISCV64

/-- The state `inFrame`'s body starts in. -/
def inner (s : State) : State := allocd 112 (allocd 2032 (allocd 2032 s))

/-- The base of the frame. -/
def frameBase (s : State) : Addr := s.sp - BitVec.ofNat 64 2032 - BitVec.ofNat 64 2032 - BitVec.ofNat 64 112

theorem inner_sp (s : State) : (inner s).sp = frameBase s := rfl
theorem inner_gpr (s : State) : (inner s).gpr = s.gpr := rfl
theorem inner_mem (s : State) : (inner s).mem = s.mem := rfl
theorem inner_wr (s : State) : (inner s).wr =
    ⟨frameBase s, 112⟩ :: ⟨s.sp - BitVec.ofNat 64 2032 - BitVec.ofNat 64 2032, 2032⟩ ::
      ⟨s.sp - BitVec.ofNat 64 2032, 2032⟩ :: s.wr := rfl

theorem frameBase_eq (s : State) : frameBase s = s.sp - BitVec.ofNat 64 4176 := by
  apply BitVec.eq_of_toNat_eq
  simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_using []

theorem frameBase_al (s : State) (hal : s.sp.toNat % 16 = 0) (h : 4176 ≤ s.sp.toNat) :
    (frameBase s).toNat % 16 = 0 := by
  rw [frameBase_eq s, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega_using [h]),
    BitVec.toNat_ofNat]
  omega_using [hal]

/-- The body of `inFrame` runs from `inner s`; if it keeps the permissions
and the stack pointer, the frame ends with those of `s`, and with the
frame's bytes holding anything (as `WP.allocLe`'s): the postcondition holds
whatever memory that differs from the body's only in the frame, and whatever
unknowns, the state then has. -/
theorem inFrame_wp {body : Prog isa} {s : State} {Q : State → Prop} (hsp : 4176 ≤ s.sp.toNat)
    (hb : WP isa body (inner s) fun s₂ => ∀ m u, Frame [⟨frameBase s, 4176⟩] s₂.mem m →
      Q { s₂ with sp := s.sp, wr := s.wr, mem := m, unknowns := u }) :
    WP isa (inFrame body) s Q := by
  unfold inFrame
  refine WP.alloc (by decide) (by omega_using [hsp]) ?_
  refine WP.alloc (by decide) (by
    show 2032 ≤ (s.sp - BitVec.ofNat 64 2032).toNat
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega_using [hsp]), BitVec.toNat_ofNat]
    omega_using [hsp]) ?_
  refine WP.alloc (by decide) (by
    show 112 ≤ (s.sp - BitVec.ofNat 64 2032 - BitVec.ofNat 64 2032).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using [hsp]) ?_
  refine WP.mono (WP.rdwr hb) fun s₂ ⟨h, _, hwr, hsp₂⟩ m₁ u₁ f₁ m₂ u₂ f₂ m₃ u₃ f₃ => ?_
  have e₂ : s.sp - BitVec.ofNat 64 2032 - BitVec.ofNat 64 2032 = s.sp - BitVec.ofNat 64 4064 := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  have f₁' : Frame [⟨s.sp - BitVec.ofNat 64 4176, 112⟩] s₂.mem m₁ := by
    rw [← frameBase_eq]; exact f₁
  have f₂' : Frame [⟨s.sp - BitVec.ofNat 64 4064, 2032⟩] m₁ m₂ := by
    rw [← e₂]; exact f₂
  have f₃' : Frame [⟨s.sp - BitVec.ofNat 64 2032, 2032⟩] m₂ m₃ := f₃
  have sub : ∀ {a n : Nat}, a ≤ 4176 → 4176 - a + n ≤ 4176 → ∀ r ∈ [(⟨s.sp - BitVec.ofNat 64 a, n⟩ : Region)],
      ∃ r' ∈ [(⟨frameBase s, 4176⟩ : Region)], Region.Sub r r' := fun ha hn r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, by rw [frameBase_eq]; exact Offset.sub_below _ ha hn⟩
  have hq := h m₃ u₃ (Frame.trans (Frame.trans (f₁'.sub (sub (by decide) (by decide)))
    (f₂'.sub (sub (by decide) (by decide)))) (f₃'.sub (sub (by decide) (by decide))))
  have e : ∀ x : State, x = { s₂ with sp := s.sp, wr := s.wr, mem := m₃, unknowns := u₃ } → Q x :=
    fun x hx => hx ▸ hq
  refine e _ ?_
  simp only [freed, hwr, hsp₂, allocd, List.tail_cons, BitVec.sub_add_cancel]

/-- The accesses that the frame at `S` allows: `n` bytes at offset `o`,
within the schedule and a 16-byte aligned chunk. -/
def Writable (wr : List Region) (S : Addr) : Prop :=
  ∀ o n, o + n ≤ 4168 → o % 16 + n ≤ 16 → InRegions wr (S + BitVec.ofNat 64 o) n

/-- The frame at `F` zeroed: its 522 doublewords. -/
def Zeroed (F : Addr) (m : Mem) : Prop :=
  ∀ j < 522, m.readW (F + BitVec.ofNat 64 (8 * j)) 64 = 0#64

/-- An access of `n` bytes at offset `o` of the frame, within a 16-byte
aligned chunk of it. -/
theorem frame_in (s : State) {o n : Nat} (ho : o + n ≤ 4176)
    (hc : o % 16 + n ≤ 16) :
    InRegions (inner s).wr (frameBase s + BitVec.ofNat 64 o) n := by
  have e2 : s.sp - BitVec.ofNat 64 2032 - BitVec.ofNat 64 2032 = frameBase s + BitVec.ofNat 64 112 := by
    simp only [frameBase, BitVec.sub_add_cancel]
  have e3 : s.sp - BitVec.ofNat 64 2032 = frameBase s + BitVec.ofNat 64 2144 := by
    apply BitVec.eq_of_toNat_eq
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using []
  rw [inner_wr]
  by_cases h1 : o + n ≤ 112
  · exact ⟨_, List.mem_cons_self, Offset.contains_base _ h1 (by omega_using [ho])⟩
  · by_cases h2 : o + n ≤ 2144
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [e2]
      exact Offset.contains _ (by omega_using [hc, h1]) (by omega_using [h2]) (by omega_using [])
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      rw [e3]
      exact Offset.contains _ (by omega_using [hc, h2]) (by omega_using [ho]) (by omega_using [])

theorem frame_writable (s : State) : Writable (inner s).wr (frameBase s) :=
  fun _ _ ho hc => frame_in s (by omega_using [ho]) hc

end VG.Proof.Blowfish.RISCV64

end

end

/-!
# Blowfish on RISC-V: ECB

`ecb_wp`: every block becomes its encryption or decryption, two at a time
(`pair_step`) and the last alone if one is left (`ecb_step`), under the
schedule copied into the frame (`main_wp`), which is zeroed before
returning; the callee-saved registers the second block uses are saved below
the caller's stack pointer and restored. The structure of PPC64LE's
(`Proof/Blowfish/PPC64LE/Ecb.lean`).

Two blocks are enciphered at once (`cipher2_run`), as one is by
`cipher_run` (`Proof/Blowfish/RISCV64/Cipher.lean`): `lookup2 j` leaves
S-box `j`'s entries for both blocks' xL (`a3`, `s1`) in the low words of
their accumulators (`t2`, `s6`), its rows (`Chunk.row2_step`, in two passes) scanning each plane for both indices, and each block's end is
`extract`'s (`lookup2_run`); `f2_run` follows `f_run`.
-/

@[expose] public section

namespace VG.Proof.Blowfish.RISCV64

open VG VG.RISCV64 VG.RISCV64.ByteLoad VG.Impl.Blowfish.RISCV64 VG.Spec.Blowfish VG.Proof.Blowfish
open VG.WriteBytes (writeBytes)
open VG.Impl.Words.RISCV64 (loadBE32 storeBE)

/-! ## Two blocks: F -/

/-- The registers F of both blocks writes. -/
def fRegs2 : List Reg := .a5 :: .s3 :: lookRegs2

theorem combine2_run (u : State) {j : Nat} (hj : j < 4) :
    WP isa (.block (combine2 j)) u fun t =>
      lo (t.gpr .a5) = (if j = 0 then lo (u.gpr .t2) else if j = 2 then lo (u.gpr .a5) ^^^ lo (u.gpr .t2)
        else lo (u.gpr .a5) + lo (u.gpr .t2)) ∧
      lo (t.gpr .s3) = (if j = 0 then lo (u.gpr .s6) else if j = 2 then lo (u.gpr .s3) ^^^ lo (u.gpr .s6)
        else lo (u.gpr .s3) + lo (u.gpr .s6)) ∧ t.mem = u.mem := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    brun [combine2, combine, fReg2, accOf2] <;> simp only [lo_xor, lo_add, BitVec.or_self, and_self]

/-- The registers F of both blocks writes, with the schedule pointer. -/
def fRegs27 : List Reg := .a7 :: fRegs2

/-- S-box `j`'s lookups, then their accumulation, for both blocks. -/
theorem step2_run {s₀ : State} (E : LookEnv s₀)
    (phase : ((s₀.gpr .a6 - s₀.gpr .a7).setWidth 8).toNat < 128) {j : Nat} (hj : j < 4) {u : State} (k : Keep fRegs27 s₀ u)
    (hm : u.mem = s₀.mem) (h7 : u.gpr .a7 = s₀.gpr .a7 + BitVec.ofNat 64 (1024 * j))
    (hp : 0 < j → lo (u.gpr .a5) = fAcc (scheduleAt s₀.mem (s₀.gpr .a7)) (lo (s₀.gpr .a3)) (j - 1))
    (hp' : 0 < j → lo (u.gpr .s3) = fAcc (scheduleAt s₀.mem (s₀.gpr .a7)) (lo (s₀.gpr .s1)) (j - 1))
    {Q : State → Prop}
    (hQ : ∀ t, lo (t.gpr .a5) = fAcc (scheduleAt s₀.mem (s₀.gpr .a7)) (lo (s₀.gpr .a3)) j →
      lo (t.gpr .s3) = fAcc (scheduleAt s₀.mem (s₀.gpr .a7)) (lo (s₀.gpr .s1)) j →
      Keep fRegs27 s₀ t → t.mem = s₀.mem → t.gpr .a7 = u.gpr .a7 → Q t) :
    WP isa (.seq (lookup2 j) (.block (combine2 j))) u Q := by
  obtain hrd : u.rd ++ u.wr = s₀.rd ++ s₀.wr := by rw [k.2.1, k.2.2]
  obtain Eu : SchAt u (s₀.gpr .a7) := ⟨fun o h1 h2 => by rw [hrd]; exact E.rd8 o h1 h2, E.al8⟩
  apply WP.seq
  refine WP.mono (lookup2_run Eu hj h7 (by rw [k.gpr (by decide)]; exact phase)) fun v ⟨v10, v11, vk, vm⟩ => ?_
  refine WP.mono (WP.keep [.a5, .s3] (combine2_run v hj) (by
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide) rfl)
    fun t ⟨⟨t7, t8, tm⟩, tk⟩ => hQ t ?_ ?_ ((k.trans vk).trans tk |>.mono (by decide)) (by rw [tm, vm, hm])
      (by rw [tk.gpr (by decide), vk.gpr (by decide)])
  · have e4 : u.gpr .a3 = s₀.gpr .a3 := k.gpr (by decide)
    rw [t7, v10, hm, e4, vk.gpr (by decide)]
    exact fAcc_step _ _ hj _ hp
  · have e4 : u.gpr .s1 = s₀.gpr .s1 := k.gpr (by decide)
    rw [t8, v11, hm, e4, vk.gpr (by decide)]
    exact fAcc_step _ _ hj _ hp'

/-- `nextBox` after the lookups of S-box `j < 3`, and what it keeps. -/
theorem next2_run {s₀ : State} {j : Nat} {u : State} (k : Keep fRegs27 s₀ u)
    (h7 : u.gpr .a7 = s₀.gpr .a7 + BitVec.ofNat 64 (1024 * j)) :
    WP isa (.block [nextBox]) u fun t => Keep fRegs27 s₀ t ∧ t.mem = u.mem ∧
      t.gpr .a7 = s₀.gpr .a7 + BitVec.ofNat 64 (1024 * (j + 1)) ∧ t.gpr .a5 = u.gpr .a5 ∧
      t.gpr .s3 = u.gpr .s3 := by
  refine WP.mono (WP.keep [.a7] (nextBox_run u) (by rfl) rfl) fun t ⟨⟨t7, tm⟩, tk⟩ =>
    ⟨(k.trans tk).mono (by decide), tm, ?_, tk.gpr (by decide), tk.gpr (by decide)⟩
  rw [t7, h7, Offset.add_add]
  congr 2

theorem f2_run {s : State} (E : LookEnv s)
    (phase : ((s.gpr .a6 - s.gpr .a7).setWidth 8).toNat < 128) :
    WP isa f2 s fun t =>
      lo (t.gpr .a5) = Spec.Blowfish.f (scheduleAt s.mem (s.gpr .a7)) (lo (s.gpr .a3)) ∧
      lo (t.gpr .s3) = Spec.Blowfish.f (scheduleAt s.mem (s.gpr .a7)) (lo (s.gpr .s1)) ∧
        Keep fRegs2 s t ∧ t.mem = s.mem := by
  unfold f2
  apply WP.reassoc; apply WP.seq
  refine step2_run E phase (j := 0) (by decide) (Keep.refl _ _) rfl (by simp) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) fun t0 h0 h0' k0 m0 e0 => ?_
  apply WP.seq
  refine WP.mono (next2_run (j := 0) k0 (by rw [e0]; simp)) fun u0 ⟨k0', m0', e0', a0, b0⟩ => ?_
  apply WP.reassoc; apply WP.seq
  refine step2_run E phase (j := 1) (by decide) k0' (m0'.trans m0) e0' (fun _ => by rw [a0]; exact h0)
    (fun _ => by rw [b0]; exact h0') fun t1 h1 h1' k1 m1 e1 => ?_
  apply WP.seq
  refine WP.mono (next2_run (j := 1) k1 (by rw [e1, e0'])) fun u1 ⟨k1', m1', e1', a1, b1⟩ => ?_
  apply WP.reassoc; apply WP.seq
  refine step2_run E phase (j := 2) (by decide) k1' (m1'.trans m1) e1' (fun _ => by rw [a1]; exact h1)
    (fun _ => by rw [b1]; exact h1') fun t2 h2 h2' k2 m2 e2 => ?_
  apply WP.seq
  refine WP.mono (next2_run (j := 2) k2 (by rw [e2, e1'])) fun u2 ⟨k2', m2', e2', a2, b2⟩ => ?_
  apply WP.reassoc; apply WP.seq
  refine step2_run E phase (j := 3) (by decide) k2' (m2'.trans m2) e2' (fun _ => by rw [a2]; exact h2)
    (fun _ => by rw [b2]; exact h2') fun t3 h3 h3' k3 m3 e3 => ?_
  obtain back : WP isa (.block [.addi sch sch (-2048), .addi sch sch (-1024)]) t3 fun t =>
      t.gpr .a7 = t3.gpr .a7 - BitVec.ofNat 64 2048 - BitVec.ofNat 64 1024 ∧ t.mem = t3.mem := by
    brun
  refine WP.mono (WP.keep [.a7] back (by rfl) rfl) fun t ⟨⟨t7, tm⟩, tk⟩ => ?_
  obtain e7 : t.gpr .a7 = s.gpr .a7 := by
    rw [t7, e3, e2', BitVec.sub_sub, BitVec.ofNat_add_ofNat]
    exact BitVec.add_sub_cancel _ _
  refine ⟨?_, ?_, keep_restore ((k3.trans tk).mono (by decide)) e7, tm.trans m3⟩
  · rw [tk.gpr (by decide), h3, fAcc_three]
  · rw [tk.gpr (by decide), h3', fAcc_three]

/-! ## Two blocks: rounds -/

/-- The registers the block function of both blocks writes. -/
def cRegs2 : List Reg := cRegs ++ [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10]

/-- After `i` rounds of both blocks from `s₀`. -/
structure CInv2 (s₀ : State) (up : Bool) (i : Nat) (u : State) : Prop where
  le : i ≤ 16
  p : u.gpr .a6 = s₀.gpr .a7 + BitVec.ofNat 64 (pBase up i)
  halves : (lo (u.gpr .a3), lo (u.gpr .a4)) =
    iter (scheduleAt s₀.mem (s₀.gpr .a7)) (ord up) i (lo (s₀.gpr .a3), lo (s₀.gpr .a4))
  halves' : (lo (u.gpr .s1), lo (u.gpr .s2)) =
    iter (scheduleAt s₀.mem (s₀.gpr .a7)) (ord up) i (lo (s₀.gpr .s1), lo (s₀.gpr .s2))
  keep : Keep cRegs2 s₀ u
  mem : u.mem = s₀.mem

theorem round2_head (u : State) (up : Bool) {P : BitVec 32} {a : Addr}
    (hp : u.gpr .a6 + BitVec.ofNat 64 (pAt up) = a)
    (hr : InRegions (u.rd ++ u.wr) a 4) (hal : a.toNat % 4 = 0) (hP : u.mem.readW a 32 = P) :
    WP isa (.block [.load .w tmp pPtr (pAt up), .logic .xor xL xL tmp, .logic .xor xL2 xL2 tmp]) u fun t =>
      lo (t.gpr .a3) = lo (u.gpr .a3) ^^^ P ∧ lo (t.gpr .s1) = lo (u.gpr .s1) ^^^ P ∧ t.mem = u.mem := by
  obtain ho : pAt up < 2048 := by cases up <;> decide
  rw [← hp] at hr hP hal
  brun [xL2, ho, hr, hP, hal]
  simp only [lo_xor, lo_ext, and_self]

theorem round2_tail (u : State) (up : Bool) (S : BitVec 64) {i : Nat} (hi : i < 16)
    (h3 : u.gpr .a7 = S) (h8 : u.gpr .a6 = S + BitVec.ofNat 64 (pBase up i)) :
    WP isa (.block [.logic .xor xR xR fReg, .logic .or tmp xL xL, .logic .or xL xR xR, .logic .or xR tmp tmp,
        .logic .xor xR2 xR2 fReg2, .logic .or tmp xL2 xL2, .logic .or xL2 xR2 xR2, .logic .or xR2 tmp tmp,
        .addi pPtr pPtr (if up then 4 else -4),
        .sub tmp pPtr sch, .addi tmp tmp (-2047), .addi tmp tmp (-2047),
        .addi tmp tmp (-(pEnd up - 4094 : Nat))]) u fun t =>
      lo (t.gpr .a3) = lo (u.gpr .a4) ^^^ lo (u.gpr .a5) ∧ lo (t.gpr .a4) = lo (u.gpr .a3) ∧
      lo (t.gpr .s1) = lo (u.gpr .s2) ^^^ lo (u.gpr .s3) ∧ lo (t.gpr .s2) = lo (u.gpr .s1) ∧
        t.gpr .a6 = S + BitVec.ofNat 64 (pBase up (i + 1)) ∧
        t.gpr .t4 = BitVec.ofNat 64 (pBase up (i + 1)) - BitVec.ofNat 64 (pBase up 16) ∧
        t.mem = u.mem := by
  obtain hend : pEnd up = pBase up 16 := by cases up <;> rfl
  obtain e4 : 4094 ≤ pEnd up := by cases up <;> decide
  cases up
  · have e : S + BitVec.ofNat 64 (4160 - 4 * i) - 4#64 = S + BitVec.ofNat 64 (4160 - 4 * (i + 1)) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofs_sub S (by omega_using [hi])]; congr 2
    brun [xL2, xR2, fReg2, h3, h8, show pEnd false - 4094 ≤ 2048 by decide]
    simp only [pBase, Bool.false_eq_true, ite_false, lo_xor, BitVec.or_self, e]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [sub_end S _ e4, hend]
    simp only [pBase, Bool.false_eq_true, ite_false]
  · have e : S + BitVec.ofNat 64 (4096 + 4 * i) + 4#64 = S + BitVec.ofNat 64 (4096 + 4 * (i + 1)) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, Offset.add_add]; congr 2
    brun [xL2, xR2, fReg2, h3, h8, show pEnd true - 4094 ≤ 2048 by decide]
    simp only [pBase, ite_true, lo_xor, BitVec.or_self, e]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [sub_end S _ e4, hend]
    simp only [pBase, ite_true]

theorem round2_step {s₀ : State} (E : LookEnv s₀) (up : Bool) {i : Nat} (hi : i < 16) {u : State}
    (I : CInv2 s₀ up i u) :
    WP isa (round2 up) u fun u' => CInv2 s₀ up (i + 1) u' ∧
      u'.gpr .t4 = BitVec.ofNat 64 (pBase up (i + 1)) - BitVec.ofNat 64 (pBase up 16) := by
  obtain ho : ord up i < 18 := by cases up <;> simp [ord] <;> omega_arith
  let K := scheduleAt s₀.mem (s₀.gpr .a7)
  obtain u3 : u.gpr .a7 = s₀.gpr .a7 := I.keep.gpr (by decide)
  unfold round2
  apply WP.seq
  refine WP.mono (WP.keep [.a3, .s1, .t4] (round2_head u up (P := pEntry K (ord up i))
    (by rw [I.p, addr_P _ up hi]) (by rw [keep_reads I.keep]; exact E.rd _ (by omega_using []) (by omega_using [ho]))
    (al_add E.al (by omega_using []) (by omega_using [ho]))
    (by rw [I.mem, pEntry_read _ _ ho])) (by cases up <;> decide) rfl) fun v ⟨⟨v4, v5, vm⟩, vk⟩ => ?_
  obtain kv : Keep cRegs2 s₀ v := (I.keep.trans vk).mono (by decide)
  obtain Ev : LookEnv v := E.keep kv (by decide)
  apply WP.seq
  have phase : ((v.gpr .a6 - v.gpr .a7).setWidth 8).toNat < 128 := by
    rw [vk.gpr (r := .a6) (by decide), vk.gpr (r := .a7) (by decide), I.p, u3]
    cases up <;> simp [pBase] <;> bv_omega
  refine WP.mono (f2_run Ev phase) fun w ⟨w7, w7', wk, wm⟩ => ?_
  obtain w3 : w.gpr .a7 = s₀.gpr .a7 := by rw [wk.gpr (by decide), vk.gpr (by decide), u3]
  obtain w8 : w.gpr .a6 = s₀.gpr .a7 + BitVec.ofNat 64 (pBase up i) := by
    rw [wk.gpr (by decide), vk.gpr (by decide), I.p]
  refine WP.mono (WP.keep [.a3, .a4, .s1, .s2, .a6, .t4] (round2_tail w up _ hi w3 w8) (by
    cases up <;> decide) rfl) fun x ⟨⟨x4, x5, x4', x5', x8, x12, xm⟩, xk⟩ => ?_
  obtain hK : scheduleAt v.mem (v.gpr .a7) = K := by rw [vm, I.mem, vk.gpr (by decide), u3]
  refine ⟨⟨by omega_using [hi], x8, ?_, ?_, ((kv.trans wk).trans xk).mono (by decide), by rw [xm, wm, vm, I.mem]⟩, x12⟩
  · have w4 : w.gpr .a3 = v.gpr .a3 := wk.gpr (by decide)
    obtain w5 : w.gpr .a4 = u.gpr .a4 := by rw [wk.gpr (by decide), vk.gpr (by decide)]
    rw [x4, x5, w7, hK, w4, w5, v4, iter_succ, ← I.halves]
    simp only [roundStep]
    rw [BitVec.xor_comm (lo (u.gpr .a4))]
  · have w4 : w.gpr .s1 = v.gpr .s1 := wk.gpr (by decide)
    obtain w5 : w.gpr .s2 = u.gpr .s2 := by rw [wk.gpr (by decide), vk.gpr (by decide)]
    rw [x4', x5', w7', hK, w4, w5, v5, iter_succ, ← I.halves']
    simp only [roundStep]
    rw [BitVec.xor_comm (lo (u.gpr .s2))]

theorem rounds2_run {s : State} (E : LookEnv s) (up : Bool) {u : State} (I : CInv2 s up 0 u) :
    WP isa (.loop (round2 up) (.nonzero tmp)) u (CInv2 s up 16) := by
  refine WP.loop (M := isa) (Q := CInv2 s up 16)
    (fun (n : Nat) (v : State) => ∃ i, i < 16 ∧ n = 16 - i ∧ CInv2 s up i v) ?_ 16 u ⟨0, by decide, rfl, I⟩
  intro n v ⟨i, hi, hn, J⟩
  refine WP.mono (round2_step E up hi J) fun v' ⟨J', hz⟩ => ?_
  rw [tmp, Steps.eval_nonzero, hz, ofNat_sub_bne (by cases up <;> simp [pBase] <;> omega_arith)
    (by cases up <;> simp [pBase])]
  obtain e : (pBase up (i + 1) = pBase up 16) ↔ i + 1 = 16 := by cases up <;> simp [pBase] <;> omega_using []
  by_cases e' : i + 1 = 16
  · left
    exact ⟨by simp [e.mpr e'], e' ▸ J'⟩
  · right
    obtain hne : ¬ pBase up (i + 1) = pBase up 16 := fun h => e' (e.mp h)
    exact ⟨by simp [hne], n - 1, by omega_using [hi, hn], i + 1, by omega_using [hi, e'], by omega_using [hn], J'⟩

theorem cipher2_end (u : State) (up : Bool) {P₁₆ P₁₇ : BitVec 32} {a b : Addr}
    (ha : u.gpr .a6 + BitVec.ofNat 64 (pAt up) = a)
    (hb : u.gpr .a6 + BitVec.ofNat 64 (4 - pAt up) = b)
    (hra : InRegions (u.rd ++ u.wr) a 4) (hrb : InRegions (u.rd ++ u.wr) b 4)
    (hla : a.toNat % 4 = 0) (hlb : b.toNat % 4 = 0)
    (h16 : u.mem.readW a 32 = P₁₆) (h17 : u.mem.readW b 32 = P₁₇) :
    WP isa (.block [.load .w tmp pPtr (pAt up), .logic .xor fReg xL tmp, .logic .xor fReg2 xL2 tmp,
        .load .w tmp pPtr (4 - pAt up), .logic .xor xL tmp xR, .logic .xor xL2 tmp xR2,
        .logic .or xR fReg fReg, .logic .or xR2 fReg2 fReg2]) u fun t =>
      lo (t.gpr .a3) = P₁₇ ^^^ lo (u.gpr .a4) ∧ lo (t.gpr .a4) = lo (u.gpr .a3) ^^^ P₁₆ ∧
      lo (t.gpr .s1) = P₁₇ ^^^ lo (u.gpr .s2) ∧ lo (t.gpr .s2) = lo (u.gpr .s1) ^^^ P₁₆ ∧
        t.mem = u.mem := by
  obtain ho : pAt up < 2048 := by cases up <;> decide
  obtain ho' : 4 - pAt up < 2048 := by cases up <;> decide
  rw [← ha] at hra h16 hla
  rw [← hb] at hrb h17 hlb
  brun [xL2, xR2, fReg2, ho, ho', hra, hrb, h16, h17, hla, hlb]
  simp only [lo_xor, lo_ext, BitVec.or_self, and_self]

/-- The block function of both blocks. -/
theorem cipher2_run {s : State} (E : LookEnv s) (up : Bool) :
    WP isa (cipher2 up) s fun t =>
      (lo (t.gpr .a3), lo (t.gpr .a4)) =
        feistel (scheduleAt s.mem (s.gpr .a7)) (ord up) (lo (s.gpr .a3)) (lo (s.gpr .a4)) ∧
      (lo (t.gpr .s1), lo (t.gpr .s2)) =
        feistel (scheduleAt s.mem (s.gpr .a7)) (ord up) (lo (s.gpr .s1)) (lo (s.gpr .s2)) ∧
      Keep cRegs2 s t ∧ t.mem = s.mem := by
  unfold cipher2
  apply WP.seq
  refine WP.mono (WP.keep [.a6] (cipher_start s up) (by cases up <;> decide) rfl)
    fun u ⟨⟨u8, um⟩, uk⟩ => ?_
  obtain I0 : CInv2 s up 0 u :=
    ⟨by decide, u8, by rw [uk.gpr (by decide), uk.gpr (by decide)]; rfl,
      by rw [uk.gpr (by decide), uk.gpr (by decide)]; rfl, uk.mono (by decide), um⟩
  apply WP.seq
  refine WP.mono (rounds2_run E up I0) fun v V => ?_
  obtain hrd := keep_reads V.keep
  let K := scheduleAt s.mem (s.gpr .a7)
  obtain r16 : 4096 + 4 * ord up 16 + 4 ≤ 4168 := by cases up <;> decide
  obtain r17 : 4096 + 4 * ord up 17 + 4 ≤ 4168 := by cases up <;> decide
  obtain o16 : ord up 16 < 18 := by cases up <;> decide
  obtain o17 : ord up 17 < 18 := by cases up <;> decide
  refine WP.mono (WP.keep [.a3, .a4, .a5, .s1, .s2, .s3, .t4] (cipher2_end v up (P₁₆ := pEntry K (ord up 16))
    (P₁₇ := pEntry K (ord up 17)) (a := s.gpr .a7 + BitVec.ofNat 64 (4096 + 4 * ord up 16))
    (b := s.gpr .a7 + BitVec.ofNat 64 (4096 + 4 * ord up 17))
    (by rw [V.p]; exact Offset.add_add_eq _ (by cases up <;> simp [pBase, pAt, ord]))
    (by rw [V.p]; exact Offset.add_add_eq _ (by cases up <;> simp [pBase, pAt, ord]))
    (by rw [hrd]; exact E.rd _ (by omega_using []) r16) (by rw [hrd]; exact E.rd _ (by omega_using []) r17)
    (al_add E.al (by omega_using []) (by omega_using [r16])) (al_add E.al (by omega_using []) (by omega_using [r17]))
    (by rw [V.mem, pEntry_read _ _ o16]) (by rw [V.mem, pEntry_read _ _ o17])) (by cases up <;> decide) rfl)
    fun t ⟨⟨t4, t5, t4', t5', tm⟩, tk⟩ => ?_
  refine ⟨?_, ?_, (V.keep.trans tk).mono (by decide), by rw [tm, V.mem]⟩
  · rw [t4, t5, feistel_eq, ← V.halves, BitVec.xor_comm]
  · rw [t4', t5', feistel_eq, ← V.halves', BitVec.xor_comm]


/-- The registers a call of the two-block function may change. -/
def cRegs2C : List Reg := .ra :: cRegs2

private theorem keep_callEntry2 (s : State) : Keep linkRegs s s.callEntry :=
  ⟨fun _ hr => State.callEntry_gpr s hr, rfl, rfl⟩

/-- A call of the two-block function (`cipher2Call`). -/
theorem cipher2Call_run {s : State} (E : LookEnv s) :
    WP isa cipher2Call s fun t =>
      (lo (t.gpr .a3), lo (t.gpr .a4)) =
        feistel (scheduleAt s.mem (s.gpr .a7)) (ord true) (lo (s.gpr .a3)) (lo (s.gpr .a4)) ∧
      (lo (t.gpr .s1), lo (t.gpr .s2)) =
        feistel (scheduleAt s.mem (s.gpr .a7)) (ord true) (lo (s.gpr .s1)) (lo (s.gpr .s2)) ∧
      Keep cRegs2C s t ∧ t.mem = s.mem := by
  obtain ⟨tr, t, et, ht, ht2, hk, hm⟩ := cipher2_run (E.keep (keep_callEntry2 s) (by decide)) true
  have hret : isa.ret s.callEntry t = some t := by
    simp only [isa, RISCV64.ret]; exact ite_eq_left (hk.gpr (r := .ra) (by decide))
  have g : ∀ r, r ∉ linkRegs → s.callEntry.gpr r = s.gpr r := fun r hr => State.callEntry_gpr s hr
  refine ⟨_, t, Exec.call (call_callEntry s) et hret, ?_, ?_, ⟨fun r hr => ?_, hk.2.1, hk.2.2⟩, hm⟩
  · rw [ht, g _ (by decide), g _ (by decide), g _ (by decide)]; rfl
  · rw [ht2, g _ (by decide), g _ (by decide), g _ (by decide)]; rfl
  · rw [hk.gpr fun h => hr (List.mem_cons_of_mem _ h)]
    exact g r fun h => hr (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-! ## Blocks in and out of the halves -/

theorem beWord_byte (m : Mem) (p : Addr) (off : Nat) {b : Nat} (hb : b < 4) :
    (beWord m p off).extractLsb' (8 * b) 8 = m (p + BitVec.ofNat 64 (off + (3 - b))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [beWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [↓ite_eq_left, ↓ite_eq_right] <;> congr 1 <;> omega_using []

/-- The big-endian word at offset `o` of the block at `q`. -/
theorem beWord_block (m : Mem) (q : Addr) {o : Nat} (ho : o ≤ 4) :
    beWord m q o = decodeWord (blockAt m q) o := by
  refine word_ext fun b hb => ?_
  rw [beWord_byte _ _ _ hb, decodeWord_byte _ _ hb, blockAt_getD _ _ (by omega_using [ho])]

/-- The block at `a1` into the halves, as big-endian words. -/
theorem loadBlock_run (u : State) {q : Addr} (hq : u.gpr .a1 = q)
    (r : InRegions (u.rd ++ u.wr) q 8) :
    WP isa (.block loadBlock) u fun t =>
      lo (t.gpr .a3) = decodeWord (blockAt u.mem q) 0 ∧ lo (t.gpr .a4) = decodeWord (blockAt u.mem q) 4 ∧
        Keep [.a3, .a4, .t4] u t ∧ t.mem = u.mem := by
  unfold loadBlock
  rw [WP.block_append_iff]
  refine WP.mono (loadBE32_ok (d := .a3) (tmp := .t4) (n := .a1) (off := 0) (by decide) (by decide)
    (by decide) (by decide) (by rw [hq]; exact CallLay.inRegions_sub r (by decide) (by decide)))
    fun u₁ e₁ => ?_
  subst e₁
  refine WP.mono (loadBE32_ok (d := .a4) (tmp := .t4) (n := .a1) (off := 4) (by decide) (by decide)
    (by decide) (by decide) (by
      simp only [RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, reduceCtorEq, ite_false, hq]
      exact CallLay.inRegions_sub r (by decide) (by decide))) fun u₂ e₂ => ?_
  subst e₂
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl⟩, rfl⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, lo_ext, hq,
      beWord_block _ _ (o := 0) (by decide)]
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, lo_ext, RegUpd.mem_write, hq,
      beWord_block _ _ (o := 4) (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The halves to the block at `a1`, the next block's pointer, and the
counter less one. -/
theorem storeBlock_run (u : State) {q : Addr} (hq : u.gpr .a1 = q) (w : InRegions u.wr q 8) :
    WP isa (.block storeBlock) u fun t =>
      t.mem = writeBytes u.mem q (beBytes 4 (u.gpr .a3) ++ beBytes 4 (u.gpr .a4)) ∧
      t.gpr .a1 = q + 8#64 ∧ t.gpr .a2 = u.gpr .a2 - 1#64 ∧ Keep [.t4, .a1, .a2] u t := by
  unfold storeBlock
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (storeBE_ok (v := .a3) (tmp := .t4) (n := .a1) (off := 0) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      rw [hq]; exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₁ e₁ => ?_
  subst e₁
  refine WP.mono (storeBE_ok (v := .a4) (tmp := .t4) (n := .a1) (off := 4) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      simp only [RegUpd.gpr_write, RegUpd.wr_write, reduceCtorEq, ite_false, hq]
      exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₂ e₂ => ?_
  subst e₂
  have h1 : u.gpr .a1 = q := hq
  refine WP.mono (WP.keep [.a1, .a2] (Q := fun t => t.gpr .a1 = q + 8#64 ∧ t.gpr .a2 = u.gpr .a2 - 1#64 ∧
      t.mem = writeBytes u.mem q (beBytes 4 (u.gpr .a3) ++ beBytes 4 (u.gpr .a4))) (by
    brun [RegUpd.gpr_write, RegUpd.mem_write, h1]
    obtain h := WriteBytes.writeBytes_append u.mem q (beBytes 4 (u.gpr .a3)) (beBytes 4 (u.gpr .a4)) (by
      simp only [beBytes_length]; decide)
    rwa [beBytes_length] at h) (by decide) rfl) fun t ⟨⟨t1, t2, tm⟩, tk⟩ => ⟨tm, t1, ?_, ?_⟩
  · exact t2
  · refine ⟨fun r hr => ?_, tk.2.1, tk.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [tk.gpr (by simp [hr.2.1, hr.2.2])]
    simp only [RegUpd.gpr_write, hr.1, ite_false]

theorem shr_lo (x : BitVec 64) {k : Nat} (hk : k ≤ 24) :
    (x >>> k).setWidth 8 = (lo x).extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show k + i < 32 by omega_using [hk, hi]]

/-- What the stores leave: the block. -/
theorem stored_block (m : Mem) (q : Addr) (x y : BitVec 64) :
    blockAt (writeBytes m q (beBytes 4 x ++ beBytes 4 y)) q = encodeBlock (lo x) (lo y) := by
  refine blockAt_eq _ _ _ fun i hi => ?_
  rw [encodeBlock_getD _ _ hi]
  simp only [writeBytes, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega_using [hi]),
    List.length_append, beBytes_length, show i < 4 + 4 by omega_using [hi], ite_true]
  by_cases h4 : i < 4
  · rw [ite_eq_left h4, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [beBytes_length]; exact h4)]
    simp only [beBytes, List.getElem?_map, List.getElem?_range h4, Option.map_some, Option.getD_some]
    rw [shr_lo _ (by omega_using [])]
  · rw [ite_eq_right h4, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [beBytes_length]; omega_using [h4]), beBytes_length]
    simp only [beBytes, List.getElem?_map, List.getElem?_range (show i - 4 < 4 by omega_using [hi]), Option.map_some,
      Option.getD_some]
    rw [shr_lo _ (by omega_using [])]
    congr 2; omega_using [h4]

theorem stored_frame (m : Mem) (q : Addr) (x y : BitVec 64) :
    Frame [⟨q, 8⟩] m (writeBytes m q (beBytes 4 x ++ beBytes 4 y)) :=
  WriteBytes.writeBytes_frame _ _ _ (by
    simp only [List.length_append, beBytes_length]
    exact Region.contains_self q 8)

theorem blockAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 8⟩ : Region).Disjoint r) : blockAt m' p = blockAt m p := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  exact hf.bytes (R := ⟨p, 8⟩) hd (by show 8 ≤ 2 ^ 64; decide) hi

/-! ## The loop -/

/-- A block's encryption (`up`) or decryption. -/
def blockOut (K : Schedule) (up : Bool) (b : Block) : Block :=
  if up then encryptBlock K b else decryptBlock K b

theorem blockOut_eq (K : Schedule) (up : Bool) (b : Block) :
    blockOut K up b = encodeBlock (feistel K (ord up) (decodeWord b 0) (decodeWord b 4)).1
      (feistel K (ord up) (decodeWord b 0) (decodeWord b 4)).2 := by
  cases up <;> rfl

/-- The block `b` of the data at `D`. -/
abbrev wAt (D : Addr) (b : Nat) : Addr := D + BitVec.ofNat 64 (8 * b)

/-- The registers the loop writes. -/
def loopRegs : List Reg := [.ra, .a1, .a2, .a3, .a4, .a5, .a6, .t0, .t1, .t2, .t3, .t4, .t5, .t6,
  .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10]

/-- The loop's fixed facts, about the state `s₀` before it: the schedule at
`S` (the frame) and the `n` blocks at `D`. -/
structure LoopEnv (S D : Addr) (n : Nat) (s₀ : State) : Prop where
  a7 : s₀.gpr .a7 = S
  al : S.toNat % 4 = 0
  al8 : S.toNat % 8 = 0
  key : ∀ o, o % 4 = 0 → o + 4 ≤ 4168 → InRegions (s₀.rd ++ s₀.wr) (S + BitVec.ofNat 64 o) 4
  key8 : ∀ o, o % 8 = 0 → o + 8 ≤ 4168 → InRegions (s₀.rd ++ s₀.wr) (S + BitVec.ofNat 64 o) 8
  data : (⟨D, 8 * n⟩ : Region) ∈ s₀.wr
  keyData : (⟨S, 4168⟩ : Region).Disjoint ⟨D, 8 * n⟩
  fit : D.toNat + 8 * n ≤ 2 ^ 64

/-- After `k` blocks. -/
structure EInv (S D : Addr) (n : Nat) (up : Bool) (s₀ : State) (k : Nat) (u : State) : Prop where
  le : k ≤ n
  ptr : u.gpr .a1 = wAt D k
  cnt : u.gpr .a2 = BitVec.ofNat 64 (n - k)
  keep : Keep loopRegs s₀ u
  done : ∀ b < k, blockAt u.mem (wAt D b) = blockOut (scheduleAt s₀.mem S) up (blockAt s₀.mem (wAt D b))
  rest : ∀ b, k ≤ b → b < n → blockAt u.mem (wAt D b) = blockAt s₀.mem (wAt D b)
  frame : Frame [⟨D, 8 * n⟩] s₀.mem u.mem

theorem ecb_step {S D : Addr} {n : Nat} {s₀ : State} (L : LoopEnv S D n s₀) {k : Nat}
    (hk : k < n) {u : State} (I : EInv S D n true s₀ k u) :
    WP isa (.seq (.block loadBlock) (.seq cipherCall (.block storeBlock))) u
      (fun u' => EInv S D n true s₀ (k + 1) u' ∧ u'.gpr .a2 = BitVec.ofNat 64 (n - (k + 1))) := by
  have fit := L.fit
  obtain hrd : u.rd ++ u.wr = s₀.rd ++ s₀.wr := by rw [I.keep.2.1, I.keep.2.2]
  obtain dR : (⟨D, 8 * n⟩ : Region) ∈ u.wr := by rw [I.keep.2.2]; exact L.data
  obtain inD : InRegions u.wr (wAt D k) 8 :=
    ⟨_, dR, Offset.contains_base D (by omega_using [hk]) (by omega_using [hk, fit])⟩
  obtain inD' : InRegions (u.rd ++ u.wr) (wAt D k) 8 :=
    let ⟨r, hr, hc⟩ := inD; ⟨r, List.mem_append_right _ hr, hc⟩
  apply WP.seq
  refine WP.mono (loadBlock_run u I.ptr inD') fun u₁ ⟨l₁, h₁, k₁, m₁⟩ => ?_
  obtain hK : scheduleAt u.mem S = scheduleAt s₀.mem S :=
    scheduleAt_eq_of_frame S I.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.keyData
  obtain Ku₁ : Keep loopRegs s₀ u₁ := (I.keep.trans k₁).mono (by decide)
  obtain E : LookEnv u₁ := by
    refine ⟨fun o ha ho => ?_, fun o ha ho => ?_, by rw [Ku₁.gpr (by decide), L.a7]; exact L.al,
      by rw [Ku₁.gpr (by decide), L.a7]; exact L.al8⟩
    · rw [Ku₁.gpr (by decide), L.a7, Ku₁.2.1, Ku₁.2.2]
      exact L.key o ha ho
    · rw [Ku₁.gpr (by decide), L.a7, Ku₁.2.1, Ku₁.2.2]
      exact L.key8 o ha ho
  apply WP.seq
  refine WP.mono (cipherCall_run E) fun u₂ ⟨c₂, k₂, m₂⟩ => ?_
  obtain Ku₂ : Keep loopRegs s₀ u₂ := (Ku₁.trans k₂).mono (by decide)
  obtain wr₂ : u₂.wr = u.wr := by rw [k₂.2.2, k₁.2.2]
  obtain p₂ : u₂.gpr .a1 = wAt D k := by rw [k₂.gpr (by decide), k₁.gpr (by decide), I.ptr]
  refine WP.mono (storeBlock_run u₂ p₂ (by rw [wr₂]; exact inD)) fun u₃ ⟨m₃, p₃, c₃, k₃⟩ => ?_
  obtain subK : Region.Sub ⟨wAt D k, 8⟩ ⟨D, 8 * n⟩ := Offset.sub_base D (by omega_using [hk])
  obtain hc₂ : u₂.gpr .a2 = BitVec.ofNat 64 (n - k) := by
    rw [k₂.gpr (by decide), k₁.gpr (by decide), I.cnt]
  obtain other : ∀ b, b < n → b ≠ k → blockAt u₃.mem (wAt D b) = blockAt u.mem (wAt D b) := fun b hb hne => by
    rw [m₃, blockAt_frame (stored_frame _ _ _ _) fun r hr => ?_, m₂, m₁]
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint D (by omega_using [hne]) (by omega_using [fit, hb]) (by omega_using [hk, fit])
  obtain c₃' : u₃.gpr .a2 = BitVec.ofNat 64 (n - (k + 1)) := by
    rw [c₃, hc₂]; apply BitVec.eq_of_toNat_eq; simp; omega_using [hk]
  refine ⟨⟨by omega_using [hk], ?_, c₃', (Ku₂.trans k₃).mono (by decide), fun b hb => ?_, fun b h1 h2 => ?_, ?_⟩, c₃'⟩
  · rw [p₃, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wAt, wAt, Offset.add_add]
    congr 2
  · by_cases hbk : b = k
    · subst hbk
      obtain e1 := congrArg Prod.fst c₂
      obtain e2 := congrArg Prod.snd c₂
      simp only at e1 e2
      rw [m₃, stored_block, e1, e2, l₁, h₁, m₁, Ku₁.gpr (by decide), L.a7, hK, I.rest b (by omega_using []) hk,
        blockOut_eq]
    · rw [other b (by omega_using [hk, hb]) hbk]; exact I.done b (by omega_using [hb, hbk])
  · rw [other b h2 (by omega_using [h1])]; exact I.rest b (by omega_using [h1]) h2
  · rw [m₃]
    refine I.frame.trans ?_
    rw [← m₁, ← m₂]
    exact (stored_frame _ _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_cons_self, subK⟩

/-! ## Two blocks -/

/-- The big-endian word at offset `o` of the block at `q + 8`. -/
theorem beWord_block8 (m : Mem) (q : Addr) {o : Nat} (ho : o ≤ 4) :
    beWord m q (8 + o) = decodeWord (blockAt m (q + 8#64)) o := by
  refine word_ext fun b hb => ?_
  rw [beWord_byte _ _ _ hb, decodeWord_byte _ _ hb, blockAt_getD _ _ (by omega_using [ho]),
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    Offset.add_add_eq _ (show 8 + (o + (3 - b)) = 8 + o + (3 - b) by omega_using [])]

/-- The block at `a1 + 8` into block B's halves. -/
theorem loadHalves2_run (u : State) {q : Addr} (hq : u.gpr .a1 = q)
    (r : InRegions (u.rd ++ u.wr) q 16) :
    WP isa (.block (loadBE32 xL2 tmp ptr 8 ++ loadBE32 xR2 tmp ptr 12)) u fun t =>
      lo (t.gpr .s1) = decodeWord (blockAt u.mem (q + 8#64)) 0 ∧
      lo (t.gpr .s2) = decodeWord (blockAt u.mem (q + 8#64)) 4 ∧
        Keep [.s1, .s2, .t4] u t ∧ t.mem = u.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (loadBE32_ok (d := .s1) (tmp := .t4) (n := .a1) (off := 8) (by decide) (by decide)
    (by decide) (by decide) (by rw [hq]; exact CallLay.inRegions_sub r (by decide) (by decide)))
    fun u₁ e₁ => ?_
  subst e₁
  refine WP.mono (loadBE32_ok (d := .s2) (tmp := .t4) (n := .a1) (off := 12) (by decide) (by decide)
    (by decide) (by decide) (by
      simp only [RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, reduceCtorEq, ite_false, hq]
      exact CallLay.inRegions_sub r (by decide) (by decide))) fun u₂ e₂ => ?_
  subst e₂
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl⟩, rfl⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, lo_ext, hq,
      ← beWord_block8 _ _ (o := 0) (by decide)]
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, lo_ext, RegUpd.mem_write, hq,
      ← beWord_block8 _ _ (o := 4) (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The two blocks at `a1` into the halves. -/
theorem loadBlock2_run (u : State) {q : Addr} (hq : u.gpr .a1 = q)
    (r : InRegions (u.rd ++ u.wr) q 16) :
    WP isa (.block loadBlock2) u fun t =>
      lo (t.gpr .a3) = decodeWord (blockAt u.mem q) 0 ∧ lo (t.gpr .a4) = decodeWord (blockAt u.mem q) 4 ∧
      lo (t.gpr .s1) = decodeWord (blockAt u.mem (q + 8#64)) 0 ∧
      lo (t.gpr .s2) = decodeWord (blockAt u.mem (q + 8#64)) 4 ∧
        Keep [.a3, .a4, .s1, .s2, .t4] u t ∧ t.mem = u.mem := by
  unfold loadBlock2
  rw [List.append_assoc, WP.block_append_iff]
  obtain r8 : InRegions (u.rd ++ u.wr) q 8 := by
    obtain h := CallLay.inRegions_sub (off := 0) (l := 8) r (by decide) (by decide)
    rwa [BitVec.add_zero] at h
  refine WP.mono (loadBlock_run u hq r8) fun u₁ ⟨l₁, h₁, k₁, m₁⟩ => ?_
  refine WP.mono (loadHalves2_run u₁ (q := q) (by rw [k₁.gpr (by decide), hq]) (by rw [keep_reads k₁]; exact r))
    fun t ⟨l₂, h₂, k₂, m₂⟩ => ?_
  refine ⟨?_, ?_, by rw [l₂, m₁], by rw [h₂, m₁], (k₁.trans k₂).mono (by decide), m₂.trans m₁⟩
  · rw [k₂.gpr (by decide), l₁]
  · rw [k₂.gpr (by decide), h₁]

/-- Block B's halves to the block at `a1 + 8`. -/
theorem storeHalves2_run (u : State) {q : Addr} (hq : u.gpr .a1 = q) (w : InRegions u.wr q 16) :
    WP isa (.block (storeBE 4 xL2 tmp ptr 8 ++ storeBE 4 xR2 tmp ptr 12)) u fun t =>
      t.mem = writeBytes u.mem (q + 8#64) (beBytes 4 (u.gpr .s1) ++ beBytes 4 (u.gpr .s2)) ∧
      Keep [.t4] u t := by
  rw [WP.block_append_iff]
  refine WP.mono (storeBE_ok (v := .s1) (tmp := .t4) (n := .a1) (off := 8) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      rw [hq]; exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₁ e₁ => ?_
  subst e₁
  refine WP.mono (storeBE_ok (v := .s2) (tmp := .t4) (n := .a1) (off := 12) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      simp only [RegUpd.gpr_write, RegUpd.wr_write, reduceCtorEq, ite_false, hq]
      exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₂ e₂ => ?_
  subst e₂
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl⟩⟩
  · have h := WriteBytes.writeBytes_append u.mem (q + BitVec.ofNat 64 8) (beBytes 4 (u.gpr .s1))
      (beBytes 4 (u.gpr .s2)) (by simp only [beBytes_length]; decide)
    rw [beBytes_length, Offset.add_add] at h
    simp only [RegUpd.gpr_write, RegUpd.mem_write, reduceCtorEq, ite_false, hq]
    exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- The halves to the two blocks at `a1`, the next pair's pointer, and the
counter less two. -/
theorem storeBlock2_run (u : State) {q : Addr} (hq : u.gpr .a1 = q) (w : InRegions u.wr q 16) :
    WP isa (.block storeBlock2) u fun t =>
      t.mem = writeBytes (writeBytes u.mem q (beBytes 4 (u.gpr .a3) ++ beBytes 4 (u.gpr .a4))) (q + 8#64)
        (beBytes 4 (u.gpr .s1) ++ beBytes 4 (u.gpr .s2)) ∧
      t.gpr .a1 = q + 16#64 ∧ t.gpr .a2 = u.gpr .a2 - 2#64 ∧ Keep [.t4, .a1, .a2] u t := by
  unfold storeBlock2
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (storeBE_ok (v := .a3) (tmp := .t4) (n := .a1) (off := 0) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      rw [hq]; exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₁ e₁ => ?_
  subst e₁
  refine WP.mono (storeBE_ok (v := .a4) (tmp := .t4) (n := .a1) (off := 4) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun j hj => by
      simp only [RegUpd.gpr_write, RegUpd.wr_write, reduceCtorEq, ite_false, hq]
      exact CallLay.inRegions_sub w (by omega_using [hj]) (by decide)) fun u₂ e₂ => ?_
  subst e₂
  obtain hA := WriteBytes.writeBytes_append u.mem q (beBytes 4 (u.gpr .a3)) (beBytes 4 (u.gpr .a4)) (by
    simp only [beBytes_length]; decide)
  rw [beBytes_length] at hA
  rw [← List.append_assoc, WP.block_append_iff]
  let v := { { u with mem := writeBytes u.mem (u.gpr .a1 + BitVec.ofNat 64 0) (beBytes 4 (u.gpr .a3)) }.write
      .t4 (u.gpr .a3) with
    mem := writeBytes (writeBytes u.mem (u.gpr .a1 + BitVec.ofNat 64 0) (beBytes 4 (u.gpr .a3)))
      (u.gpr .a1 + BitVec.ofNat 64 4) (beBytes 4 (u.gpr .a4)) }.write .t4 (u.gpr .a4)
  obtain vm : v.mem = writeBytes u.mem q (beBytes 4 (u.gpr .a3) ++ beBytes 4 (u.gpr .a4)) := by
    simp only [v, RegUpd.mem_write, hq, BitVec.add_zero]; exact hA
  obtain vg : ∀ r, r ≠ .t4 → v.gpr r = u.gpr r := fun r hr => by
    simp only [v, RegUpd.gpr_write, hr, ite_false]
  refine WP.mono (storeHalves2_run v (q := q) (by rw [vg _ (by decide), hq]) (by
    simp only [v, RegUpd.wr_write]; exact w)) fun x ⟨xm, xk⟩ => ?_
  obtain x1 : x.gpr .a1 = q := by rw [xk.gpr (by decide), vg _ (by decide), hq]
  refine WP.mono (WP.keep [.a1, .a2] (Q := fun t => t.gpr .a1 = q + 16#64 ∧ t.gpr .a2 = x.gpr .a2 - 2#64 ∧
      t.mem = x.mem) (by brun [x1]) (by decide) rfl) fun t ⟨⟨t1, t2, tm⟩, tk⟩ => ⟨?_, t1, ?_, ?_⟩
  · rw [tm, xm, vm, vg _ (by decide), vg _ (by decide)]
  · rw [t2, xk.gpr (by decide), vg _ (by decide)]
  · refine ⟨fun r hr => ?_, tk.2.1.trans (xk.2.1.trans ?_), tk.2.2.trans (xk.2.2.trans ?_)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [tk.gpr (by simp [hr.2.1, hr.2.2]), xk.gpr (by simp [hr.1]), vg _ hr.1]
    · simp only [v, RegUpd.rd_write]
    · simp only [v, RegUpd.wr_write]

/-- `t1 := cnt >> 1`, the pairs left. -/
theorem pairsLeft_run (u : State) {k : Nat} (hk : k < 2 ^ 64) (h : u.gpr .a2 = BitVec.ofNat 64 k) :
    WP isa (.block [pairsLeft]) u fun t => t.gpr .t1 = BitVec.ofNat 64 (k / 2) ∧ t.mem = u.mem := by
  obtain e : BitVec.ofNat 64 k >>> 1 = BitVec.ofNat 64 (k / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [hk])]
  unfold pairsLeft
  brun [h, e]

/-- The body of the pairs' loop. -/
abbrev pairBody : Prog isa :=
  .seq (.block loadBlock2) (.seq cipher2Call (.block (storeBlock2 ++ [pairsLeft])))

theorem pair_step {S D : Addr} {n : Nat} {s₀ : State} (L : LoopEnv S D n s₀) {k : Nat}
    (hk : k + 2 ≤ n) {u : State} (I : EInv S D n true s₀ k u) :
    WP isa pairBody u
      (fun u' => EInv S D n true s₀ (k + 2) u' ∧ u'.gpr .t1 = BitVec.ofNat 64 ((n - (k + 2)) / 2)) := by
  have fit := L.fit
  obtain hrd : u.rd ++ u.wr = s₀.rd ++ s₀.wr := by rw [I.keep.2.1, I.keep.2.2]
  obtain dR : (⟨D, 8 * n⟩ : Region) ∈ u.wr := by rw [I.keep.2.2]; exact L.data
  obtain inD : InRegions u.wr (wAt D k) 16 :=
    ⟨_, dR, Offset.contains_base D (by omega_using [hk]) (by omega_using [hk, fit])⟩
  obtain inD' : InRegions (u.rd ++ u.wr) (wAt D k) 16 :=
    let ⟨r, hr, hc⟩ := inD; ⟨r, List.mem_append_right _ hr, hc⟩
  obtain e8 : wAt D k + 8#64 = wAt D (k + 1) := by
    rw [wAt, wAt, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Offset.add_add]; congr 2
  apply WP.seq
  refine WP.mono (loadBlock2_run u I.ptr inD') fun u₁ ⟨l₁, h₁, l₁', h₁', k₁, m₁⟩ => ?_
  obtain hK : scheduleAt u.mem S = scheduleAt s₀.mem S :=
    scheduleAt_eq_of_frame S I.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.keyData
  obtain Ku₁ : Keep loopRegs s₀ u₁ := (I.keep.trans k₁).mono (by decide)
  obtain E : LookEnv u₁ := by
    refine ⟨fun o ha ho => ?_, fun o ha ho => ?_, by rw [Ku₁.gpr (by decide), L.a7]; exact L.al,
      by rw [Ku₁.gpr (by decide), L.a7]; exact L.al8⟩
    · rw [Ku₁.gpr (by decide), L.a7, Ku₁.2.1, Ku₁.2.2]
      exact L.key o ha ho
    · rw [Ku₁.gpr (by decide), L.a7, Ku₁.2.1, Ku₁.2.2]
      exact L.key8 o ha ho
  apply WP.seq
  refine WP.mono (cipher2Call_run E) fun u₂ ⟨c₂, c₂', k₂, m₂⟩ => ?_
  obtain Ku₂ : Keep loopRegs s₀ u₂ := (Ku₁.trans k₂).mono (by decide)
  obtain wr₂ : u₂.wr = u.wr := by rw [k₂.2.2, k₁.2.2]
  obtain p₂ : u₂.gpr .a1 = wAt D k := by rw [k₂.gpr (by decide), k₁.gpr (by decide), I.ptr]
  rw [WP.block_append_iff]
  refine WP.mono (storeBlock2_run u₂ p₂ (by rw [wr₂]; exact inD)) fun u₃ ⟨m₃, p₃, c₃, k₃⟩ => ?_
  obtain hc₂ : u₂.gpr .a2 = BitVec.ofNat 64 (n - k) := by
    rw [k₂.gpr (by decide), k₁.gpr (by decide), I.cnt]
  obtain c₃' : u₃.gpr .a2 = BitVec.ofNat 64 (n - (k + 2)) := by
    rw [c₃, hc₂]; apply BitVec.eq_of_toNat_eq; simp; omega_using [hk]
  refine WP.mono (WP.keep [.t1] (pairsLeft_run u₃ (by omega_using [fit]) c₃') (by decide) rfl)
    fun u₄ ⟨⟨t₄, m₄⟩, k₄⟩ => ?_
  -- The memory after the stores.
  let M₁ := writeBytes u₂.mem (wAt D k) (beBytes 4 (u₂.gpr .a3) ++ beBytes 4 (u₂.gpr .a4))
  obtain f₁ := stored_frame u₂.mem (wAt D k) (u₂.gpr .a3) (u₂.gpr .a4)
  obtain f₂ := stored_frame M₁ (wAt D k + 8#64) (u₂.gpr .s1) (u₂.gpr .s2)
  obtain mem₄ : u₄.mem = writeBytes M₁ (wAt D k + 8#64) (beBytes 4 (u₂.gpr .s1) ++ beBytes 4 (u₂.gpr .s2)) := by
    rw [m₄, m₃]
  obtain subK : Region.Sub ⟨wAt D k, 8⟩ ⟨D, 8 * n⟩ := Offset.sub_base D (by omega_using [hk])
  obtain subK' : Region.Sub ⟨wAt D k + 8#64, 8⟩ ⟨D, 8 * n⟩ := by rw [e8]; exact Offset.sub_base D (by omega_using [hk])
  obtain other : ∀ b, b < n → b ≠ k → b ≠ k + 1 → blockAt u₄.mem (wAt D b) = blockAt u.mem (wAt D b) :=
    fun b hb hne hne' => by
      rw [mem₄, blockAt_frame f₂ fun r hr => ?_, blockAt_frame f₁ fun r hr => ?_, m₂, m₁]
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint D (by omega_using [hne]) (by omega_using [fit, hb]) (by omega_using [hk, fit])
      · simp only [List.mem_singleton] at hr; subst hr
        rw [e8]; exact Offset.disjoint D (by omega_using [hne']) (by omega_using [fit, hb]) (by omega_using [hk, fit])
  obtain Ku₄ : Keep loopRegs s₀ u₄ := ((Ku₂.trans k₃).trans k₄).mono (by decide)
  refine ⟨⟨by omega_using [hk], ?_, by rw [k₄.gpr (by decide), c₃'], Ku₄, fun b hb => ?_, fun b h1 h2 => ?_, ?_⟩, t₄⟩
  · rw [k₄.gpr (by decide), p₃, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wAt, wAt,
      Offset.add_add]
    congr 2
  · have e0 : u₁.gpr .a7 = S := by rw [Ku₁.gpr (by decide), L.a7]
    by_cases hbk : b = k
    · subst hbk
      obtain e1 := congrArg Prod.fst c₂
      obtain e2 := congrArg Prod.snd c₂
      simp only at e1 e2
      rw [mem₄, blockAt_frame f₂ fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          rw [e8]; exact Offset.disjoint D (by omega_using []) (by omega_using [fit, hk]) (by omega_using [fit, hk]),
        stored_block, e1, e2, l₁, h₁, m₁, e0, hK, I.rest b (by omega_using []) (by omega_using [hk]), blockOut_eq]
    · by_cases hbk' : b = k + 1
      · subst hbk'
        obtain e1 := congrArg Prod.fst c₂'
        obtain e2 := congrArg Prod.snd c₂'
        simp only at e1 e2
        rw [mem₄, ← e8, stored_block, e1, e2, l₁', h₁', m₁, e0, hK, e8, I.rest (k + 1) (by omega_using []) (by omega_using [hk]),
          blockOut_eq]
      · rw [other b (by omega_using [hk, hb]) hbk hbk']; exact I.done b (by omega_using [hb, hbk, hbk'])
  · rw [other b h2 (by omega_using [h1]) (by omega_using [h1])]; exact I.rest b (by omega_using [h1]) h2
  · rw [mem₄]
    refine I.frame.trans ?_
    rw [← m₁, ← m₂]
    refine (f₁.sub fun r hr => ?_).trans (f₂.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_cons_self, subK⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_cons_self, subK'⟩

/-- The pairs, while two blocks are left. -/
theorem pairs_run {S D : Addr} {n : Nat} {s₀ : State} (L : LoopEnv S D n s₀)
    {u : State} (I : EInv S D n true s₀ 0 u) (h1 : u.gpr .t1 = BitVec.ofNat 64 (n / 2)) :
    WP isa (.ite (.zero .t1) (.block []) (.loop pairBody (.nonzero .t1))) u
      (fun v => ∃ k, n - k < 2 ∧ EInv S D n true s₀ k v) := by
  obtain hn64 : n < 2 ^ 64 := by have := L.fit; omega_using [this]
  refine WP.ite (u.gpr .t1 == 0) (by rw [Steps.eval_zero]) (fun hz => WP.block_nil ⟨0, ?_, I⟩) (fun hz => ?_)
  · rw [h1, Steps.ofNat_beq_zero (by omega_using [hn64])] at hz
    have := of_decide_eq_true hz
    omega_using [this]
  rw [h1, Steps.ofNat_beq_zero (by omega_using [hn64])] at hz
  obtain hz' := of_decide_eq_false hz
  refine WP.loop (M := isa) (Q := fun v => ∃ k, n - k < 2 ∧ EInv S D n true s₀ k v)
    (fun m v => ∃ k, k + 2 ≤ n ∧ m = (n - k) / 2 ∧ EInv S D n true s₀ k v) ?_ (n / 2) u
    ⟨0, by omega_using [hz'], by omega_using [], I⟩
  intro m v ⟨k, hk, hm, J⟩
  refine WP.mono (pair_step L hk J) fun v' ⟨J', hz⟩ => ?_
  rw [Steps.eval_nonzero, hz, ofNat_bne_zero' (by omega_using [hn64])]
  by_cases e : (n - (k + 2)) / 2 = 0
  · left
    exact ⟨by simp [e], k + 2, by omega_using [e], J'⟩
  · right
    exact ⟨by simp [e], (n - (k + 2)) / 2, by omega_using [hk, hm], k + 2, by omega_using [e], rfl, J'⟩

/-- The last block, if one is left. -/
theorem last_run {S D : Addr} {n : Nat} {s₀ : State} (L : LoopEnv S D n s₀) {k : Nat}
    (hk : n - k < 2) {u : State} (I : EInv S D n true s₀ k u) :
    WP isa (.ite (.zero cnt) (.block []) (.seq (.block loadBlock) (.seq cipherCall (.block storeBlock)))) u
      (EInv S D n true s₀ n) := by
  obtain hn64 : n < 2 ^ 64 := by have := L.fit; omega_using [this]
  refine WP.ite (u.gpr .a2 == 0) (by rw [cnt, Steps.eval_zero]) (fun hz => WP.block_nil ?_) (fun hz => ?_)
  · rw [I.cnt, Steps.ofNat_beq_zero (by omega_using [hk])] at hz
    have := of_decide_eq_true hz
    obtain e : k = n := by have := I.le; omega_arith
    exact e ▸ I
  · rw [I.cnt, Steps.ofNat_beq_zero (by omega_using [hk])] at hz
    have := of_decide_eq_false hz
    obtain e : k + 1 = n := by have := I.le; omega_arith
    exact WP.mono (ecb_step L (by omega_using [this]) I) fun v ⟨J, _⟩ => e ▸ J

/-! ## Decryption's P-array

Decryption is encryption under the schedule with its P-array reversed
(`feistel_keyFor`), which `revP` makes in place: its first nine words
exchanged with its last nine (`revP_run`). -/

/-- `K` with its first `n` P-array entries exchanged with its last `n`. -/
def partRev (n : Nat) (K : Schedule) : Schedule :=
  Vector.ofFn fun i => if i.val < 18 ∧ (i.val < n ∨ 17 - n < i.val) then K.getD (17 - i.val) 0 else K[i]

/-- The schedule the block functions, which encrypt, run under to encrypt
(`up`) or decrypt under `K`. -/
def keyFor (up : Bool) (K : Schedule) : Schedule := if up then K else partRev 9 K

theorem getD_eq_get (K : Schedule) {i : Nat} (h : i < 1042) : K.getD i 0 = K[i] := by
  simp [Vector.getD, Array.getD, h]

/-- For any `K`: of `partRev n K`, the kernel would build the 1042 entries to see how many there are. -/
theorem getD_of_not_lt (K : Schedule) {i : Nat} (h : ¬ i < 1042) : K.getD i 0 = 0 := by
  simp [Vector.getD, Array.getD, h]

theorem getD_partRev_of_ge (n : Nat) (K : Schedule) {i : Nat} (hi : 18 ≤ i) :
    (partRev n K).getD i 0 = K.getD i 0 := by
  by_cases h : i < 1042
  · rw [partRev, getD_ofFn _ h, ite_eq_right (fun hc => absurd hc.1 (show ¬ i < 18 by omega_using [hi])),
      getD_eq_get _ h, Fin.getElem_fin]
  · rw [getD_of_not_lt _ h, getD_of_not_lt _ h]

theorem pEntry_partRev (K : Schedule) {i : Nat} (hi : i < 18) : pEntry (partRev 9 K) i = pEntry K (17 - i) := by
  rw [pEntry, partRev, getD_ofFn _ (by omega_using [hi]), ite_eq_left ⟨hi, by omega_using [hi]⟩, pEntry]

theorem f_partRev (n : Nat) (K : Schedule) (x : Word) : Spec.Blowfish.f (partRev n K) x = Spec.Blowfish.f K x := by
  have hs : ∀ j, ∀ y : Byte, sEntry (partRev n K) j y = sEntry K j y := fun j y =>
    getD_partRev_of_ge n K (by omega_using [])
  simp only [Spec.Blowfish.f, hs]

theorem iter_partRev (K : Schedule) {m : Nat} (hm : m ≤ 16) (st : Word × Word) :
    iter (partRev 9 K) id m st = iter K (17 - ·) m st := by
  induction m with
  | zero => simp only [iter, List.range_zero, List.foldl_nil]
  | succ m ih =>
    rw [iter_succ, iter_succ, ih (by omega_using [hm]), roundStep, roundStep, id_eq,
      pEntry_partRev K (show m < 18 by omega_using [hm])]
    dsimp only
    rw [f_partRev]

/-- Encryption under `keyFor up K` is encryption (`up`) or decryption under `K`. -/
theorem feistel_keyFor (up : Bool) (K : Schedule) (xL xR : Word) :
    feistel (keyFor up K) (ord true) xL xR = feistel K (ord up) xL xR := by
  cases up
  · rw [keyFor, ite_eq_right Bool.false_ne_true, feistel_eq, feistel_eq]
    have e1 : ord true = id := rfl
    have e2 : ord false = (17 - ·) := rfl
    rw [e1, e2, iter_partRev K (Nat.le_refl 16), id, id, pEntry_partRev K (show 16 < 18 by decide),
      pEntry_partRev K (show 17 < 18 by decide)]
  · rfl

theorem blockOut_keyFor (up : Bool) (K : Schedule) (b : Block) : blockOut (keyFor up K) true b = blockOut K up b := by
  rw [blockOut_eq, blockOut_eq, feistel_keyFor]

/-- Words `k` and `17 - k` of the P-array at `t1` exchanged. -/
theorem swapP_run (u : State) {P : Addr} {k : Nat} (hk : k < 9) (hp : u.gpr .t1 = P) (hal : P.toNat % 4 = 0)
    (hw : ∀ i < 18, InRegions u.wr (P + BitVec.ofNat 64 (4 * i)) 4) :
    WP isa (.block (swapP k)) u fun t =>
      t.mem = (u.mem.writeW (P + BitVec.ofNat 64 (4 * k)) (u.mem.readW (P + BitVec.ofNat 64 (4 * (17 - k))) 32)).writeW
        (P + BitVec.ofNat 64 (4 * (17 - k))) (u.mem.readW (P + BitVec.ofNat 64 (4 * k)) 32) ∧
      Keep [.t2, .t3] u t := by
  have ha : (P + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := al_add hal (by omega_using []) (by omega_using [hk])
  have hb : (P + BitVec.ofNat 64 (4 * (17 - k))).toNat % 4 = 0 := al_add hal (by omega_using []) (by omega_using [hk])
  have wa := hw k (by omega_using [hk])
  have wb := hw (17 - k) (by omega_using [hk])
  have rd : ∀ {a : Addr}, InRegions u.wr a 4 → InRegions (u.rd ++ u.wr) a 4 := fun ⟨r, hr, hc⟩ =>
    ⟨r, List.mem_append_right _ hr, hc⟩
  unfold swapP
  refine RISCV64.Steps.wp_lwu (by omega_using [hk]) (by rw [hp]) ha (rd wa) fun u₁ U₁ => ?_
  refine RISCV64.Steps.wp_lwu (by omega_using [hk]) (by rw [U₁.other _ (by decide), hp])
    hb (by rw [U₁.rd, U₁.wr]; exact rd wb) fun u₂ U₂ => ?_
  refine RISCV64.Steps.wp_sw (by omega_using [hk]) (by rw [U₂.other _ (by decide), U₁.other _ (by decide), hp])
    ha (by rw [U₂.wr, U₁.wr]; exact wa) fun u₃ U₃ => ?_
  refine RISCV64.Steps.wp_sw (by omega_using [hk])
    (by rw [U₃.gpr, U₂.other _ (by decide), U₁.other _ (by decide), hp])
    hb (by rw [U₃.wr, U₂.wr, U₁.wr]; exact wb) fun u₄ U₄ => WP.block_nil ?_
  refine ⟨?_, fun r hr => ?_, by rw [U₄.rd, U₃.rd, U₂.rd, U₁.rd], by rw [U₄.wr, U₃.wr, U₂.wr, U₁.wr]⟩
  · rw [U₄.mem, U₃.mem, U₃.gpr, U₂.gpr, U₂.mem, U₁.mem, U₂.other _ (by decide), U₁.gpr,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [U₄.gpr, U₃.gpr, U₂.other _ hr.2, U₁.other _ hr.1]

theorem partRev_get (n : Nat) (K : Schedule) {i : Nat} (hi : i < 1042) :
    (partRev n K)[i] = if i < 18 ∧ (i < n ∨ 17 - n < i) then K.getD (17 - i) 0 else K.getD i 0 := by
  simp only [partRev, Vector.getElem_ofFn, getD_eq_get _ hi]
  rfl

theorem partRev_zero (K : Schedule) : partRev 0 K = K := by
  apply Vector.ext; intro i hi
  rw [partRev_get _ _ hi, ite_eq_right (fun h => by omega_using [h.1, h.2]), getD_eq_get _ hi]

/-- One more pair of entries exchanged. -/
theorem partRev_swap (K : Schedule) {k : Nat} (hk : k < 9) :
    ((partRev k K).set k (pEntry (partRev k K) (17 - k)) (by omega_using [hk])).set (17 - k)
      (pEntry (partRev k K) k) (by omega_using [hk]) = partRev (k + 1) K := by
  apply Vector.ext; intro i hi
  rw [pEntry, pEntry, getD_eq_get _ (by omega_using [hk]), getD_eq_get _ (by omega_using [hk]),
    partRev_get _ _ (by omega_using [hk]), partRev_get _ _ (by omega_using [hk]), partRev_get _ _ hi]
  simp only [Vector.getElem_set]
  by_cases h1 : 17 - k = i
  · rw [ite_eq_left h1, ite_eq_right (fun h => by omega_using [h.2, hk]), ite_eq_left (by omega_using [hk, h1])]
    congr 1; omega_using [hk, h1]
  · rw [ite_eq_right h1]
    by_cases h2 : k = i
    · rw [ite_eq_left h2, ite_eq_right (fun h => by omega_using [h.2, hk]), ite_eq_left (by omega_using [hk, h2])]
      congr 1; omega_using [hk, h2]
    · rw [ite_eq_right h2, partRev_get _ _ hi]
      by_cases h3 : i < 18 ∧ (i < k ∨ 17 - k < i)
      · rw [ite_eq_left h3, ite_eq_left (by omega_using [h3.1, h3.2])]
      · rw [ite_eq_right h3, ite_eq_right (by omega_using [h1, h2, h3])]

/-- A swap's memory, as schedules: the entries exchanged. -/
theorem scheduleAt_swap (m : Mem) (S : Addr) {k n : Nat} (hk : k = n) (hn : n < 9) (K : Schedule)
    (hK : scheduleAt m S = partRev n K) :
    scheduleAt ((m.writeW (S + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4 * k))
        (m.readW (S + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4 * (17 - k))) 32)).writeW
        (S + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4 * (17 - k)))
        (m.readW (S + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4 * k)) 32)) S = partRev (n + 1) K := by
  subst hk
  rw [Offset.add_add, Offset.add_add, scheduleAt_writeW_P _ _ (by omega_using [hn]),
    scheduleAt_writeW_P _ _ (by omega_using [hn]), ← pEntry_read _ _ (by omega_using [hn]),
    ← pEntry_read _ _ (by omega_using [hn]), hK, partRev_swap K hn]

/-- The P-array of the schedule at `S` reversed, if decrypting. -/
theorem revP_run (u : State) (up : Bool) {b : Reg} {o : Nat} {S : Addr} (ho : o + 2 < 2048)
    (hS : u.gpr b + BitVec.ofNat 64 o = S) (hal : S.toNat % 4 = 0)
    (hw : ∀ i < 18, InRegions u.wr (S + BitVec.ofNat 64 (4096 + 4 * i)) 4) :
    WP isa (.block (revP up b o)) u fun t =>
      scheduleAt t.mem S = keyFor up (scheduleAt u.mem S) ∧ Keep [.t1, .t2, .t3] u t ∧
        Frame [⟨S + BitVec.ofNat 64 4096, 72⟩] u.mem t.mem := by
  cases up
  · simp only [revP, keyFor, Bool.false_eq_true, ite_false]
    rw [WP.block_append_iff]
    have hP : (S + BitVec.ofNat 64 4096).toNat % 4 = 0 := al_add hal (by decide) (by decide)
    refine RISCV64.Steps.wp_addi (by decide) fun a₁ A₁ => ?_
    refine RISCV64.Steps.wp_addi (by decide) fun a₂ A₂ => ?_
    refine RISCV64.Steps.wp_addi (show o + pOff - 4094 < 2048 by simp only [pOff]; omega_using [ho])
      fun a A₃ => WP.block_nil ?_
    have a1 : a.gpr .t1 = S + BitVec.ofNat 64 4096 := by
      rw [A₃.gpr, A₂.gpr, A₁.gpr, ← hS, Offset.add_add _ 2047 2047, Offset.add_add _ (2047 + 2047),
        Offset.add_add _ o 4096]
      exact congrArg (fun z => u.gpr b + BitVec.ofNat 64 z) (by simp only [pOff]; omega_using [ho])
    have am : a.mem = u.mem := by rw [A₃.mem, A₂.mem, A₁.mem]
    have ak : Keep [.t1] u a := ⟨fun r hr => by
        have hr' : r ≠ .t1 := fun h => hr (h ▸ List.mem_singleton_self _)
        rw [A₃.other _ hr', A₂.other _ hr', A₁.other _ hr'],
      by rw [A₃.rd, A₂.rd, A₁.rd], by rw [A₃.wr, A₂.wr, A₁.wr]⟩
    have inv : ∀ n ≤ 9, ∀ v : State, v.gpr .t1 = S + BitVec.ofNat 64 4096 → v.wr = u.wr →
        scheduleAt v.mem S = partRev (9 - n) (scheduleAt u.mem S) →
        Frame [⟨S + BitVec.ofNat 64 4096, 72⟩] u.mem v.mem →
        WP isa (.block ((List.range' (9 - n) n).flatMap swapP)) v fun t =>
          scheduleAt t.mem S = partRev 9 (scheduleAt u.mem S) ∧ Keep [.t2, .t3] v t ∧
            Frame [⟨S + BitVec.ofNat 64 4096, 72⟩] u.mem t.mem := by
      intro n
      induction n with
      | zero =>
        intro _ v _ _ hK hF
        exact WP.block_nil ⟨by rw [hK], Keep.refl _ _, hF⟩
      | succ n ih =>
        intro hn v v1 vw hK hF
        rw [List.range'_succ, List.flatMap_cons, WP.block_append_iff]
        have hw' : ∀ i < 18, InRegions v.wr (S + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4 * i)) 4 := fun i hi => by
          rw [vw, Offset.add_add]; exact hw i hi
        refine WP.mono (swapP_run v (k := 9 - (n + 1)) (by omega_using [hn]) v1 hP hw')
          fun w ⟨wm, wk⟩ => ?_
        have hw2 : scheduleAt w.mem S = partRev (9 - n) (scheduleAt u.mem S) := by
          rw [wm, show 9 - n = 9 - (n + 1) + 1 by omega_using [hn]]
          exact scheduleAt_swap _ _ rfl (by omega_using [hn]) _ hK
        have hfw : Frame [⟨S + BitVec.ofNat 64 4096, 72⟩] v.mem w.mem := by
          rw [wm]
          exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
            (Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn]))).writeW
            (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn]))
        rw [show 9 - (n + 1) + 1 = 9 - n by omega_using [hn]]
        refine WP.mono (ih (by omega_using [hn]) w (by rw [wk.gpr (by decide), v1]) (by rw [wk.2.2, vw]) hw2
          (hF.trans hfw)) fun t ⟨tK, tk, tF⟩ => ⟨tK, (wk.trans tk).mono (by decide), tF⟩
    have h9 := inv 9 (Nat.le_refl 9) a a1 (by rw [ak.2.2]) (by rw [am, Nat.sub_self, partRev_zero])
      (by rw [am]; exact Frame.refl _ _)
    rw [Nat.sub_self] at h9
    rw [List.range_eq_range']
    refine WP.mono h9 fun t ⟨tK, tk, tF⟩ => ⟨tK, (ak.trans tk).mono (by decide), tF⟩
  · simp only [revP, keyFor, ite_true]
    exact WP.block_nil ⟨rfl, Keep.refl _ _, Frame.refl _ _⟩

/-! ## The frame holding the schedule -/

/-- A schedule copied byte for byte. -/
theorem scheduleAt_copy {m m' : Mem} {p q : Addr}
    (h : ∀ i < 4168, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    scheduleAt m' q = scheduleAt m p := by
  apply Vector.ext; intro i hi
  simp only [scheduleAt, Vector.getElem_ofFn]
  split
  · rw [h _ (by omega_arith), h _ (by omega_arith), h _ (by omega_arith), h _ (by omega_arith)]
  · rw [h _ (by omega_using [hi]), h _ (by omega_using [hi]), h _ (by omega_using [hi]), h _ (by omega_using [hi])]

/-- `Region.Disjoint` as `Mem.Sep`. -/
theorem sep_of_disjoint {r₁ r₂ : Region} (h : r₁.Disjoint r₂) : Mem.Sep r₁.base r₁.len r₂.base r₂.len :=
  fun x hx hy => h x (by simp only [Region.Contains]; omega_using [hx]) (by simp only [Region.Contains]; omega_using [hy])

/-- What the frame's body may assume: the schedule readable, the `n` blocks
writable, apart from each other and from the 4176 bytes below the stack
pointer, the blocks not wrapping around. -/
structure MainPre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .a0, 4168⟩]
  wr : (⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩ : Region) ∈ s.wr
  keyData : (⟨s.gpr .a0, 4168⟩ : Region).Disjoint ⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩
  fit : (s.gpr .a1).toNat + 8 * (s.gpr .a2).toNat ≤ 2 ^ 64
  al : s.sp.toNat % 16 = 0
  sp : 4176 ≤ s.sp.toNat
  stackKey : (⟨s.sp - 4176, 4176⟩ : Region).Disjoint ⟨s.gpr .a0, 4168⟩
  stackData : (⟨s.sp - 4176, 4176⟩ : Region).Disjoint ⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩

/-- The schedule's length, as `slli` builds it. -/
theorem shl_4168 : BitVec.ofNat 64 1042 <<< 2 = BitVec.ofNat 64 4168 := by decide

theorem main_wp (up : Bool) {s : State} (h : MainPre s) (hn : 0 < (s.gpr .a2).toNat) :
    WP isa (inFrame (ecbMain up)) s fun s' => (∀ b < (s.gpr .a2).toNat,
      blockAt s'.mem (wAt (s.gpr .a1) b) =
        blockOut (scheduleAt s.mem (s.gpr .a0)) up (blockAt s.mem (wAt (s.gpr .a1) b))) ∧
      Frame [⟨s.sp - 4176, 4176⟩, ⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩] s.mem s'.mem ∧
      s'.gpr .ra = s.gpr .ra := by
  have fit := h.fit
  let D := s.gpr .a1
  let n := (s.gpr .a2).toNat
  obtain hF : (frameBase s) = s.sp - 4176 := frameBase_eq s
  obtain hFal : (frameBase s).toNat % 16 = 0 := frameBase_al s h.al h.sp
  refine inFrame_wp h.sp ?_
  unfold ecbMain
  -- The frame, and the schedule's length.
  apply WP.seq
  refine WP.mono (WP.keep [.a7, .t0, .t4] (Q := fun t => t.gpr .a7 = (frameBase s) ∧ t.gpr .t0 = (frameBase s) ∧
      t.gpr .t4 = BitVec.ofNat 64 4168 ∧ t.mem = s.mem) (by
    unfold li4168
    brun [inner_sp, inner_mem, shl_4168]
    all_goals rfl) (by decide) rfl) fun a ⟨⟨a7, a0, a4, am⟩, ak⟩ => ?_
  obtain ag : ∀ r, r ∉ [Reg.a7, .t0, .t4] → a.gpr r = s.gpr r := fun r hr => ak.gpr hr
  have ard : a.rd = s.rd := ak.2.1
  have awr : a.wr = (inner s).wr := ak.2.2
  -- The schedule copied into the frame.
  apply WP.seq
  refine WP.mono (copyLoop_ok (tmp := .t1) (src := .a0) (dst := .t0) (cnt := .t4) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) a (N := 4168) (by decide) (by decide) a4
    (fun i hi => ⟨⟨s.gpr .a0, 4168⟩, by rw [ard, h.rd]; simp,
      by rw [ag _ (by decide)]; exact Offset.contains_base _ (by omega) (by omega)⟩)
    (fun i hi => by rw [awr, a0]; exact frame_in s (by omega) (by omega))
    (by
      rw [a0, ag _ (by decide)]
      intro x hx hy
      obtain hx' : (x - (s.sp - BitVec.ofNat 64 4176)).toNat < 4176 := by rw [← frameBase_eq]; omega
      exact sep_of_disjoint h.stackKey x hx' hy))
    fun c₁ ⟨cc, cf₁, ck⟩ => ?_
  rw [a0, ag .a0 (by decide), am] at cc
  rw [a0, am] at cf₁
  obtain c₁7 : c₁.gpr .a7 = (frameBase s) := (ck.gpr (by decide)).trans a7
  obtain c₁wr : c₁.wr = (inner s).wr := ck.2.2.trans awr
  -- The copy's P-array reversed, if decrypting.
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (revP_run c₁ up (b := .a7) (o := 0) (S := frameBase s) (by decide)
    (by rw [c₁7]; exact BitVec.add_zero _) (by omega) (fun i hi => by
      rw [c₁wr]; exact frame_in s (by omega) (by omega))) fun c ⟨rK, rk, rF⟩ => ?_
  obtain cg : ∀ r, r ∉ [Reg.t1, .a0, .t0, .t4, .t1, .t2, .t3] → r ∉ [Reg.a7, .t0, .t4] → c.gpr r = s.gpr r :=
    fun r h1 h2 => ((ck.trans rk).gpr h1).trans (ag r h2)
  obtain c7 : c.gpr .a7 = (frameBase s) := (rk.gpr (by decide)).trans c₁7
  obtain cwr : c.wr = (inner s).wr := rk.2.2.trans c₁wr
  obtain cf : Frame [⟨frameBase s, 4168⟩] s.mem c.mem :=
    cf₁.trans (rF.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩)
  obtain hdata : ∀ b < n, blockAt c.mem (wAt D b) = blockAt s.mem (wAt D b) := fun b hb =>
    blockAt_frame cf fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((h.stackData.sub_left (r₁' := ⟨(frameBase s), 4168⟩) (by rw [hF]; exact Region.sub_prefix (by decide))).sub_right
        (r₂' := ⟨wAt D b, 8⟩) (Offset.sub_base _ (by omega))).symm
  obtain hK : scheduleAt c.mem (frameBase s) = keyFor up (scheduleAt s.mem (s.gpr .a0)) := by
    rw [rK, scheduleAt_copy cc]
  -- The blocks.
  obtain L : LoopEnv (frameBase s) D n c := by
    refine ⟨c7, by omega, by omega, fun o ha ho => ?_, fun o ha ho => ?_, ?_, ?_, fit⟩
    · obtain ⟨r, hr, hc⟩ := frame_in s (o := o) (n := 4) (by omega) (by omega)
      exact ⟨r, List.mem_append_right _ (by rw [cwr]; exact hr), hc⟩
    · obtain ⟨r, hr, hc⟩ := frame_in s (o := o) (n := 8) (by omega) (by omega)
      exact ⟨r, List.mem_append_right _ (by rw [cwr]; exact hr), hc⟩
    · rw [cwr, inner_wr]; simp only [List.mem_cons]; exact .inr (.inr (.inr h.wr))
    · rw [hF]; exact h.stackData.sub_left (Region.sub_prefix (by decide))
  obtain I0 : EInv (frameBase s) D n true c 0 c :=
    ⟨by omega, by rw [cg .a1 (by decide) (by decide)]; simp [wAt, D],
      by rw [cg .a2 (by decide) (by decide)]; simp [n], Keep.refl _ _,
      fun b hb => absurd hb (by omega), fun _ _ _ => rfl, Frame.refl _ _⟩
  obtain hn64 : n < 2 ^ 64 := by omega
  -- `ra` to `a0` while the block functions are called.
  refine RISCV64.Steps.wp_mv (d := .a0) (n := .ra) fun c₀ u₀ => ?_
  obtain k₀ : Keep [.a0] c c₀ := ⟨fun r hr => u₀.other r (by simpa using hr), u₀.rd, u₀.wr⟩
  refine WP.mono (WP.keep [.t1] (pairsLeft_run c₀ hn64 (by
      rw [k₀.gpr (by decide), cg .a2 (by decide) (by decide)]; simp [n]))
    (by decide) rfl) fun c' ⟨⟨c1, cm₀⟩, ck₀⟩ => ?_
  obtain ck' : Keep [.a0, .t1] c c' := k₀.trans ck₀
  obtain cm : c'.mem = c.mem := cm₀.trans u₀.mem
  obtain ca0 : c'.gpr .a0 = s.gpr .ra := by
    rw [ck₀.gpr (by decide), u₀.gpr, cg .ra (by decide) (by decide)]
  obtain L' : LoopEnv (frameBase s) D n c' := by
    refine ⟨by rw [ck'.gpr (by decide), c7], L.al, L.al8, ?_, ?_, ?_, L.keyData, fit⟩
    · rw [keep_reads ck']; exact L.key
    · rw [keep_reads ck']; exact L.key8
    · rw [ck'.2.2]; exact L.data
  obtain I0' : EInv (frameBase s) D n true c' 0 c' :=
    ⟨by omega, by rw [ck'.gpr (by decide)]; exact I0.ptr, by rw [ck'.gpr (by decide)]; exact I0.cnt,
      Keep.refl _ _, fun b hb => absurd hb (by omega), fun _ _ _ => rfl, Frame.refl _ _⟩
  apply WP.seq
  refine WP.mono (pairs_run L' I0' c1) fun d ⟨k, hk, J⟩ => ?_
  apply WP.seq
  refine WP.mono (last_run L' hk J) fun e₀ E => ?_
  -- `ra` back.
  apply WP.seq
  refine RISCV64.Steps.wp_mv (d := .ra) (n := .a0) fun e u₁ => WP.block_nil ?_
  obtain era : e.gpr .ra = s.gpr .ra := by rw [u₁.gpr, E.keep.gpr (by decide), ca0]
  obtain em : e.mem = e₀.mem := u₁.mem
  obtain e7 : e.gpr .a7 = (frameBase s) := by
    rw [u₁.other _ (by decide)]; exact (E.keep.gpr (by decide)).trans (by rw [ck'.gpr (by decide), c7])
  obtain ewr : e.wr = (inner s).wr := u₁.wr.trans (E.keep.2.2.trans (ck'.2.2.trans cwr))
  -- The frame zeroed.
  unfold wipe
  apply WP.seq
  refine WP.mono (WP.keep [.t1, .t0, .t4] (Q := fun t => t.gpr .t0 = (frameBase s) ∧ t.gpr .t4 = BitVec.ofNat 64 522 ∧
      t.gpr .t1 = 0#64 ∧ t.mem = e.mem) (by brun [e7]) (by decide) rfl) fun f ⟨⟨f0, f4, f1, fm⟩, fk⟩ => ?_
  refine WP.mono (fillLoop_ok (v := .t1) (ptr := .t0) (cnt := .t4) (by decide) (by decide) (by decide) f
    (N := 522) (by decide) (by decide) f4 (by rw [f0]; omega)
    (fun i hi => by rw [fk.2.2, ewr, f0]; exact frame_in s (by omega) (by omega)))
    fun t ⟨_, tf, tk⟩ m u fl => ⟨fun b hb => ?_, ?_, ?_⟩
  · rw [f0, fm] at tf
    show blockAt m (wAt D b) = _
    -- The `free` loses the frame's bytes, which lie apart from the data.
    rw [blockAt_frame fl fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ((h.stackData.sub_left (r₁' := ⟨(frameBase s), 4176⟩) (by rw [hF]; exact Region.sub_prefix (by decide))).sub_right
          (r₂' := ⟨wAt D b, 8⟩) (Offset.sub_base _ (by omega))).symm,
      blockAt_frame tf fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ((h.stackData.sub_left (r₁' := ⟨(frameBase s), 8 * 522⟩) (by rw [hF]; exact Region.sub_prefix (by decide))).sub_right
          (r₂' := ⟨wAt D b, 8⟩) (Offset.sub_base _ (by omega))).symm,
      em, E.done b hb, cm, hK, blockOut_keyFor, hdata b hb]
  · rw [f0, fm] at tf
    rw [← cm] at cf
    show Frame _ s.mem m
    rw [em] at tf
    refine (((cf.sub fun r hr => ?_).trans (E.frame.sub fun r hr => ?_)).trans (tf.sub fun r hr => ?_)).trans
      (fl.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, by rw [← hF]; exact Region.sub_prefix (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun x hx => hx⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, by rw [← hF]; exact Region.sub_prefix (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, by rw [← hF]; exact fun x hx => hx⟩
  · show t.gpr .ra = s.gpr .ra
    rw [tk.gpr (by decide), fk.gpr (by decide), era]

/-! ## The function -/

/-- What ECB may assume: the schedule readable, the `n` blocks writable,
apart from each other and from the 4256 bytes below the stack pointer (the
saved registers' frame and the schedule's), the blocks not wrapping around. -/
structure EcbPre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .a0, 4168⟩]
  wr : s.wr = [⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩]
  keyData : (⟨s.gpr .a0, 4168⟩ : Region).Disjoint ⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩
  fit : (s.gpr .a1).toNat + 8 * (s.gpr .a2).toNat ≤ 2 ^ 64
  al : s.sp.toNat % 16 = 0
  sp : 4256 ≤ s.sp.toNat
  stackKey : (⟨s.sp - 4256, 4256⟩ : Region).Disjoint ⟨s.gpr .a0, 4168⟩
  stackData : (⟨s.sp - 4256, 4256⟩ : Region).Disjoint ⟨s.gpr .a1, 8 * (s.gpr .a2).toNat⟩

theorem save_eq : (Instr.addSp rowPtr 0 :: saved.map fun (r, d) => Instr.store .d r rowPtr d) =
    ([.addSp .t0 0] : List Instr) ++ Spill.saveCode .t0 saved := rfl

theorem restore_eq : (Instr.addSp rowPtr 0 :: saved.map fun (r, d) => Instr.load .d r rowPtr d) =
    ([.addSp .t0 0] : List Instr) ++ Spill.restoreCode .t0 saved := rfl

theorem saved_ok : ∀ p ∈ saved, p.2 % 8 = 0 ∧ p.2 < 2048 := by decide
theorem saved_in : ∀ p ∈ saved, 0 ≤ p.2 ∧ p.2 + 8 ≤ 0 + 80 := by decide
theorem saved_t0 : ∀ p ∈ saved, p.1 ≠ .t0 := by decide

theorem ecb_wp (up : Bool) {s : State} (h : EcbPre s) :
    WP isa (Impl.Blowfish.RISCV64.ecb up) s fun s' => (∀ b < (s.gpr .a2).toNat,
      blockAt s'.mem (wAt (s.gpr .a1) b) =
        blockOut (scheduleAt s.mem (s.gpr .a0)) up (blockAt s.mem (wAt (s.gpr .a1) b))) ∧
      (∀ p ∈ saved, s'.gpr p.1 = s.gpr p.1) ∧ s'.gpr .ra = s.gpr .ra := by
  have fit := h.fit
  have hsp := h.sp
  let D := s.gpr .a1
  let n := (s.gpr .a2).toNat
  unfold Impl.Blowfish.RISCV64.ecb
  refine WP.ite (s.gpr .a2 == 0) (by rw [cnt, Steps.eval_zero]) (fun hz => ?_) (fun hz => ?_)
  · have hn : (s.gpr .a2).toNat = 0 := by simp only [beq_iff_eq] at hz; simp [hz]
    exact WP.block_nil ⟨fun b hb => absurd hb (by omega_using [hn]), fun _ _ => rfl, rfl⟩
  obtain hn : 0 < n := by
    have : s.gpr .a2 ≠ 0 := by simpa using hz
    have : (s.gpr .a2).toNat ≠ 0 := fun e => this (BitVec.eq_of_toNat_eq e)
    omega
  -- The saved registers' frame, at `B`, above the schedule's, at `P`.
  let B := s.sp - BitVec.ofNat 64 80
  let P := s.sp - BitVec.ofNat 64 4256
  obtain hB : B.toNat = s.sp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega_using [hsp]), BitVec.toNat_ofNat]
  obtain eB : B = P + BitVec.ofNat 64 4176 := by
    apply BitVec.eq_of_toNat_eq
    simp only [B, P, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using []
  obtain eP : B - (4176 : BitVec 64) = P := by
    show B - BitVec.ofNat 64 4176 = P; rw [eB, BitVec.add_sub_cancel]
  obtain sB : Region.Sub ⟨B, 80⟩ ⟨P, 4256⟩ := by rw [eB]; exact Offset.sub_base P (by omega_using [])
  obtain dB : (⟨B, 80⟩ : Region).Disjoint ⟨s.gpr .a1, 8 * n⟩ := h.stackData.sub_left sB
  obtain dK : (⟨B, 80⟩ : Region).Disjoint ⟨s.gpr .a0, 4168⟩ := h.stackKey.sub_left sB
  refine WP.alloc (n := savedBytes) (by decide) (by unfold savedBytes; omega_using [hsp]) ?_
  -- The registers saved.
  apply WP.seq
  rw [save_eq, WP.block_append_iff]
  have asp : (allocd savedBytes s).sp = B := rfl
  have amem : (allocd savedBytes s).mem = s.mem := rfl
  refine WP.mono (WP.rdwr (WP.keep [.t0] (Q := fun t => t.gpr .t0 = B ∧ t.mem = s.mem) (by
    brun [asp, amem]) (by decide) rfl)) fun a ⟨⟨⟨a0, am⟩, ak⟩, ard, awr, asp'⟩ => ?_
  obtain ag : ∀ r, r ≠ .t0 → a.gpr r = s.gpr r := fun r hr => ak.gpr (by simp [hr])
  have awr' : a.wr = ⟨B, 80⟩ :: s.wr := awr
  obtain hBal : B.toNat % 16 = 0 := by rw [hB]; have := h.al; omega_using [this]
  refine Spill.save_ok (b := .t0) (by rw [a0]; omega_using [hBal]) saved_ok (fun p hp => ?_) ?_
  · have := saved_in p hp
    rw [awr', a0]
    exact ⟨_, List.mem_cons_self, Offset.contains_base B (by omega_using [this]) (by omega_using [this])⟩
  rw [a0]
  let Ms := Spill.saveMem a.mem B a.gpr saved
  obtain fs : Frame [⟨B, 80⟩] s.mem Ms := by
    rw [← am]
    exact Spill.saveMem_frame_base (fun p hp => (saved_in p hp).2) (by decide) _ _ _
  let b : State := { a with mem := Ms }
  have bg : ∀ r, r ≠ .t0 → b.gpr r = s.gpr r := ag
  obtain hb : MainPre b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show a.rd = _; rw [ard, bg _ (by decide)]; exact h.rd
    · show _ ∈ a.wr
      rw [awr', bg _ (by decide), bg _ (by decide), h.wr]; simp
    · rw [bg _ (by decide), bg _ (by decide), bg _ (by decide)]; exact h.keyData
    · rw [bg _ (by decide), bg _ (by decide)]; exact fit
    · show a.sp.toNat % 16 = 0; rw [asp', asp]; exact hBal
    · show 4176 ≤ a.sp.toNat; rw [asp', asp, hB]; omega_using [hsp]
    · show (⟨a.sp - _, _⟩ : Region).Disjoint _
      rw [asp', asp, eP, bg _ (by decide)]; exact h.stackKey.sub_left (Region.sub_prefix (by decide))
    · show (⟨a.sp - _, _⟩ : Region).Disjoint _
      rw [asp', asp, eP, bg _ (by decide), bg _ (by decide)]; exact h.stackData.sub_left (Region.sub_prefix (by decide))
  obtain hbn : 0 < (b.gpr .a2).toNat := by rw [bg _ (by decide)]; exact hn
  refine WP.block_nil ?_
  apply WP.seq
  refine WP.mono (WP.rdwr (main_wp up hb hbn)) fun e ⟨⟨eblk, efr, era⟩, erd, ewr, esp⟩ => ?_
  -- The registers restored.
  rw [restore_eq, WP.block_append_iff]
  refine WP.mono (WP.keep [.t0] (Q := fun t => t.gpr .t0 = e.sp ∧ t.mem = e.mem) (by brun) (by decide) rfl)
    fun e₁ ⟨⟨e0, em⟩, ek⟩ => ?_
  obtain eB' : e.sp = B := by rw [esp]; exact asp'.trans asp
  obtain hsv : Spill.Saved B a.gpr saved e₁.mem := by
    rw [em]
    refine (Spill.saveMem_saved (by decide) a.mem B a.gpr).frame_in saved_in efr fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show (⟨B + BitVec.ofNat 64 0, 80⟩ : Region).Disjoint ⟨a.sp - _, _⟩
      rw [asp', asp, eP, BitVec.add_zero, eB]
      exact Offset.disjoint_base P (by decide) (by have := P.isLt; omega_using [])
    · rw [BitVec.add_zero, bg _ (by decide), bg _ (by decide)]; exact dB
  refine WP.mono (Spill.restore_wp (B := B) (by omega_using [hBal]) (by rw [e0, eB']) saved_ok (by decide) (fun p hp => ?_)
    hsv) fun t R m u fl => ⟨fun i hi => ?_, fun p hp => ?_, ?_⟩
  · have := saved_in p hp
    rw [ek.2.1, ek.2.2, ewr]
    exact ⟨_, List.mem_append_right _ (by show _ ∈ a.wr; rw [awr']; exact List.mem_cons_self),
      Offset.contains_base B (by omega_using [this]) (by omega_using [this])⟩
  · show blockAt m _ = _
    have := eblk i (by rw [bg _ (by decide)]; exact hi)
    rw [bg _ (by decide), bg _ (by decide)] at this
    -- The `free` loses the frame's bytes, which lie apart from the data.
    rw [blockAt_frame fl fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (dB.sub_right (r₂' := ⟨wAt D i, 8⟩) (Offset.sub_base _ (by omega_using [hi]))).symm,
      R.mem, em, this]
    show blockOut (scheduleAt Ms _) up (blockAt Ms _) = _
    rw [scheduleAt_eq_of_frame _ fs fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dK.symm,
      blockAt_frame fs fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (dB.sub_right (r₂' := ⟨wAt D i, 8⟩) (Offset.sub_base _ (by omega_using [hi]))).symm]
  · show t.gpr p.1 = _
    rw [R.gpr p hp, ag _ (saved_t0 p hp)]
  · show t.gpr .ra = _
    rw [R.other _ (by decide), ek.gpr (by decide), era]
    exact ag _ (by decide)

end VG.Proof.Blowfish.RISCV64
