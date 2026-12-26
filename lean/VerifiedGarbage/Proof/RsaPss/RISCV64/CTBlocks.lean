module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
public import VerifiedGarbage.Proof.RsaOaep.RISCV64.CTBlocks
public import VerifiedGarbage.Impl.RsaPss.RISCV64
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
meta import VerifiedGarbage.Proof.RsaOaep.RISCV64.CTBlocks
meta import VerifiedGarbage.Impl.RsaPss.RISCV64

/-!
# RSASSA-PSS verification on RISC-V: the taint checks

Untrusted: everything here is checked by Lean. As on PPC64LE
(`Proof/RsaPss/PPC64LE/CTTab.lean`): the code between the calls, checked
by the taint analysis from the stack pointer and the registers that hold
public values (`two_taint`), with `s1`, `s3` and `s4` where a block computes
`hLen` from them (`dLen`); the blocks that use a hash function's block size
for each of its sizes, and those with other immediates, with the same code
without its immediates (`zImm`). Every address and branch depends only on the pointers,
the lengths and the salt-length mode: `EM`, `DB`, `M'` and the digests are
only loaded, stored, masked and compared, the position of `DB`'s first
nonzero byte and the salt's length only masked.
-/

@[expose] public section

namespace VG.Proof.RsaPss.RISCV64

open VG VG.RISCV64 VG.Impl.RsaPss.RISCV64 VG.Proof.RsaPkcs1Sig.RISCV64
open VG.Impl.RsaOaep.RISCV64 (save restore oSt oDig)
open VG.Impl.Hmac.Stream.RISCV64 (Hash mov)
open VG.Proof.RsaOaep.RISCV64 (zImm isSome_check_of_zImm)

section
variable {α : Type} {Φ : α → State → Prop} (H : Hash)

theorem entry_taint (h : Pins Φ [.a0]) : RelCT isa (Two Φ) (.block (save ++ prologue)) fun _ _ => True :=
  two_taint [.a0] h (by taint_decide)

/-- `hlen`'s subtraction, after its load. -/
theorem hlenSub_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block [.sub .s4 .s4 .a0]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem fail_taint (h : Pins Φ []) : RelCT isa (Two Φ) fail fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem chkEm_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block chkEm) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem expLen_taint (h : Pins Φ [.s7]) : RelCT isa (Two Φ) expLen fun _ _ => True :=
  two_taint [.s7] h (by taint_decide)

theorem chkSalt_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block chkSalt) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem pubArgs_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block pubArgs) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem acc0_taint (h : Pins Φ [.s5, .s1, .s3]) : RelCT isa (Two Φ) (.block acc0) fun _ _ => True :=
  two_taint [.s5, .s1, .s3] h (by taint_decide)

theorem spill_taint (h : Pins Φ [.s5]) : RelCT isa (Two Φ) (.block spill) fun _ _ => True :=
  two_taint [.s5] h (by taint_decide)

theorem reload_taint (h : Pins Φ [.s5]) : RelCT isa (Two Φ) (.block reload) fun _ _ => True :=
  two_taint [.s5] h (by taint_decide)

theorem dbArgs_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block dbArgs) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem clearTop_taint (h : Pins Φ [.s5, .s3]) : RelCT isa (Two Φ) (.block clearTop) fun _ _ => True :=
  two_taint [.s5, .s3] h (by taint_decide)

theorem scan_taint (h : Pins Φ [.s5, .s3, .s4]) : RelCT isa (Two Φ) scan fun _ _ => True :=
  two_taint [.s5, .s3, .s4] h (by taint_decide)

theorem posCheck_taint (h : Pins Φ [.s5, .s1]) : RelCT isa (Two Φ) (.block posCheck) fun _ _ => True :=
  two_taint [.s5, .s1] h (by taint_decide)

theorem lenCheck_taint (h : Pins Φ [.s7]) : RelCT isa (Two Φ) lenCheck fun _ _ => True :=
  two_taint [.s7] h (by taint_decide)

theorem mPrefix8_taint (h : Pins Φ [.s5, .s1, .s2, .s3, .s4]) :
    RelCT isa (Two Φ) (mPrefix [.li .t5 8]) fun _ _ => True :=
  two_taint [.s5, .s1, .s2, .s3, .s4] h (by taint_decide)

theorem mPrefix2048_taint (h : Pins Φ [.s5, .s1, .s2, .s3, .s4]) :
    RelCT isa (Two Φ) (mPrefix [.li .t5 1024, .shift .sll .d .t5 .t5 1]) fun _ _ => True :=
  two_taint [.s5, .s1, .s2, .s3, .s4] h (by taint_decide)

theorem copySalt_taint (h : Pins Φ [.s5, .s1, .s3, .s4, .s6]) : RelCT isa (Two Φ) copySalt fun _ _ => True :=
  two_taint [.s5, .s1, .s3, .s4, .s6] h (by taint_decide)

theorem cmpH_taint (o : Nat) (h : Pins Φ [.s5, .s1, .s3, .s4]) : RelCT isa (Two Φ) (cmpH o) fun _ _ => True :=
  two_taint [.s5, .s1, .s3, .s4] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5, .s1, .s3, .s4])
    (c := cmpH o) (c' := cmpH 0) (by rfl) (by taint_decide))

theorem copyDb_taint (h : Pins Φ [.s5, .s1, .s3, .s4]) : RelCT isa (Two Φ) copyDb fun _ _ => True :=
  two_taint [.s5, .s1, .s3, .s4] h (by taint_decide)

theorem shift_taint (h : Pins Φ [.s5, .s1, .s3, .s4]) : RelCT isa (Two Φ) shift fun _ _ => True :=
  two_taint [.s5, .s1, .s3, .s4] h (by taint_decide)

theorem copyN_taint (a b n : Nat) (h : Pins Φ [.s5]) : RelCT isa (Two Φ) (copyN a b n) fun _ _ => True :=
  two_taint [.s5] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5])
    (c := copyN a b n) (c' := copyN 0 0 0) (by rfl) (by taint_decide))

theorem select_taint (h : Pins Φ [.s5, .s1, .s3, .s4]) : RelCT isa (Two Φ) select fun _ _ => True :=
  two_taint [.s5, .s1, .s3, .s4] h (by taint_decide)

theorem anyUpd_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block (([.li .a1 0] : List Instr) ++ yBase .a2 ++ dLen .a3 ++ ([.addi .a3 .a3 8] : List Instr)))
    fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem loopInit_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block [.li .s8 0, mov .s9 .s4]) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem lr1_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block (dLen .a1 ++ ([.add .a1 .a1 .s8, .addi .a1 .a1 8] : List Instr))) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem lr2_taint (h : Pins Φ []) : RelCT isa (Two Φ)
    (.block (dLen .a1 ++ ([.add .a1 .a1 .s8, .addi .a1 .a1 8] : List Instr) ++ yBase .a2 ++
      ([.add .a2 .a2 .a1, .li .a3 1] : List Instr))) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem lr3_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block [.addi .s8 .s8 1, .addi .s9 .s9 (-1)])
    fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem finRegs_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block [.addi .a0 .s5 oSt, .addi .a2 .s5 oDig])
    fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem digArgs_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block digArgs) fun _ _ => True :=
  two_taint [] h (by taint_decide)

/-- `verify`'s `hLen`, which is pure arithmetic on what `Base` fixes. -/
theorem dLen_taint (d : Reg) (hd : d = .t1) (h : Pins Φ []) : RelCT isa (Two Φ) (.block (dLen d)) fun _ _ => True := by
  subst hd; exact two_taint [] h (by taint_decide)

/-- The lengths of `M'` and its padding, from `hLen` in `t1`, for the hash
functions' block sizes (`2^6` and `2^7`, the shift of its lengths). -/
theorem padLenR_taint (hb : H.b = 6 ∨ H.b = 7) (h : Pins Φ []) :
    RelCT isa (Two Φ) (.block (padLenR H)) fun _ _ => True := by
  obtain ⟨b, N, D, F, i₁, c₁, i₂, c₂, i₃, c₃⟩ := H
  simp only at hb
  rcases hb with rfl | rfl
  · exact two_taint [] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [])
      (c' := .block (padLenR ⟨6, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)) (by rfl) (by taint_decide))
  · exact two_taint [] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [])
      (c' := .block (padLenR ⟨7, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)) (by rfl) (by taint_decide))

/-- The padding after the lengths, from them in `t2` and `t3`. -/
theorem padTail_taint (hb : H.b = 6 ∨ H.b = 7) (be : Bool) (h : Pins Φ [.s5, .t2, .t3]) :
    RelCT isa (Two Φ) (.seq padZero (.block (padEnd be ++ compArgs H))) fun _ _ => True := by
  obtain ⟨b, N, D, F, i₁, c₁, i₂, c₂, i₃, c₃⟩ := H
  simp only at hb
  rcases hb with rfl | rfl <;> cases be
  · exact two_taint [.s5, .t2, .t3] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5, .t2, .t3])
      (c' := .seq padZero (.block (padEnd false ++ compArgs ⟨6, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)))
      (by rfl) (by taint_decide))
  · exact two_taint [.s5, .t2, .t3] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5, .t2, .t3])
      (c' := .seq padZero (.block (padEnd true ++ compArgs ⟨6, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)))
      (by rfl) (by taint_decide))
  · exact two_taint [.s5, .t2, .t3] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5, .t2, .t3])
      (c' := .seq padZero (.block (padEnd false ++ compArgs ⟨7, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)))
      (by rfl) (by taint_decide))
  · exact two_taint [.s5, .t2, .t3] h (isSome_check_of_zImm (τ := VG.RISCV64.Taint.ofRegs [.s5, .t2, .t3])
      (c' := .seq padZero (.block (padEnd true ++ compArgs ⟨7, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩)))
      (by rfl) (by taint_decide))

end

end VG.Proof.RsaPss.RISCV64
