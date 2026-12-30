module

public import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyWs
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Loops
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Rsa.PPC64LE.EvenW
import VerifiedGarbage.Proof.Rsa.PPC64LE.WordLoops
import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFios
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Bignum.PPC64LE.MontRound
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The operations on the arrays of the working space: subtraction, selection, copy

As on ARMv7 (`Proof/Rsa/Arm/KeyOps.lean`): `sub3_ok`, `sel_ok` and
`copy_ok`, on arrays apart from each other, each keeping the working space
(`Ws`), the memory but the array it writes (`KeyWorkspace.Keep`), and the
registers but `opRegs`; `sub3_gen_ok` and `sel_gen_ok` also for an output
that is an operand. For an even `w` they run over words (`WordLoops.lean`),
for an odd one over digits (`Loops.lean`).
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.Keys

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.PPC64LE.Loops
open VG.Impl.Rsa.PPC64LE.Keys (ptr ptrOf callR sub3 subFn seqs selFn sel callK copyFn copy subBody selBody copyBody subWBody selWBody copyWBody countLoop)
open VG.Proof.Rsa.KeyWorkspace (arr S num slot arr_disj)

/-- The registers the operations may change. -/
abbrev opRegs : List Reg := [.r0, .r3, .r5, .r6, .r7, .r8, .r9]

/-- The pointers of three arrays into `r5`, `r6` and `r7`. -/
theorem ptr3_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {o a b : Nat}
    (ho : o < 2 ^ 15) (ha : a < 2 ^ 15) (hb : b < 2 ^ 15) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, t.gpr .r5 = off B (arr w o) → t.gpr .r6 = off B (arr w a) → t.gpr .r7 = off B (arr w b) →
      Keep [.r5, .r6, .r7] s t → t.mem = s.mem → WP isa (.block rest) t Q) :
    WP isa (.block (ptr .r5 o ++ ptr .r6 a ++ ptr .r7 b ++ rest)) s Q := by
  rw [List.append_assoc, List.append_assoc]
  refine ptr_ok h (by decide) (by decide) (by decide) ho ?_
  refine ptr_ok (h.of_keep (Keep.write _ _ _)) (by decide) (by decide) (by decide) ha ?_
  refine ptr_ok ((h.of_keep (Keep.write _ _ _)).of_keep (Keep.write _ _ _)) (by decide) (by decide)
    (by decide) hb ?_
  exact k _ (by simp [Bignum.PPC64LE.gpr_write]) (by simp [Bignum.PPC64LE.gpr_write]) (by simp [Bignum.PPC64LE.gpr_write])
    (((Keep.write _ _ _).trans (Keep.write _ _ _)).trans (Keep.write _ _ _)) rfl

/-- Two arrays apart are each ahead of the other. -/
theorem ahead_of_ne {w o a : Nat} (h : o ≠ a) : Ahead (arr w o) (arr w a) w := by
  have := arr_disj (w := w) h
  simp only [S] at this
  unfold Ahead; omega_arith

/-- The pointers of three arrays into `r5`–`r7`, the rest of a block after them. -/
theorem ptr3_ok' {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {o a b : Nat}
    (ho : o < 2 ^ 15) (ha : a < 2 ^ 15) (hb : b < 2 ^ 15) {c : Prog isa} {Q : State → Prop}
    (k : ∀ t, t.gpr .r5 = off B (arr w o) → t.gpr .r6 = off B (arr w a) → t.gpr .r7 = off B (arr w b) →
      Keep [.r5, .r6, .r7] s t → t.mem = s.mem → WP isa c t Q) :
    WP isa (.seq (.block (ptr .r5 o ++ ptr .r6 a ++ ptr .r7 b)) c) s Q := by
  rw [WP.seq_iff, ← List.append_nil (ptr .r5 o ++ ptr .r6 a ++ ptr .r7 b)]
  exact ptr3_ok h ho ha hb fun t p5 p6 p7 kt mt => WP.block_nil (k t p5 p6 p7 kt mt)

/-- The registers `vg_rsa_key_sub`, `vg_rsa_key_sel` and `vg_rsa_key_half` change. -/
abbrev subFnRegs : List Reg := [.r0, .r5, .r6, .r7, .r8, .r9, .r12]

/-- The registers `sub3`, `sel` and `half` change: those of the function, and `r3` and
`r10`, which keep `r11` and the link register around the call. -/
abbrev subRegs : List Reg := [.r0, .r3, .r5, .r6, .r7, .r8, .r9, .r10, .r12]

/-- `ptrOf r`: the index `j` in `r` made the address of array `j`. -/
theorem ptrOf_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {r : Reg} (hr : r ≠ .r0)
    (h31 : r ≠ .r31) {j : Nat} (hv : s.gpr r = BitVec.ofNat 64 j) {rest : List Instr}
    {Q : State → Prop} (k : WP isa (.block rest) (s.write r (off B (arr w j))) Q) :
    WP isa (.block (ptrOf r ++ rest)) s Q := by
  rw [WP.block_append_iff]
  refine WP.of_runBlock ?_
  simp only [ptrOf, runBlock_cons, runStep_some, runBlock_nil, exec_mul, exec_add,
    exec_addi hr (show KeyWorkspace.hdr < 2 ^ 15 by decide), Option.some.injEq,
    exists_eq_left', Bignum.PPC64LE.gpr_write, ite_true, Ne.symm h31, ite_false, write_write, h.r30,
    h.r31, hdr_eq, hv, ptr_val]
  exact k

/-- The addresses of three arrays from their indices in `r5`, `r6` and `r7`. -/
theorem ptr3K_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {o a b : Nat}
    (h5 : s.gpr .r5 = BitVec.ofNat 64 o) (h6 : s.gpr .r6 = BitVec.ofNat 64 a) (h7 : s.gpr .r7 = BitVec.ofNat 64 b)
    {c : Prog isa} {Q : State → Prop}
    (k : ∀ t, t.gpr .r5 = off B (arr w o) → t.gpr .r6 = off B (arr w a) → t.gpr .r7 = off B (arr w b) →
      Keep [.r5, .r6, .r7] s t → t.mem = s.mem → WP isa c t Q) :
    WP isa (.seq (.block (ptrOf .r5 ++ ptrOf .r6 ++ ptrOf .r7)) c) s Q := by
  rw [WP.seq_iff, ← List.append_nil (ptrOf .r5 ++ ptrOf .r6 ++ ptrOf .r7), List.append_assoc,
    List.append_assoc]
  refine ptrOf_ok h (by decide) (by decide) h5 ?_
  refine ptrOf_ok (h.of_keep (Keep.write _ _ _)) (by decide) (by decide)
    (by rw [Bignum.PPC64LE.gpr_write]; exact h6) ?_
  refine ptrOf_ok ((h.of_keep (Keep.write _ _ _)).of_keep (Keep.write _ _ _)) (by decide) (by decide)
    (by rw [Bignum.PPC64LE.gpr_write, Bignum.PPC64LE.gpr_write]; exact h7) ?_
  exact WP.block_nil (k _ (by simp [Bignum.PPC64LE.gpr_write]) (by simp [Bignum.PPC64LE.gpr_write]) (by simp [Bignum.PPC64LE.gpr_write])
    (((Keep.write _ _ _).trans (Keep.write _ _ _)).trans (Keep.write _ _ _)) rfl)

/-- `vg_rsa_key_sub`, the code `sub3` calls: `[o] := [a] - [b]` for `o` ahead
of `a` and `b`, from their indices in `r5`–`r7`, the borrow out in `r9`. -/
theorem subFn_ok {s : State} {B : Addr} {Z w N o a b : Nat} (h : Ws s B Z w N)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 o) (h6 : s.gpr .r6 = BitVec.ofNat 64 a) (h7 : s.gpr .r7 = BitVec.ofNat 64 b)
    (ho : o < N) (ha : a < N) (hb : b < N) (aA : Ahead (arr w o) (arr w a) w)
    (aB : Ahead (arr w o) (arr w b) w) :
    WP isa subFn s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o + num s.mem B w b = num s.mem B w a + 2 ^ (32 * w) * (t.gpr .r9).toNat ∧
      (t.gpr .r9).toNat ≤ 1 ∧ Keep subFnRegs s t := by
  obtain fo := h.arr_fit ho
  obtain fa := h.arr_fit ha
  obtain fb := h.arr_fit hb
  have hS : S w = 4 * (w + 2) := rfl
  have := h.wle
  have := h.wpos
  rw [subFn]
  refine ptr3K_ok h h5 h6 h7 fun t p5 p6 p7 kt mt => ?_
  obtain ht : Ws t B Z w N := h.of_keep kt
  refine evenW_ok ht (fun hev u mu ku => ?_) (fun hodd u mu ku => ?_)
  · -- Words, the borrow in the carry bit.
    obtain u5 : u.gpr .r5 = off B (arr w o) := by rw [ku.gpr _ (by decide)]; exact p5
    obtain u6 : u.gpr .r6 = off B (arr w a) := by rw [ku.gpr _ (by decide)]; exact p6
    obtain u7 : u.gpr .r7 = off B (arr w b) := by rw [ku.gpr _ (by decide)]; exact p7
    obtain hu : Ws u B Z w N := ht.of_keep ku
    rw [WP.seq_iff]
    refine WP.mono (WP.keep [.r0, .r8] (Q := fun x => x.gpr .r5 = off B (arr w o) ∧ x.gpr .r6 = off B (arr w a) ∧
      x.gpr .r7 = off B (arr w b) ∧ x.gpr .r8 = BitVec.ofNat 64 (w / 2) ∧
      x.ca = decide (2 ^ 64 ≤ (BitVec.ofNat 64 (w / 2)).toNat + (2 ^ 64 - 1 - (BitVec.ofNat 64 (w / 2)).toNat) + 1) ∧
      x.mem = u.mem) ?_ (by decide)) fun v ⟨⟨v5, v6, v7, v8, vc, vm⟩, kv⟩ => ?_
    · mcrun [u5, u6, u7, hu.r29, lsr1_ofNat (show w < 2 ^ 64 by omega_arith)]
    obtain vc' : v.ca = true := by
      rw [vc]; exact decide_eq_true (by have := (BitVec.ofNat 64 (w / 2)).isLt; omega_arith)
    obtain hv : Ws v B Z w N := hu.of_keep kv
    rw [WP.seq_iff]
    refine WP.mono (subWLoopK_ok hv.scr v5 v6 v7 v8 (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (aheadW hev aA) (aheadW hev aB)) fun t' ⟨veq, out, kt', _⟩ => ?_
    obtain ht' : Ws t' B Z w N := hv.of_keep kt'
    refine WP.mono (WP.keep [.r0, .r9] (Q := fun x => x.gpr .r9 = BitVec.ofNat 64 (t'.ca.toNat) ^^^ 1#64 ∧
      x.mem = t'.mem) ?_ (by decide)) fun x ⟨⟨x9, xm⟩, kx⟩ => ?_
    · mcrun [exec_adde]
      apply BitVec.eq_of_toNat_eq; simp
    obtain b9 : (x.gpr .r9).toNat = 1 - t'.ca.toNat := by
      rw [x9]; cases t'.ca <;> rfl
    rw [vc', vm, mu, mt] at veq
    rw [vm, mu, mt] at out
    refine ⟨ht'.of_keep kx, ?_, ?_, by rw [b9]; omega_arith, ?_⟩
    · rw [xm]
      exact KeyWorkspace.Keep.of_arr (d := 0) (by simpa only [Nat.add_zero, show 8 * (w / 2) = 4 * w by omega_arith]
        using out) (by omega_arith) (by simp)
    · rw [xm, num_words _ _ hev, num_words _ _ hev, num_words _ _ hev, b9,
        show 32 * w = 64 * (w / 2) by omega_arith]
      simpa using veq
    · exact Keep.mono (rs' := subFnRegs) ((((kt.trans ku).trans kv).trans kt').trans kx) (by decide)
  · -- Digits, the borrow in `r9`.
    obtain hb' : WP isa (.block [.addi .r8 .r29 0, .li .r9 0]) u fun v =>
        (v.gpr .r5 = off B (arr w o) ∧ v.gpr .r6 = off B (arr w a) ∧ v.gpr .r7 = off B (arr w b) ∧
          v.gpr .r8 = BitVec.ofNat 64 w ∧ v.gpr .r9 = 0 ∧ v.mem = u.mem) ∧ Keep [.r8, .r9] u v := by
      refine WP.keep _ ?_ (by decide)
      prun [ku.gpr (r := .r5) (by decide), ku.gpr (r := .r6) (by decide), ku.gpr (r := .r7) (by decide), p5, p6,
        p7, (ht.of_keep ku).r29, BitVec.add_zero]
      rfl
    rw [WP.seq_iff]
    refine WP.mono hb' fun v ⟨⟨v5, v6, v7, v8, v9, vm⟩, kv⟩ => ?_
    obtain k₁ : Keep subFnRegs s v := ((kt.trans ku).trans kv).mono (by decide)
    obtain hv : Ws v B Z w N := h.of_keep k₁
    refine WP.mono (subLoopK_ok hv.scr v5 v6 v7 v8 (by rw [v9]; decide) h.wpos (by omega_arith) (by omega_arith)
      (by omega_arith) (by omega_arith) aA aB) ?_
    intro t' ⟨b9, veq, out, kt'⟩
    rw [v9, vm, mu, mt] at veq
    rw [vm, mu, mt] at out
    exact ⟨hv.of_keep kt', KeyWorkspace.Keep.of_arr (d := 0) (by simpa only [Nat.add_zero] using out)
      (by omega_arith) (by simp), by simpa using veq, b9, k₁.trans' (kt'.mono (by decide))⟩

/-- The working space at a call's entry, which changes only `r0`, `r11` and `r12`. -/
private theorem Ws.callEntry {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) : Ws s.callEntry B Z w N :=
  ⟨h.scr.congr rfl, h.fits, h.wpos, h.wle, (State.callEntry_gpr _ (by decide)).trans h.r29,
    (State.callEntry_gpr _ (by decide)).trans h.r30, (State.callEntry_gpr _ (by decide)).trans h.r31⟩

/-- The link register and `r11` back from `r10` and `r3`. -/
theorem restore_ok (t : State) : WP isa (.block [.mtlr .r10, .addi .r11 .r3 0]) t fun v =>
    v.mem = t.mem ∧ v.lr = t.gpr .r10 ∧ v.gpr .r11 = t.gpr .r3 ∧ (∀ r, r ≠ .r11 → v.gpr r = t.gpr r) ∧
      v.rd = t.rd ∧ v.wr = t.wr ∧ v.sp = t.sp := by
  refine WP.of_runBlock ?_
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec_mtlr,
    exec_addi (n := .r3) (imm := 0) (by decide) (by decide), Option.some.injEq, exists_eq_left']
  refine ⟨rfl, rfl, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp [Bignum.PPC64LE.gpr_write]
  · simp [Bignum.PPC64LE.gpr_write, hr]

/-- A call by `callR`: `args` sets what the function needs (`P`), and the
function does what it does at the call's entry (`R`, of the memory and `r9`),
changing no register but `subFnRegs`. -/
theorem callR_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {args : List Instr} {name : String}
    {fn : Prog isa} {P : State → Prop} {R : Mem → BitVec 64 → Prop}
    (hp : WP isa (.block ([.mflr .r10] ++ args ++ [.addi .r3 .r11 0])) s fun u =>
      (u.gpr .r10 = s.lr ∧ u.gpr .r3 = s.gpr .r11 ∧ u.mem = s.mem ∧ P u) ∧ Keep [.r3, .r5, .r6, .r7, .r9, .r10] s u)
    (hf : ∀ u : State, Ws u B Z w N → P u → u.mem = s.mem →
      WP isa fn u.callEntry fun t => R t.mem (t.gpr .r9) ∧ Keep subFnRegs u.callEntry t) :
    WP isa (callR args name fn) s fun v => Ws v B Z w N ∧ R v.mem (v.gpr .r9) ∧ Keep subRegs s v := by
  simp only [callR, seqs]
  refine WP.seq (WP.mono hp fun u ⟨⟨u10, u3, um, pu⟩, ku⟩ => ?_)
  obtain hu : Ws u B Z w N := h.of_keep ku
  refine WP.seq (WP.mono (WP.callOf (s := u) (WP.mono (hf u hu pu um) fun _ hq => And.intro hq.2.lr hq))
    fun t ⟨tR, kt⟩ => ?_)
  refine WP.mono (restore_ok t) fun v ⟨vm, vl, v11, vg, vrd, vwr, vsp⟩ => ?_
  obtain e3 : t.gpr .r3 = s.gpr .r11 := by
    rw [kt.gpr _ (by decide), State.callEntry_gpr _ (by decide), u3]
  obtain kg : ∀ r, r ∉ subRegs → v.gpr r = s.gpr r := fun r hr => by
    by_cases e : r = .r11
    · subst e; rw [v11, e3]
    · have fn : ∀ x ∈ subFnRegs, x ∈ subRegs := by decide
      have lk : ∀ x ∈ linkRegs, x ∈ subRegs ∨ x = .r11 := by decide
      have pre : ∀ x ∈ [Reg.r3, .r5, .r6, .r7, .r9, .r10], x ∈ subRegs := by decide
      rw [vg _ e, kt.gpr _ fun m => hr (fn _ m),
        State.callEntry_gpr _ fun m => (lk _ m).elim hr e, ku.gpr _ fun m => hr (pre _ m)]
  obtain kv : Keep subRegs s v := ⟨kg, by rw [vrd, kt.rd, State.callEntry_rd, ku.rd],
    by rw [vwr, kt.wr, State.callEntry_wr, ku.wr], by rw [vsp, kt.sp, State.callEntry_sp, ku.sp],
    by rw [vl, kt.gpr _ (by decide), State.callEntry_gpr _ (by decide), u10]⟩
  exact ⟨h.of_keep kv, by rw [vm, vg _ (by decide)]; exact tR, kv⟩

/-- `[o] := [a] - [b]` for `o` ahead of `a` and `b` (apart from them, or one
of them), the borrow out in `r9`, by a call of `vg_rsa_key_sub`. -/
theorem sub3_gen_ok {s : State} {B : Addr} {Z w N o a b : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hb : b < N) (hN : N ≤ 256) (aA : Ahead (arr w o) (arr w a) w)
    (aB : Ahead (arr w o) (arr w b) w) :
    WP isa (sub3 o a b) s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o + num s.mem B w b = num s.mem B w a + 2 ^ (32 * w) * (t.gpr .r9).toNat ∧
      (t.gpr .r9).toNat ≤ 1 ∧ Keep subRegs s t := by
  rw [sub3]
  refine WP.mono (callR_ok h (P := fun u => u.gpr .r5 = BitVec.ofNat 64 o ∧ u.gpr .r6 = BitVec.ofNat 64 a ∧
      u.gpr .r7 = BitVec.ofNat 64 b) (R := fun m r => KeyWorkspace.Keep B w [o] [] s.mem m ∧
      num m B w o + num s.mem B w b = num s.mem B w a + 2 ^ (32 * w) * r.toNat ∧ r.toNat ≤ 1)
    ?_ fun u hu ⟨u5, u6, u7⟩ um => ?_) fun t ⟨ht, ⟨k, v, b⟩, kt⟩ => ⟨ht, k, v, b, kt⟩
  · refine WP.keep _ ?_ (by rfl)
    prun [exec_mflr, exec_li (imm := o) (show o < 2 ^ 15 by omega_arith),
      exec_li (imm := a) (show a < 2 ^ 15 by omega_arith), exec_li (imm := b) (show b < 2 ^ 15 by omega_arith),
      exec_addi (n := .r11) (imm := 0) (by decide) (by decide), BitVec.add_zero]
  · refine WP.mono (subFn_ok hu.callEntry ((State.callEntry_gpr _ (by decide)).trans u5)
      ((State.callEntry_gpr _ (by decide)).trans u6) ((State.callEntry_gpr _ (by decide)).trans u7) ho ha hb aA aB)
      fun t ⟨_, k, v, b, kt⟩ => ⟨⟨?_, ?_, b⟩, kt⟩
    · rw [State.callEntry_mem, um] at k; exact k
    · rw [State.callEntry_mem, um] at v; exact v

/-- `sub3 o a b`: `[o] := [a] - [b]` for arrays apart, the borrow out in `r9`. -/
theorem sub3_ok {s : State} {B : Addr} {Z w N o a b : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hb : b < N) (hN : N ≤ 256) (hoa : o ≠ a) (hob : o ≠ b) :
    WP isa (sub3 o a b) s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o + num s.mem B w b = num s.mem B w a + 2 ^ (32 * w) * (t.gpr .r9).toNat ∧
      (t.gpr .r9).toNat ≤ 1 ∧ Keep subRegs s t :=
  sub3_gen_ok h ho ha hb hN (ahead_of_ne hoa) (ahead_of_ne hob)

/-- The mask of a slot holding 0 or 1. -/
theorem mask_of_slot (x : BitVec 32) (h : x.toNat ≤ 1) :
    x.setWidth 64 = BitVec.ofNat 64 (if x.toNat = 0 then 0 else 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext32]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega_arith

/-- `vg_rsa_key_sel`, the code `sel` calls, for `o` ahead of `a` and `b`:
`[o] := c ? [b] : [a]`, for `c` in `r9`. -/
theorem selFn_ok {s : State} {B : Addr} {Z w N o a b : Nat} {c : Bool} (h : Ws s B Z w N)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 o) (h6 : s.gpr .r6 = BitVec.ofNat 64 a) (h7 : s.gpr .r7 = BitVec.ofNat 64 b)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 (if c then 1 else 0))
    (ho : o < N) (ha : a < N) (hb : b < N) (aA : Ahead (arr w o) (arr w a) w)
    (aB : Ahead (arr w o) (arr w b) w) :
    WP isa selFn s fun t => (KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o = (if c then num s.mem B w b else num s.mem B w a)) ∧ Keep subFnRegs s t := by
  obtain fo := h.arr_fit ho
  obtain fa := h.arr_fit ha
  obtain fb := h.arr_fit hb
  have hS : S w = 4 * (w + 2) := rfl
  have := h.wle
  have := h.wpos
  rw [selFn]
  refine ptr3K_ok h h5 h6 h7 fun t p5 p6 p7 kt mt => ?_
  obtain ht : Ws t B Z w N := h.of_keep kt
  obtain hb : WP isa (.block [.li .r0 0, .sub .r9 .r0 .r9]) t
      fun u => (u.gpr .r5 = off B (arr w o) ∧ u.gpr .r6 = off B (arr w a) ∧ u.gpr .r7 = off B (arr w b) ∧
        u.gpr .r9 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if c then 1 else 0) ∧ u.mem = t.mem) ∧
        Keep [.r0, .r9] t u := by
    refine WP.keep _ ?_ (by rfl)
    prun [p5, p6, p7, kt.gpr (r := .r9) (by decide), h9]
  rw [WP.seq_iff]
  refine WP.mono hb fun u ⟨⟨u5, u6, u7, h9, mu⟩, ku⟩ => ?_
  obtain k₁ : Keep subFnRegs s u := (kt.trans ku).mono (by decide)
  obtain hu : Ws u B Z w N := h.of_keep k₁
  refine evenW_ok hu (fun hev v mv kv => ?_) (fun hodd v mv kv => ?_)
  · have v5 : v.gpr .r5 = off B (arr w o) := by rw [kv.gpr _ (by decide)]; exact u5
    obtain v6 : v.gpr .r6 = off B (arr w a) := by rw [kv.gpr _ (by decide)]; exact u6
    obtain v7 : v.gpr .r7 = off B (arr w b) := by rw [kv.gpr _ (by decide)]; exact u7
    obtain v9 : v.gpr .r9 = u.gpr .r9 := kv.gpr _ (by decide)
    obtain hv : Ws v B Z w N := hu.of_keep kv
    rw [WP.seq_iff]
    refine WP.mono (WP.keep [.r8] (Q := fun x => x.gpr .r5 = off B (arr w o) ∧ x.gpr .r6 = off B (arr w a) ∧
      x.gpr .r7 = off B (arr w b) ∧ x.gpr .r8 = BitVec.ofNat 64 (w / 2) ∧ x.gpr .r9 = v.gpr .r9 ∧ x.mem = v.mem)
      (by prun [v5, v6, v7, hv.r29, lsr1_ofNat (show w < 2 ^ 64 by omega_arith)]) (by decide))
      fun x ⟨⟨x5, x6, x7, x8, x9, xm⟩, kx⟩ => ?_
    obtain hx : Ws x B Z w N := hv.of_keep kx
    refine WP.mono (selWLoop_ok (b := c) hx.scr x5 x6 x7 x8 (by rw [x9, v9, h9])
      (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (aheadW hev aA) (aheadW hev aB)) ?_
    intro t' ⟨veq, out, kt', _⟩
    rw [xm, mv, mu, mt] at veq out
    refine ⟨⟨KeyWorkspace.Keep.of_arr (d := 0)
      (by simpa only [Nat.add_zero, show 8 * (w / 2) = 4 * w by omega_arith] using out) (by omega_arith) (by simp), ?_⟩,
      Keep.mono (rs' := subFnRegs) (((k₁.trans kv).trans kx).trans kt') (by decide)⟩
    rw [num_words _ _ hev, veq, num_words _ _ hev, num_words _ _ hev]
  · have hb' : WP isa (.block [.addi .r8 .r29 0]) v fun x =>
        (x.gpr .r5 = off B (arr w o) ∧ x.gpr .r6 = off B (arr w a) ∧ x.gpr .r7 = off B (arr w b) ∧
          x.gpr .r8 = BitVec.ofNat 64 w ∧ x.gpr .r9 = u.gpr .r9 ∧ x.mem = v.mem) ∧ Keep [.r8] v x := by
      refine WP.keep _ ?_ (by decide)
      prun [kv.gpr (r := .r5) (by decide), kv.gpr (r := .r6) (by decide), kv.gpr (r := .r7) (by decide),
        kv.gpr (r := .r9) (by decide), u5, u6, u7, (hu.of_keep kv).r29, BitVec.add_zero]
    rw [WP.seq_iff]
    refine WP.mono hb' fun x ⟨⟨x5, x6, x7, x8, x9, xm⟩, kx⟩ => ?_
    obtain k₂ : Keep subFnRegs s x := ((k₁.trans kv).trans kx).mono (by decide)
    obtain hx : Ws x B Z w N := h.of_keep k₂
    refine WP.mono (selLoop_ok (b := c) hx.scr x5 x6 x7 x8 (by rw [x9, h9])
      h.wpos (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) aA aB) ?_
    intro t' ⟨veq, out, kt'⟩
    rw [xm, mv, mu, mt] at veq out
    exact ⟨⟨KeyWorkspace.Keep.of_arr (d := 0) (by simpa only [Nat.add_zero] using out)
      (by omega_arith) (by simp), veq⟩, k₂.trans' kt'.mono⟩

/-- `sel o a b sl` for `o` ahead of `a` and `b`: `[o] = [b]` if the slot `sl` is 1, `[a]` if it is 0. -/
theorem sel_gen_ok {s : State} {B : Addr} {Z w N o a b sl : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hb : b < N) (hN : N ≤ 256) (aA : Ahead (arr w o) (arr w a) w)
    (aB : Ahead (arr w o) (arr w b) w) (hsl : sl + 4 ≤ KeyWorkspace.hdr) (bit : slot s.mem B sl ≤ 1) :
    WP isa (sel o a b sl) s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o = (if slot s.mem B sl = 0 then num s.mem B w a else num s.mem B w b) ∧
      Keep subRegs s t := by
  have hz : 160 ≤ Z := h.hdr_le
  have hsl' : sl + 4 ≤ 160 := hsl
  rw [sel]
  refine WP.mono (callR_ok h (P := fun u => u.gpr .r5 = BitVec.ofNat 64 o ∧ u.gpr .r6 = BitVec.ofNat 64 a ∧
      u.gpr .r7 = BitVec.ofNat 64 b ∧ u.gpr .r9 = (s.mem.readW (off B sl) 32).setWidth 64)
    (R := fun m _ => KeyWorkspace.Keep B w [o] [] s.mem m ∧
      num m B w o = (if slot s.mem B sl = 0 then num s.mem B w a else num s.mem B w b))
    ?_ fun u hu ⟨u5, u6, u7, u9⟩ um => ?_) fun t ⟨ht, ⟨k, v⟩, kt⟩ => ⟨ht, k, v, kt⟩
  · refine WP.keep _ ?_ (by rfl)
    prun [exec_mflr, exec_li (imm := o) (show o < 2 ^ 15 by omega_arith),
      exec_li (imm := a) (show a < 2 ^ 15 by omega_arith), exec_li (imm := b) (show b < 2 ^ 15 by omega_arith),
      exec_addi (n := .r11) (imm := 0) (by decide) (by decide), BitVec.add_zero,
      h.r31, h.scr.ld (show sl + 4 ≤ Z by omega_arith),
      exec_load_w (show Reg.r31 ≠ .r0 by decide) (show sl < 2 ^ 15 by omega_arith)]
  · refine WP.mono (selFn_ok (c := decide (slot s.mem B sl ≠ 0)) hu.callEntry
      ((State.callEntry_gpr _ (by decide)).trans u5) ((State.callEntry_gpr _ (by decide)).trans u6)
      ((State.callEntry_gpr _ (by decide)).trans u7) ?_ ho ha hb aA aB) fun t ⟨⟨k, v⟩, kt⟩ => ⟨⟨?_, ?_⟩, kt⟩
    · rw [State.callEntry_gpr _ (by decide), u9, mask_of_slot _ bit]
      by_cases h0 : slot s.mem B sl = 0 <;> simp [h0]
    · rw [State.callEntry_mem, um] at k; exact k
    · rw [State.callEntry_mem, um] at v
      rw [v]; by_cases h0 : slot s.mem B sl = 0 <;> simp [h0]

/-- `sel o a b sl`: `[o] = [b]` if the slot `sl` is 1, `[a]` if it is 0. -/
theorem sel_ok {s : State} {B : Addr} {Z w N o a b sl : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hb : b < N) (hN : N ≤ 256) (hoa : o ≠ a) (hob : o ≠ b)
    (hsl : sl + 4 ≤ KeyWorkspace.hdr) (bit : slot s.mem B sl ≤ 1) :
    WP isa (sel o a b sl) s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o = (if slot s.mem B sl = 0 then num s.mem B w a else num s.mem B w b) ∧
      Keep subRegs s t :=
  sel_gen_ok h ho ha hb hN (ahead_of_ne hoa) (ahead_of_ne hob) hsl bit

/-- A call of `callK` does what the function does, for one that changes no
register but the word loops' and those that a call may change, and keeps the
space's registers and what the call keeps in `l`, `r3` and `r9`. -/
theorem callK_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {l i j : Reg} {a b : Nat}
    {name : String} {fn : Prog isa} {rs : List Reg} {R : Mem → BitVec 64 → Prop}
    (hr : l = .r7 ∧ i = .r5 ∧ j = .r6 ∨ l = .r5 ∧ i = .r6 ∧ j = .r7)
    (ha : a < 2 ^ 15) (hb : b < 2 ^ 15) (hl : l ∉ rs) (h3 : Reg.r3 ∉ rs) (h9 : Reg.r9 ∉ rs)
    (hs : ∀ x ∈ rs, x ∈ opRegs ∨ x = .r11 ∨ x = .r12)
    (hf : ∀ u : State, Ws u B Z w N → u.gpr i = BitVec.ofNat 64 a → u.gpr j = BitVec.ofNat 64 b →
      u.mem = s.mem → WP isa fn u fun t => R t.mem (t.gpr .r6) ∧ Keep rs u t) :
    WP isa (callK l i j a b name fn) s fun v => Ws v B Z w N ∧ R v.mem (v.gpr .r6) ∧ Keep opRegs s v := by
  simp only [callK, seqs]
  refine WP.seq (WP.mono (WP.keep [.r3, .r5, .r6, .r7, .r9] (Q := fun u => u.gpr l = s.lr ∧
      u.gpr .r3 = s.gpr .r11 ∧ u.gpr .r9 = s.gpr .r12 ∧ u.gpr i = BitVec.ofNat 64 a ∧
      u.gpr j = BitVec.ofNat 64 b ∧ u.mem = s.mem) ?_ ?_) fun u ⟨⟨ul, u3, u9, ui, uj, um⟩, ku⟩ => ?_)
  · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      prun [exec_mflr, exec_li (imm := a) ha, exec_li (imm := b) hb,
        exec_addi (n := .r11) (imm := 0) (by decide) (by decide),
        exec_addi (n := .r12) (imm := 0) (by decide) (by decide), BitVec.add_zero]
  · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  obtain hu : Ws u B Z w N := h.of_keep ku
  have li : i ∉ linkRegs := by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have lj : j ∉ linkRegs := by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have ll : l ∉ linkRegs := by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have l11 : l ≠ .r11 := fun e => ll (e ▸ by decide)
  have l12 : l ≠ .r12 := fun e => ll (e ▸ by decide)
  refine WP.seq (WP.mono (WP.callOf (s := u) (WP.mono (hf _ hu.callEntry
      ((State.callEntry_gpr _ li).trans ui) ((State.callEntry_gpr _ lj).trans uj)
      ((State.callEntry_mem _).trans um)) fun _ hq => And.intro hq.2.lr hq)) fun t ⟨tR, kt⟩ => ?_)
  obtain hv : WP isa (.block [.mtlr l, .addi .r11 .r3 0, .addi .r12 .r9 0]) t fun v =>
      v.mem = t.mem ∧ v.lr = t.gpr l ∧ v.gpr .r11 = t.gpr .r3 ∧ v.gpr .r12 = t.gpr .r9 ∧
        (∀ r, r ≠ .r11 → r ≠ .r12 → v.gpr r = t.gpr r) ∧ v.rd = t.rd ∧ v.wr = t.wr ∧ v.sp = t.sp := by
    refine WP.of_runBlock ?_
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec_mtlr,
      exec_addi (n := .r3) (imm := 0) (by decide) (by decide),
      exec_addi (n := .r9) (imm := 0) (by decide) (by decide), Option.some.injEq, exists_eq_left']
    refine ⟨rfl, rfl, ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl⟩
    · simp [Bignum.PPC64LE.gpr_write]
    · simp [Bignum.PPC64LE.gpr_write]
    · simp [Bignum.PPC64LE.gpr_write, h1, h2]
  refine WP.mono hv fun v ⟨vm, vl, v11, v12, vg, vrd, vwr, vsp⟩ => ?_
  obtain kg : ∀ r, r ∉ opRegs → v.gpr r = s.gpr r := fun r hr' => by
    by_cases e : r = .r11
    · subst e; rw [v11, kt.gpr _ h3, State.callEntry_gpr _ (by decide), u3]
    by_cases e' : r = .r12
    · subst e'; rw [v12, kt.gpr _ h9, State.callEntry_gpr _ (by decide), u9]
    have lk : ∀ x ∈ linkRegs, x ∈ opRegs ∨ x = .r11 ∨ x = .r12 := by decide
    have pre : ∀ x ∈ [Reg.r3, .r5, .r6, .r7, .r9], x ∈ opRegs := by decide
    have no : r ∈ opRegs ∨ r = .r11 ∨ r = .r12 → False := fun m => m.elim hr' fun m => m.elim e e'
    rw [vg _ e e', kt.gpr _ fun m => no (hs _ m), State.callEntry_gpr _ fun m => no (lk _ m),
      ku.gpr _ fun m => hr' (pre _ m)]
  obtain kv : Keep opRegs s v := ⟨kg, by rw [vrd, kt.rd, State.callEntry_rd, ku.rd],
    by rw [vwr, kt.wr, State.callEntry_wr, ku.wr], by rw [vsp, kt.sp, State.callEntry_sp, ku.sp],
    by rw [vl, kt.gpr _ hl, State.callEntry_gpr _ ll, ul]⟩
  exact ⟨h.of_keep kv, by rw [vm, vg _ (by decide) (by decide)]; exact tR, kv⟩

/-- `vg_rsa_key_copy`, the code `copy` calls. -/
theorem copyFn_ok {s : State} {B : Addr} {Z w N o a : Nat} (h : Ws s B Z w N)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 o) (h6 : s.gpr .r6 = BitVec.ofNat 64 a)
    (ho : o < N) (ha : a < N) (hoa : o ≠ a) :
    WP isa copyFn s fun t => (Outside B (arr w o) (4 * w) s.mem t.mem ∧
      num t.mem B w o = num s.mem B w a) ∧ Keep copyRegs s t := by
  obtain fo := h.arr_fit ho
  obtain fa := h.arr_fit ha
  have hS : S w = 4 * (w + 2) := rfl
  have := h.wle
  have := h.wpos
  have nw := h.nowrap
  rw [copyFn, WP.seq_iff, ← List.append_nil (ptrOf .r5 ++ ptrOf .r6), List.append_assoc]
  refine ptrOf_ok h (by decide) (by decide) h5 ?_
  refine ptrOf_ok (h.of_keep (Keep.write _ _ _)) (by decide) (by decide)
    (by rw [Bignum.PPC64LE.gpr_write]; exact h6) (WP.block_nil ?_)
  let t : State := (s.write .r5 (off B (arr w o))).write .r6 (off B (arr w a))
  obtain kt : Keep [.r5, .r6] s t := (Keep.write _ _ _).trans (Keep.write _ _ _)
  obtain ht : Ws t B Z w N := h.of_keep kt
  have t5 : t.gpr .r5 = off B (arr w o) := rfl
  have t6 : t.gpr .r6 = off B (arr w a) := rfl
  have mt : t.mem = s.mem := rfl
  refine evenW_ok ht (fun hev u mu ku => ?_) (fun hodd u mu ku => ?_)
  · have hu := ht.of_keep ku
    rw [WP.seq_iff]
    refine WP.mono (WP.keep [.r8] (Q := fun x => x.gpr .r5 = off B (arr w o) ∧ x.gpr .r6 = off B (arr w a) ∧
      x.gpr .r8 = BitVec.ofNat 64 (w / 2) ∧ x.mem = u.mem)
      (by prun [ku.gpr (r := .r5) (by decide), ku.gpr (r := .r6) (by decide), t5, t6, hu.r29,
        lsr1_ofNat (show w < 2 ^ 64 by omega_arith)]) (by decide)) fun x ⟨⟨x5, x6, x8, xm⟩, kx⟩ => ?_
    obtain hx := hu.of_keep kx
    refine WP.mono (copyWLoop_ok hx.scr x5 x6 x8 (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (aheadW hev (ahead_of_ne hoa))) fun t' ⟨v, out, kt', _⟩ => ?_
    rw [xm, mu, mt] at v out
    exact ⟨⟨by simpa only [show 8 * (w / 2) = 4 * w by omega_arith] using out,
      by rw [num_words _ _ hev, num_words _ _ hev, v]⟩,
      Keep.mono (rs' := copyRegs) (((kt.trans ku).trans kx).trans kt') (by decide)⟩
  · have hu := ht.of_keep ku
    rw [WP.seq_iff]
    refine WP.mono (WP.keep [.r8] (Q := fun x => x.gpr .r5 = off B (arr w o) ∧ x.gpr .r6 = off B (arr w a) ∧
      x.gpr .r8 = BitVec.ofNat 64 w ∧ x.mem = u.mem)
      (by prun [ku.gpr (r := .r5) (by decide), ku.gpr (r := .r6) (by decide), t5, t6, hu.r29, BitVec.add_zero])
      (by decide)) fun x ⟨⟨x5, x6, x8, xm⟩, kx⟩ => ?_
    obtain hx := hu.of_keep kx
    refine WP.mono (copyLoop_ok hx.scr x5 x6 x8 h.wpos (by omega_arith) (by omega_arith) (by omega_arith)
      (ahead_of_ne hoa)) fun t' ⟨v, out, kt'⟩ => ?_
    rw [xm, mu, mt] at v out
    exact ⟨⟨out, v⟩, Keep.mono (rs' := copyRegs) (((kt.trans ku).trans kx).trans kt') (by decide)⟩

/-- `copy o a`, with exactly the digits it writes. -/
theorem copyOut_ok {s : State} {B : Addr} {Z w N o a : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hN : N ≤ 256) (hoa : o ≠ a) :
    WP isa (copy o a) s fun t => Ws t B Z w N ∧ Outside B (arr w o) (4 * w) s.mem t.mem ∧
      num t.mem B w o = num s.mem B w a ∧ Keep opRegs s t := by
  rw [copy]
  refine WP.mono (callK_ok h (rs := copyRegs) (R := fun m _ => Outside B (arr w o) (4 * w) s.mem m ∧
      num m B w o = num s.mem B w a) (.inl ⟨rfl, rfl, rfl⟩) (by omega_using [ho, hN]) (by omega_using [ha, hN])
    (by decide) (by decide) (by decide) (by decide) fun u hu u5 u6 um => ?_)
    fun t ⟨ht, ⟨out, v⟩, kt⟩ => ⟨ht, out, v, kt⟩
  rw [← um]
  exact copyFn_ok hu u5 u6 ho ha hoa

/-- `copy o a`: `[o] = [a]`. -/
theorem copy_ok {s : State} {B : Addr} {Z w N o a : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hN : N ≤ 256) (hoa : o ≠ a) :
    WP isa (copy o a) s fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w [o] [] s.mem t.mem ∧
      num t.mem B w o = num s.mem B w a ∧ Keep opRegs s t ∧
      w32 t.mem B (arr w o + 4 * w) = w32 s.mem B (arr w o + 4 * w) := by
  obtain fo := h.arr_fit ho
  have hS : S w = 4 * (w + 2) := rfl
  have := h.wle
  have nw := h.nowrap
  exact WP.mono (copyOut_ok h ho ha hN hoa) fun t ⟨hw, out, v, k⟩ =>
    ⟨hw, KeyWorkspace.Keep.of_arr (d := 0) (by simpa only [Nat.add_zero] using out) (by omega_arith) (by simp), v, k,
      out.w32 (by omega_arith) (by omega_arith)⟩

end VG.Proof.Rsa.PPC64LE.Keys
