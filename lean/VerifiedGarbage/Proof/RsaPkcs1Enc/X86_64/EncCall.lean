module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86_64.EncFrame
import Mathlib.Tactic.SplitIfs
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.WriteBytes


/-! ### `RsaPkcs1Enc.X86_64.EncLoops`, which this module and modules that import it used -/

section

/-!
# RSAES-PKCS1-v1_5 encryption on x86-64: the copies of `PS` and `M`

`psLoop` copies the padding string `PS` to `EM` after its first two bytes,
collecting in `rdx` whether any byte is zero (`zmask`); `msgLoop` copies the
message after the separator.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86_64

open VG VG.X86_64 VG.Impl.RsaPkcs1Enc.X86_64.Encrypt
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.WriteBytes (writeW8_apply)

/-- `[b + i + d]` for `b = p` and `i = j`. -/
theorem ea_bx {t : State} {b i : Reg} {p : Addr} {j : Nat} (d : Nat) (hb : t.gpr b = p)
    (hi : t.gpr i = BitVec.ofNat 64 j) : t.ea (bx b i d) = off p (d + j) := by
  simp only [State.ea, bx, hb, hi, BitVec.mul_one, BitVec.ofInt_natCast, off]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-- All ones if a byte of `bs` is zero, zero if none is. -/
def zmask (bs : List Byte) : BitVec 64 := if bs.all (· != 0) then 0 else BitVec.allOnes 64

/-- The `rdx` the loop collects after one more byte `b`. -/
theorem zmask_snoc (bs : List Byte) (b : Byte) :
    zmask (bs ++ [b]) = zmask bs ||| (0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide (b.toNat < 1)))) := by
  by_cases hb : b = 0
  · subst hb
    have : ¬ (bs ++ [(0 : Byte)]).all (· != 0) = true := by simp
    rw [show (0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((0 : Byte).toNat < 1)))) = BitVec.allOnes 64 by decide,
      BitVec.or_allOnes]
    simp only [zmask, this, Bool.false_eq_true, ↓reduceIte]
  · have hb' : ¬ b.toNat < 1 := fun h => hb (BitVec.eq_of_toNat_eq (by simp; omega_using [h]))
    rw [decide_eq_false hb', show (0#64 - BitVec.setWidth 64 (BitVec.ofBool false)) = 0#64 by decide,
      BitVec.or_zero]
    have : (b != 0) = true := by simpa using hb
    simp only [zmask, List.all_append, List.all_cons, List.all_nil, Bool.and_true, this]

theorem bytesAt_succ (m : Mem) (p : Addr) (j : Nat) :
    Spec.Rsa.bytesAt m p (j + 1) = Spec.Rsa.bytesAt m p j ++ [m (p + BitVec.ofNat 64 j)] := by
  simp [Spec.Rsa.bytesAt, List.range_succ]

/-! ## `PS` -/

/-- After `j` bytes of `PS`, from the state `t₀` before the loop. -/
structure PsInv (s t₀ : State) (j : Nat) (t : State) : Prop where
  keep : Keep [.rax, .r11, .r10, .rdx] t₀ t
  out : Outside (fb s) (oEM + 2) j t₀.mem t.mem
  ps : ∀ i < j, byte t.mem (fb s) (oEM + 2 + i) = s.mem (stackArg s 2 + BitVec.ofNat 64 i)
  r10 : t.gpr .r10 = BitVec.ofNat 64 j
  rdx : t.gpr .rdx = zmask (Spec.Rsa.bytesAt s.mem (stackArg s 2) j)

theorem psLoop_ok {s t₀ : State} (hp : EPre s) (hsp : t₀.gpr .rsp = fb s) (hrd : t₀.rd = s.rd)
    (hwr : t₀.wr = ⟨fb s, frameBytes⟩ :: s.wr) (ho : Outside (fb s) 0 frameBytes s.mem t₀.mem)
    (hsi : t₀.gpr .rsi = stackArg s 2) (hcx : t₀.gpr .rcx = stackArg s 3)
    (h10 : t₀.gpr .r10 = BitVec.ofNat 64 0) (hdx : t₀.gpr .rdx = 0) :
    WP isa psLoop t₀ (PsInv s t₀ (stackArg s 3).toNat) := by
  have hF := fb_toNat hp
  have hP := hp.psLen
  have hk2 := hp.k2
  have hml := hp.hml
  have hs : Scr t₀ (fb s) frameBytes := Scr.of_mem (by rw [hwr]; exact List.mem_cons_self ..)
    (by have := hF.1; omega_using [hF])
  have hcx' : t₀.gpr .rcx = BitVec.ofNat 64 (stackArg s 3).toNat := by rw [hcx]; simp
  refine wp_upto (a := 0) (N := (stackArg s 3).toNat) (by omega_using [hP, hml]) (PsInv s t₀) ?_ (fun _ h => h)
    ⟨Keep.refl _ _, Outside.refl _ _ _ _, fun _ h => absurd h (by omega_using []), h10, by rw [hdx]; rfl⟩
  intro j _ hj u hI
  have hsp' : u.gpr .rsp = fb s := (hI.keep.gpr (by decide)).trans hsp
  have hsi' : u.gpr .rsi = stackArg s 2 := (hI.keep.gpr (by decide)).trans hsi
  have hcx'' : u.gpr .rcx = BitVec.ofNat 64 (stackArg s 3).toNat := (hI.keep.gpr (by decide)).trans hcx'
  have hin : InRegions (u.rd ++ u.wr) (off (stackArg s 2) (0 + j)) 1 := by
    rw [hI.keep.2.1, hrd]
    exact hp.hrd.left _ _ ⟨⟨stackArg s 2, (stackArg s 3).toNat⟩, by simp,
      by rw [Nat.zero_add]; exact Offset.contains_base _ (by omega_using [hj]) (by have := hp.wP; omega_using [hj])⟩
  have hst : InRegions u.wr (off (fb s) (oEM + 2 + j)) 1 :=
    (hs.congr (hI.keep.2.2)).st8 (by unfold frameBytes oEM; omega_using [hP, hk2, hj])
  have hb : u.mem (off (stackArg s 2) (0 + j)) = s.mem (stackArg s 2 + BitVec.ofNat 64 j) := by
    rw [Nat.zero_add]
    have hd : (stkR s).Disjoint ⟨stackArg s 2, (stackArg s 3).toNat⟩ := hp.dKp
    rw [hI.out _ (.inr ?_)]
    · exact byte_outside ho hd (by have := hp.wP; omega_using []) hj
    · have := outside_frame s (x := off (stackArg s 2) j) fun hc =>
        hd _ hc (Offset.contains_base _ (by omega_using [hj]) (by have := hp.wP; omega_using [hj]))
      unfold frameBytes at this; unfold oEM; omega_using [hP, hk2, hj, this]
  refine WP.mono (WP.keep [.rax, .r11, .r10, .rdx] (Q := fun u' =>
      u'.mem = u.mem.writeW (off (fb s) (oEM + 2 + j)) (s.mem (stackArg s 2 + BitVec.ofNat 64 j)) ∧
      u'.gpr .r10 = BitVec.ofNat 64 (j + 1) ∧ u'.zf = some (decide (j + 1 = (stackArg s 3).toNat)) ∧
      u'.gpr .rdx = u.gpr .rdx ||| (0#64 - BitVec.setWidth 64
        (BitVec.ofBool (decide ((s.mem (stackArg s 2 + BitVec.ofNat 64 j)).toNat < 1))))) (by
    xrun [psLoop, ea_bx (j := j) (p := stackArg s 2), ea_bx (j := j) (p := fb s), hsi', hsp',
      hin, hst, hb, hI.r10, hcx'', ofNat_add_one, trunc_zext, zext_toNat, one64_toNat,
      ofNat_sub_beq (show j + 1 < 2 ^ 64 by omega_using [hj]) (show (stackArg s 3).toNat < 2 ^ 64 by omega_using [])]
    done) rfl) fun u' ⟨⟨hm, h10', hz, hdx'⟩, k'⟩ => ⟨hz, (hI.keep.trans k').mono (by decide), ?_, ?_, h10', ?_⟩
  · rw [hm]
    exact Outside.wb (Outside.mono hI.out (by omega_using []) (by omega_using [])) _ (by omega_using []) (by omega_using []) (by unfold oEM; omega_using [hP, hk2, hj])
  · intro i hi
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [byte_wb _ _ _ (by omega_using [hi]) (by unfold oEM; omega_arith) (by unfold oEM; omega_using [hP, hk2, hj])]; exact hI.ps i hi
    · exact byte_wb_self _ _ _ _
  · rw [hdx', hI.rdx, bytesAt_succ, zmask_snoc]

end VG.Proof.RsaPkcs1Enc.X86_64

end

end

/-!
# RSAES-PKCS1-v1_5 encryption on x86-64: the encoded message

The separator and the zero test's slot (`sep_run`), the copy of `M`
(`msgLoop_ok`, `msgCopy_ok`), and, from the bytes they leave, `EM`
(`em_eq`): after the first four pieces, the frame holds
`EM = 0x00 ‖ 0x02 ‖ PS ‖ 0x00 ‖ M` (`em_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86_64

open VG VG.X86_64 VG.Impl.RsaPkcs1Enc.X86_64.Encrypt
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

/-! ## `EM` from its bytes -/

theorem map_getD_range (L : List Byte) : (List.range L.length).map (fun i => L.getD i 0) = L :=
  List.ext_getElem (by simp) fun i h₁ _ => by simp at h₁; simp [h₁]

theorem getD_app (l₁ l₂ : List Byte) (i : Nat) :
    (l₁ ++ l₂).getD i 0 = if i < l₁.length then l₁.getD i 0 else l₂.getD (i - l₁.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_zero (n : Nat) : [(0 : Byte)].getD n 0 = 0 := by rcases n with _ | n <;> rfl

theorem getD_encode (M PS : List Byte) (i : Nat) :
    (Spec.RsaPkcs1Enc.encode M PS).getD i 0 =
      if i = 0 then 0 else if i = 1 then 2 else if i < PS.length + 2 then PS.getD (i - 2) 0
      else if i = PS.length + 2 then 0 else M.getD (i - PS.length - 3) 0 := by
  simp only [Spec.RsaPkcs1Enc.encode, getD_app, List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> first
    | omega_arith
    | exact getD_zero _
    | (subst_vars; rfl)
    | (congr 1; omega_arith)

/-- `EM` in memory, from its bytes. -/
theorem em_eq {m : Mem} {base : Addr} {M PS : List Byte} {k : Nat} (hk : k = PS.length + M.length + 3)
    (hk' : k < 2 ^ 64) (b0 : m (off base 0) = 0) (b1 : m (off base 1) = 2)
    (bp : ∀ i < PS.length, m (off base (2 + i)) = PS.getD i 0) (bs : m (off base (2 + PS.length)) = 0)
    (bm : ∀ j < M.length, m (off base (3 + PS.length + j)) = M.getD j 0) :
    Spec.Rsa.bytesAt m base k = Spec.RsaPkcs1Enc.encode M PS := by
  have hl : (Spec.RsaPkcs1Enc.encode M PS).length = k := by simp [Spec.RsaPkcs1Enc.encode, hk]; omega_arith
  rw [← map_getD_range (Spec.RsaPkcs1Enc.encode M PS), hl, Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [getD_encode, show base + BitVec.ofNat 64 i = off base i from rfl]
  split
  · subst_vars; exact b0
  split
  · subst_vars; exact b1
  split
  · rw [show i = 2 + (i - 2) by omega_arith]
    rw [show 2 + (i - 2) - 2 = i - 2 by omega_arith]
    exact bp _ (by omega_arith)
  split
  · subst_vars; rw [Nat.add_comm]; exact bs
  · rw [show i = 3 + PS.length + (i - PS.length - 3) by omega_arith, show 3 + PS.length + (i - PS.length - 3) - PS.length - 3 = i - PS.length - 3 by omega_arith]
    exact bm _ (by omega_arith)

/-! ## The separator -/

/-- `rsp + n + d` for `rsp = p`. -/
theorem add_reg_imm (p : Addr) (n d : Nat) (hd : d < 2 ^ 31) :
    p + BitVec.ofNat 64 n + BitVec.signExtend 64 (BitVec.ofNat 32 d) = off p (d + n) := by
  rw [sx_ofNat hd, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

theorem sep_run {s t : State} (hp : EPre s) (hsp : t.gpr .rsp = fb s) (hrd : t.rd = s.rd)
    (hwr : t.wr = ⟨fb s, frameBytes⟩ :: s.wr) (ho : Outside (fb s) 0 frameBytes s.mem t.mem)
    (hcx : t.gpr .rcx = stackArg s 3) :
    WP isa (.block sep) t fun t' =>
      t'.mem = (t.mem.writeW (off (fb s) (oEM + 2 + (stackArg s 3).toNat)) (0 : Byte)).writeW (off (fb s) oZ)
        (t.gpr .rdx) ∧
      t'.gpr .rdi = off (fb s) (oEM + 3 + (stackArg s 3).toNat) ∧ t'.gpr .rsi = stackArg s 0 ∧
      t'.gpr .rcx = stackArg s 1 ∧ t'.gpr .r10 = BitVec.ofNat 64 0 ∧
      t'.zf = some (stackArg s 1 == 0) ∧ Keep [.rax, .rdi, .rsi, .rcx, .r10, .r11] t t' := by
  have hF := fb_toNat hp
  have hP := hp.psLen
  have hk2 := hp.k2
  have hs : Scr t (fb s) frameBytes := Scr.of_mem (by rw [hwr]; exact List.mem_cons_self ..)
    (by have := hF.1; omega_arith)
  have hcx' : t.gpr .rcx = BitVec.ofNat 64 (stackArg s 3).toNat := by rw [hcx]; simp
  have hst : InRegions t.wr (off (fb s) (oEM + 2 + (stackArg s 3).toNat)) 1 :=
    hs.st8 (by unfold frameBytes oEM; omega_arith)
  refine WP.mono (WP.keep [.rax, .rdi, .rsi, .rcx, .r10, .r11] (c := .block sep) (Q := fun t' =>
      t'.mem = (t.mem.writeW (off (fb s) (oEM + 2 + (stackArg s 3).toNat)) (0 : Byte)).writeW (off (fb s) oZ)
        (t.gpr .rdx) ∧
      t'.gpr .rdi = off (fb s) (oEM + 3 + (stackArg s 3).toNat) ∧ t'.gpr .rsi = stackArg s 0 ∧
      t'.gpr .rcx = stackArg s 1 ∧ t'.gpr .r10 = BitVec.ofNat 64 0 ∧
      t'.zf = some (stackArg s 1 == 0)) ?_ rfl) fun t' ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2, k⟩
  have ha0 := arg_in hp hrd t.wr (show 0 < 6 by decide)
  have ha1 := arg_in hp hrd t.wr (show 1 < 6 by decide)
  xrun [sep, ea_bx (j := (stackArg s 3).toNat) (p := fb s), ea_sp, ea_arg (s := s), hsp, hcx', hst,
    hs.st (d := oZ) (by decide), ha0, ha1, arg_outside hp ho (show 0 < 6 by decide),
    arg_outside hp ho (show 1 < 6 by decide), add_reg_imm _ _ _ (show oEM + 3 < 2 ^ 31 by decide), BitVec.and_self, zero_trunc]
  done

/-! ## `M` -/

/-- After `j` bytes of `M`, from the state `t₀` before the loop, whose `rdi`
is `EM`'s byte `o`. -/
structure MsgInv (s t₀ : State) (o j : Nat) (t : State) : Prop where
  keep : Keep [.rax, .r10] t₀ t
  out : Outside (fb s) o j t₀.mem t.mem
  msg : ∀ i < j, byte t.mem (fb s) (o + i) = s.mem (stackArg s 0 + BitVec.ofNat 64 i)
  r10 : t.gpr .r10 = BitVec.ofNat 64 j

theorem msgLoop_ok {s t₀ : State} (hp : EPre s) {o : Nat} (_ho' : oEM + 3 ≤ o)
    (hoK : o + (stackArg s 1).toNat ≤ oEM + (s.gpr .rcx).toNat) (hm0 : 0 < (stackArg s 1).toNat)
    (hrd : t₀.rd = s.rd) (hwr : t₀.wr = ⟨fb s, frameBytes⟩ :: s.wr)
    (ho : Outside (fb s) 0 frameBytes s.mem t₀.mem) (hdi : t₀.gpr .rdi = off (fb s) o)
    (hsi : t₀.gpr .rsi = stackArg s 0) (hcx : t₀.gpr .rcx = stackArg s 1)
    (h10 : t₀.gpr .r10 = BitVec.ofNat 64 0) :
    WP isa msgLoop t₀ (MsgInv s t₀ o (stackArg s 1).toNat) := by
  have hF := fb_toNat hp
  have hk2 := hp.k2
  have hs : Scr t₀ (fb s) frameBytes := Scr.of_mem (by rw [hwr]; exact List.mem_cons_self ..)
    (by have := hF.1; omega_arith)
  have hcx' : t₀.gpr .rcx = BitVec.ofNat 64 (stackArg s 1).toNat := by rw [hcx]; simp
  refine wp_upto (a := 0) (N := (stackArg s 1).toNat) hm0 (MsgInv s t₀ o) ?_ (fun _ h => h)
    ⟨Keep.refl _ _, Outside.refl _ _ _ _, fun _ h => absurd h (by omega_arith), h10⟩
  intro j _ hj u hI
  have hdi' : u.gpr .rdi = off (fb s) o := (hI.keep.gpr (by decide)).trans hdi
  have hsi' : u.gpr .rsi = stackArg s 0 := (hI.keep.gpr (by decide)).trans hsi
  have hcx'' : u.gpr .rcx = BitVec.ofNat 64 (stackArg s 1).toNat := (hI.keep.gpr (by decide)).trans hcx'
  have hin : InRegions (u.rd ++ u.wr) (off (stackArg s 0) j) 1 := by
    rw [hI.keep.2.1, hrd]
    exact hp.hrd.left _ _ ⟨⟨stackArg s 0, (stackArg s 1).toNat⟩, by simp,
      Offset.contains_base _ (by omega_arith) (by have := hp.wM; omega_arith)⟩
  have hst : InRegions u.wr (off (fb s) (o + j)) 1 :=
    (hs.congr (hI.keep.2.2)).st8 (by unfold frameBytes oEM at *; omega_arith)
  have hb : u.mem (off (stackArg s 0) j) = s.mem (stackArg s 0 + BitVec.ofNat 64 j) := by
    have hd : (stkR s).Disjoint ⟨stackArg s 0, (stackArg s 1).toNat⟩ := hp.dKm
    rw [hI.out _ (.inr ?_)]
    · exact byte_outside ho hd (by have := hp.wM; omega_arith) hj
    · have := outside_frame s (x := off (stackArg s 0) j) fun hc =>
        hd _ hc (Offset.contains_base _ (by omega_arith) (by have := hp.wM; omega_arith))
      unfold frameBytes oEM at *; omega_arith
  refine WP.mono (WP.keep [.rax, .r10] (Q := fun u' =>
      u'.mem = u.mem.writeW (off (fb s) (o + j)) (s.mem (stackArg s 0 + BitVec.ofNat 64 j)) ∧
      u'.gpr .r10 = BitVec.ofNat 64 (j + 1) ∧ u'.zf = some (decide (j + 1 = (stackArg s 1).toNat))) (by
    xrun [msgLoop, ea_bx (j := j) (p := stackArg s 0), ea_bx (j := j) (p := off (fb s) o), hsi', hdi',
      hin, hst, hb, hI.r10, hcx'', ofNat_add_one, trunc_zext, off_off, Nat.zero_add,
      ofNat_sub_beq (show j + 1 < 2 ^ 64 by omega_arith) (show (stackArg s 1).toNat < 2 ^ 64 by omega_arith)]
    done) rfl) fun u' ⟨⟨hm, h10', hz⟩, k'⟩ => ⟨hz, (hI.keep.trans k').mono (by decide), ?_, ?_, h10'⟩
  · rw [hm]
    exact Outside.wb (Outside.mono hI.out (by omega_arith) (by omega_arith)) _ (by omega_arith) (by omega_arith)
      (by unfold frameBytes oEM at *; omega_arith)
  · intro i hi
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [byte_wb _ _ _ (by omega_arith) (by unfold frameBytes oEM at *; omega_arith) (by unfold frameBytes oEM at *; omega_arith)]
      exact hI.msg i hi
    · exact byte_wb_self _ _ _ _

end VG.Proof.RsaPkcs1Enc.X86_64

end

/-! ### `RsaPkcs1Enc.X86_64.EncPre`, which this module and modules that import it used -/

section

/-!
# RSAES-PKCS1-v1_5 encryption on x86-64: up to the call

From the frame's push, the first four pieces (`setup`, `psLoop`, `sep`,
`msgCopy`) leave the slots, the call's stack arguments, the zero test of
`PS` and `EM = 0x00 ‖ 0x02 ‖ PS ‖ 0x00 ‖ M` in the frame (`PreCall`,
`em_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86_64

open VG VG.X86_64 VG.Impl.RsaPkcs1Enc.X86_64.Encrypt
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

/-- The message, the padding string and the modulus' length of an entry
state. -/
abbrev msgB (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat
abbrev psB (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (stackArg s 2) (stackArg s 3).toNat
abbrev kOf (s : State) : Nat := (s.gpr .rcx).toNat

/-- The slots and the call's stack arguments, in memory `m`. -/
structure Slots (s : State) (m : Mem) : Prop where
  sOut : word m (fb s) oOut = s.gpr .rdi
  sN : word m (fb s) oN = s.gpr .rdx
  sK : word m (fb s) oK = s.gpr .rcx
  sE : word m (fb s) oE = s.gpr .r8
  sEl : word m (fb s) oEl = s.gpr .r9
  a0 : m.readW (fb s) 64 = off (fb s) oEM
  a1 : word m (fb s) 8 = s.gpr .rcx
  a2 : word m (fb s) 16 = stackArg s 4
  a3 : word m (fb s) 24 = stackArg s 5

/-- Changes from offset `oZ` on keep the slots. -/
theorem Slots.outside {s : State} {m m' : Mem} (h : Slots s m) {o n : Nat} (ho : oZ ≤ o)
    (h' : Outside (fb s) o n m m') : Slots s m' := by
  have w : ∀ {d : Nat}, d + 8 ≤ oZ → word m' (fb s) d = word m (fb s) d := fun hd =>
    h'.word (.inl (by omega_using [ho, hd])) (by unfold oZ at hd; omega_using [hd])
  refine ⟨(w (by decide)).trans h.sOut, (w (by decide)).trans h.sN, (w (by decide)).trans h.sK,
    (w (by decide)).trans h.sE, (w (by decide)).trans h.sEl, ?_, (w (by decide)).trans h.a1,
    (w (by decide)).trans h.a2, (w (by decide)).trans h.a3⟩
  have := w (d := 0) (by decide)
  simp only [Bignum.word, off_zero] at this
  rw [this]; exact h.a0

theorem setupMem_slots (s : State) : Slots s (setupMem s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | omega) only [setupMem, word_ww, word_wb, word_ww0,
      word0_ww, word0_wb, Mem.readW_writeW_self64]

theorem setupMem_outside (s : State) : Outside (fb s) 0 frameBytes s.mem (setupMem s) := by
  unfold setupMem
  refine Outside.wb (Outside.wb (Outside.ww (Outside.ww (Outside.ww (Outside.ww0 (Outside.ww (Outside.ww
    (Outside.ww (Outside.ww (Outside.ww (Outside.refl _ _ _ _) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_)
    _ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_ <;> decide

theorem setupMem_b0 (s : State) : byte (setupMem s) (fb s) oEM = 0 := by
  unfold setupMem
  rw [byte_wb _ _ _ (by decide) (by decide) (by decide), byte_wb_self]

theorem setupMem_b1 (s : State) : byte (setupMem s) (fb s) (oEM + 1) = 2 := by
  unfold setupMem
  rw [byte_wb_self]

/-- Just before the call's arguments: the slots, the zero test of `PS` and
`EM`, with memory changed only in the frame. -/
structure PreCall (s t : State) : Prop where
  rsp : t.gpr .rsp = fb s
  rd : t.rd = s.rd
  wr : t.wr = ⟨fb s, frameBytes⟩ :: s.wr
  out : Outside (fb s) 0 frameBytes s.mem t.mem
  slots : Slots s t.mem
  sZ : word t.mem (fb s) oZ = zmask (psB s)
  em : Spec.Rsa.bytesAt t.mem (off (fb s) oEM) (kOf s) = Spec.RsaPkcs1Enc.encode (msgB s) (psB s)

theorem getD_bytesAt (m : Mem) (p : Addr) {n i : Nat} (hi : i < n) :
    (Spec.Rsa.bytesAt m p n).getD i 0 = m (p + BitVec.ofNat 64 i) := by
  simp [Spec.Rsa.bytesAt, hi]

theorem bytesAt_len (m : Mem) (p : Addr) (n : Nat) : (Spec.Rsa.bytesAt m p n).length = n := by
  simp [Spec.Rsa.bytesAt]

/-! ## The pieces -/

/-- After the first block. -/
structure AfterSetup (s t : State) : Prop where
  mem : t.mem = setupMem s
  rsi : t.gpr .rsi = stackArg s 2
  rcx : t.gpr .rcx = stackArg s 3
  r10 : t.gpr .r10 = BitVec.ofNat 64 0
  rdx : t.gpr .rdx = 0
  keep : Keep [.r10, .r11, .rsi, .rax, .rdi, .rcx, .rdx] (allocState frameBytes s) t

theorem setup_step {s : State} (hp : EPre s) : WP isa (.block setup) (allocState frameBytes s) (AfterSetup s) :=
  WP.mono (setup_run hp) fun _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩

/-- What the bytes of `EM` and the frame hold from `PS` on. -/
structure AfterPs (s t : State) : Prop where
  rsp : t.gpr .rsp = fb s
  rd : t.rd = s.rd
  wr : t.wr = ⟨fb s, frameBytes⟩ :: s.wr
  out : Outside (fb s) 0 frameBytes s.mem t.mem
  slots : Slots s t.mem
  e0 : byte t.mem (fb s) oEM = 0
  e1 : byte t.mem (fb s) (oEM + 1) = 2
  ep : ∀ i < (stackArg s 3).toNat, byte t.mem (fb s) (oEM + 2 + i) = (psB s).getD i 0
  rcx : t.gpr .rcx = stackArg s 3
  rdx : t.gpr .rdx = zmask (psB s)

theorem ps_step {s t₁ : State} (hp : EPre s) (h : AfterSetup s t₁) : WP isa psLoop t₁ (AfterPs s) := by
  have hF := fb_toNat hp
  have hP := hp.psLen
  have hk2 := hp.k2
  have hml := hp.hml
  have hfb : frameBytes = 1112 := rfl
  have hoEM : oEM = 80 := rfl
  have hsp₁ : t₁.gpr .rsp = fb s := (h.keep.gpr (by decide)).trans rfl
  have hrd₁ : t₁.rd = s.rd := h.keep.2.1
  have hwr₁ : t₁.wr = ⟨fb s, frameBytes⟩ :: s.wr := h.keep.2.2
  have ho₁ : Outside (fb s) 0 frameBytes s.mem t₁.mem := h.mem ▸ setupMem_outside s
  refine WP.mono (psLoop_ok hp hsp₁ hrd₁ hwr₁ ho₁ h.rsi h.rcx h.r10 h.rdx) fun t₂ hI => ?_
  have hb₂ : ∀ d, d < oEM + 2 → byte t₂.mem (fb s) d = byte t₁.mem (fb s) d := fun d hd =>
    hI.out _ (.inl (by rw [ofs_off0 _ (by omega_using [hoEM, hd])]; omega_using [hd]))
  exact ⟨(hI.keep.gpr (by decide)).trans hsp₁, hI.keep.2.1.trans hrd₁, hI.keep.2.2.trans hwr₁,
    Outside.trans ho₁ (Outside.mono hI.out (by omega_using []) (by omega_using [hP, hk2, hfb, hoEM])),
    Slots.outside (h.mem ▸ setupMem_slots s) (by decide) hI.out,
    by rw [hb₂ _ (by omega_using []), h.mem, setupMem_b0], by rw [hb₂ _ (by omega_using []), h.mem, setupMem_b1],
    fun i hi => by rw [hI.ps i hi, getD_bytesAt _ _ hi], (hI.keep.gpr (by decide)).trans h.rcx, hI.rdx⟩

/-- After the separator: what the copy of `M` needs and keeps. -/
structure Mid (s t : State) : Prop where
  rsp : t.gpr .rsp = fb s
  rd : t.rd = s.rd
  wr : t.wr = ⟨fb s, frameBytes⟩ :: s.wr
  out : Outside (fb s) 0 frameBytes s.mem t.mem
  slots : Slots s t.mem
  e0 : byte t.mem (fb s) oEM = 0
  e1 : byte t.mem (fb s) (oEM + 1) = 2
  ep : ∀ i < (stackArg s 3).toNat, byte t.mem (fb s) (oEM + 2 + i) = (psB s).getD i 0
  es : byte t.mem (fb s) (oEM + 2 + (stackArg s 3).toNat) = 0
  ez : word t.mem (fb s) oZ = zmask (psB s)
  rdi : t.gpr .rdi = off (fb s) (oEM + 3 + (stackArg s 3).toNat)
  rsi : t.gpr .rsi = stackArg s 0
  rcx : t.gpr .rcx = stackArg s 1
  r10 : t.gpr .r10 = BitVec.ofNat 64 0
  zf : t.zf = some (stackArg s 1 == 0)

theorem sep_step {s t₂ : State} (hp : EPre s) (h : AfterPs s t₂) : WP isa (.block sep) t₂ (Mid s) := by
  have hF := fb_toNat hp
  have hP := hp.psLen
  have hk2 := hp.k2
  have hml := hp.hml
  have hfb : frameBytes = 1112 := rfl
  have hoEM : oEM = 80 := rfl
  refine WP.mono (sep_run hp h.rsp h.rd h.wr h.out h.rcx) fun t₃ ⟨hm₃, hdi₃, hsi₃, hcx₃, h10₃, hz₃, k₃⟩ => ?_
  have hb₃ : ∀ d, oEM ≤ d → d < oEM + 2 + (stackArg s 3).toNat → byte t₃.mem (fb s) d = byte t₂.mem (fb s) d := by
    intro d hd hd'
    rw [hm₃, byte_ww _ _ _ (by unfold oZ oEM at *; omega_using [hd]) (by omega_using [hP, hk2, hoEM, hd']) (by decide),
      byte_wb _ _ _ (by omega_using [hd']) (by omega_using [hP, hk2, hoEM, hd']) (by omega_using [hP, hk2, hoEM])]
  refine ⟨(k₃.gpr (by decide)).trans h.rsp, k₃.2.1.trans h.rd, k₃.2.2.trans h.wr, ?_, ?_,
    by rw [hb₃ _ (Nat.le_refl _) (by omega_using [])]; exact h.e0, by rw [hb₃ _ (by omega_using []) (by omega_using [])]; exact h.e1,
    fun i hi => by rw [hb₃ _ (by omega_using []) (by omega_using [hi])]; exact h.ep i hi, ?_, ?_, hdi₃, hsi₃, hcx₃, h10₃, hz₃⟩
  · rw [hm₃]
    exact Outside.ww (Outside.wb h.out _ (by omega_using []) (by omega_using [hP, hk2, hfb, hoEM]) (by omega_using [hP, hk2, hoEM])) _ (by decide) (by decide) (by decide)
  · rw [hm₃]
    have s₂' : Slots s (t₂.mem.writeW (off (fb s) (oEM + 2 + (stackArg s 3).toNat)) (0 : Byte)) :=
      Slots.outside h.slots (o := oEM + 2 + (stackArg s 3).toNat) (n := 1) (by unfold oZ oEM; omega_using [])
        (writeB_outside _ _ _ (by omega_using [hP, hk2, hoEM]))
    exact Slots.outside s₂' (o := oZ) (n := 8) (Nat.le_refl _) (writeW_outside _ _ _ (by decide))
  · rw [hm₃, byte_ww _ _ _ (by unfold oZ oEM at *; omega_using []) (by omega_using [hP, hk2, hoEM]) (by decide), byte_wb_self]
  · rw [hm₃, word_writeW_self]; exact h.rdx

/-- From what `Mid` keeps, and `M` after the separator: `PreCall`. -/
theorem preCall_of {s t₃ t₄ : State} (hp : EPre s) (h : Mid s t₃) (hsp₄ : t₄.gpr .rsp = fb s) (hrd₄ : t₄.rd = s.rd)
    (hwr₄ : t₄.wr = ⟨fb s, frameBytes⟩ :: s.wr)
    (ho : Outside (fb s) (oEM + 3 + (stackArg s 3).toNat) (stackArg s 1).toNat t₃.mem t₄.mem)
    (hm : ∀ i < (stackArg s 1).toNat, byte t₄.mem (fb s) (oEM + 3 + (stackArg s 3).toNat + i) =
      s.mem (stackArg s 0 + BitVec.ofNat 64 i)) : PreCall s t₄ := by
  have hF := fb_toNat hp
  have hP := hp.psLen
  have hk2 := hp.k2
  have hml := hp.hml
  have hfb : frameBytes = 1112 := rfl
  have hoEM : oEM = 80 := rfl
  have hk1 := hp.k1
  have hPS : (psB s).length = (stackArg s 3).toNat := bytesAt_len _ _ _
  have hM : (msgB s).length = (stackArg s 1).toNat := bytesAt_len _ _ _
  have hk : ∀ d, d < oEM + 3 + (stackArg s 3).toNat → byte t₄.mem (fb s) d = byte t₃.mem (fb s) d :=
    fun d hd => ho _ (.inl (by rw [ofs_off0 _ (by omega_using [hP, hk2, hoEM, hd])]; omega_using [hd]))
  refine ⟨hsp₄, hrd₄, hwr₄, Outside.trans h.out (Outside.mono ho (by omega_using []) (by unfold frameBytes oEM; omega_using [hP, hk2])),
    Slots.outside h.slots (by unfold oZ oEM; omega_using []) ho, ?_, ?_⟩
  · rw [ho.word (.inl (by unfold oZ oEM; omega_using [])) (by decide)]; exact h.ez
  · refine em_eq (by rw [hPS, hM]; simp only [kOf]; omega_using [hP]) (by simp only [kOf]; omega_using []) ?_ ?_ (fun i hi => ?_) ?_
      (fun j hj => ?_)
    · rw [off_off]; show byte t₄.mem (fb s) (oEM + 0) = 0
      rw [Nat.add_zero, hk _ (by omega_using []), h.e0]
    · rw [off_off]; show byte t₄.mem (fb s) (oEM + 1) = 2
      rw [hk _ (by omega_using []), h.e1]
    · rw [off_off]; show byte t₄.mem (fb s) (oEM + (2 + i)) = _
      rw [← Nat.add_assoc, hk _ (by omega_using [hPS, hi]), h.ep i (by omega_using [hPS, hi])]
    · rw [off_off]; show byte t₄.mem (fb s) (oEM + (2 + (psB s).length)) = 0
      rw [← Nat.add_assoc, hPS, hk _ (by omega_using []), h.es]
    · rw [off_off]; show byte t₄.mem (fb s) (oEM + (3 + (psB s).length + j)) = _
      rw [hPS, show oEM + (3 + (stackArg s 3).toNat + j) = oEM + 3 + (stackArg s 3).toNat + j by
        omega_using [], hm j (by omega_using [hM, hj]), getD_bytesAt _ _ (by omega_using [hM, hj])]

theorem eval_ne_mid {s t : State} (h : Mid s t) : isa.eval .ne t = some (!(stackArg s 1 == 0)) := by
  simp only [eval, h.zf, Option.map_some]

/-- The copy of `M`, when it is not empty. -/
theorem msgLoop_step {s t₃ : State} (hp : EPre s) (h : Mid s t₃) (hm0 : 0 < (stackArg s 1).toNat) :
    WP isa msgLoop t₃ (PreCall s) := by
  have hP := hp.psLen
  refine WP.mono (msgLoop_ok hp (o := oEM + 3 + (stackArg s 3).toNat) (by omega_using []) (by omega_using [hP]) hm0 h.rd h.wr h.out
    h.rdi h.rsi h.rcx h.r10) fun t₄ hJ => ?_
  exact preCall_of hp h ((hJ.keep.gpr (by decide)).trans h.rsp) (hJ.keep.2.1.trans h.rd)
    (hJ.keep.2.2.trans h.wr) hJ.out hJ.msg

/-- An empty `M`. -/
theorem empty_step {s t₃ : State} (hp : EPre s) (h : Mid s t₃) (hm0 : (stackArg s 1).toNat = 0) :
    PreCall s t₃ :=
  preCall_of hp h h.rsp h.rd h.wr (by rw [hm0]; exact Outside.refl _ _ _ _) fun i hi => absurd hi (by omega_using [hm0])

theorem copy_step {s t₃ : State} (hp : EPre s) (h : Mid s t₃) : WP isa msgCopy t₃ (PreCall s) := by
  refine WP.ite (!(stackArg s 1 == 0)) (eval_ne_mid h) (fun hne => ?_) (fun heq => ?_)
  · refine msgLoop_step hp h ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne] at hne
    exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (by simp [h]))
  · refine WP.block_nil (empty_step hp h ?_)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, beq_iff_eq] at heq
    rw [heq]; rfl

theorem em_ok {s : State} (hp : EPre s) :
    WP isa (.seq (.block setup) (.seq psLoop (.seq (.block sep) msgCopy))) (allocState frameBytes s)
      (PreCall s) :=
  WP.seq (WP.mono (setup_step hp) fun _ h₁ => WP.seq (WP.mono (ps_step hp h₁) fun _ h₂ =>
    WP.seq (WP.mono (sep_step hp h₂) fun _ h₃ => copy_step hp h₃)))

end VG.Proof.RsaPkcs1Enc.X86_64

end

end

/-!
# RSAES-PKCS1-v1_5 encryption on x86-64: the call of `vg_rsa_public_checked`

The call's arguments from the slots (`callArgs_run`), what the callee reads
and writes (`pubRd`, `pubWr`), and what holds after the call (`AfterCall`,
`PostCall`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86_64

open VG VG.X86_64 VG.Impl.RsaPkcs1Enc.X86_64.Encrypt
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

/-! ## The arguments -/

theorem callArgs_run {s t : State} (hp : EPre s) (h : PreCall s t) :
    WP isa (.block callArgs) t fun t' => t'.mem = t.mem ∧ t'.gpr .rdi = s.gpr .rdi ∧ t'.gpr .rsi = s.gpr .rcx ∧
      t'.gpr .rdx = s.gpr .rdx ∧ t'.gpr .rcx = s.gpr .rcx ∧ t'.gpr .r8 = s.gpr .r8 ∧ t'.gpr .r9 = s.gpr .r9 ∧
      Keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9] t t' := by
  have hF := fb_toNat hp
  have hs : Scr t (fb s) frameBytes := Scr.of_mem (by rw [h.wr]; exact List.mem_cons_self ..)
    (by have := hF.1; omega_arith)
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9] (c := .block callArgs) (Q := fun t' =>
      t'.mem = t.mem ∧ t'.gpr .rdi = s.gpr .rdi ∧ t'.gpr .rsi = s.gpr .rcx ∧ t'.gpr .rdx = s.gpr .rdx ∧
      t'.gpr .rcx = s.gpr .rcx ∧ t'.gpr .r8 = s.gpr .r8 ∧ t'.gpr .r9 = s.gpr .r9) ?_ rfl)
    fun t' ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, k⟩
  xrun [callArgs, ea_sp, h.rsp, hs.ld (d := oOut) (by decide), hs.ld (d := oK) (by decide),
    hs.ld (d := oN) (by decide), hs.ld (d := oE) (by decide), hs.ld (d := oEl) (by decide), h.slots.sOut,
    h.slots.sK, h.slots.sN, h.slots.sE, h.slots.sEl]
  done

/-! ## The callee's view -/

/-- Where the return address of a call from the frame is. -/
abbrev kb (s : State) : Addr := s.gpr .rsp - BitVec.ofNat 64 (frameBytes + 8)

theorem fb_sub8 (s : State) : fb s - 8 = kb s := by
  rw [fb_eq]; exact BitVec.add_sub_cancel _ _

theorem kb_toNat {s : State} (hp : EPre s) : (kb s).toNat + (frameBytes + 8) + 56 ≤ 2 ^ 64 ∧
    (kb s).toNat + (frameBytes + 8) = (s.gpr .rsp).toNat := by
  have := hp.sp1; have := hp.sp2
  simp only [kb, BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold encStack frameBytes at *; omega_arith

/-- The stack argument `i` of a function called from the frame is the
frame's word `8 i`. -/
theorem stackArg_entry {s t : State} (hsp : t.gpr .rsp = fb s) (rd wr : List Region) {i : Nat} (hi : i < 400) :
    stackArg (t.callEntry.withRegions rd wr) i = word t.mem (fb s) (8 * i) := by
  have hsep := Offset.sep (kb s) (d := 8 * (i + 1)) (n := 8) (e := 0) (k := 8) (by omega_arith) (by omega_arith) (by omega_arith)
  rw [show kb s + BitVec.ofNat 64 0 = kb s from BitVec.add_zero _] at hsep
  simp only [stackArg, stackArgAddr, State.withRegions_mem, State.withRegions_gpr, State.callEntry_rsp,
    State.callEntry_mem, hsp, fb_sub8]
  rw [Mem.readW_writeW_sep hsep (by decide)]
  show _ = t.mem.readW (off (fb s) (8 * i)) 64
  rw [fb_eq, off_off, show 8 + 8 * i = 8 * (i + 1) by omega_arith]

theorem stackArgAddr_entry {s t : State} (hsp : t.gpr .rsp = fb s) (rd wr : List Region) :
    stackArgAddr (t.callEntry.withRegions rd wr) 0 = fb s := by
  simp only [stackArgAddr, State.withRegions_gpr, State.callEntry_rsp, hsp, fb_sub8]
  rw [fb_eq]

/-- What `vg_rsa_public_checked` reads: `n`, `e`, `EM` and its stack
arguments. -/
def pubRd (s : State) : List Region :=
  [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩, ⟨s.gpr .r8, (s.gpr .r9).toNat⟩, ⟨off (fb s) oEM, (s.gpr .rcx).toNat⟩, ⟨fb s, 32⟩]

/-- What it writes: `out` and the working space. -/
def pubWr (s : State) : List Region :=
  [⟨s.gpr .rdi, (s.gpr .rcx).toNat⟩, ⟨stackArg s 4, (stackArg s 5).toNat * 8⟩]

theorem pub_covers {s t : State} (hp : EPre s) (h : PreCall s t) :
    Covers (pubRd s ++ pubWr s) (t.rd ++ t.wr) ∧ Covers (pubWr s) t.wr := by
  have hk2 := hp.k2
  have hsi := hp.hsi
  have e2 : oEM = 80 := rfl
  have e3 : frameBytes = 1112 := rfl
  have hfr : (⟨fb s, frameBytes⟩ : Region) ∈ t.wr := by rw [h.wr]; exact List.mem_cons_self ..
  have hscr : (⟨stackArg s 4, (stackArg s 5).toNat * 8⟩ : Region) ∈ t.wr := by rw [h.wr, hp.hwr]; simp
  have hout : (⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ : Region) ∈ t.wr := by rw [h.wr, hp.hwr]; simp
  have z : ∀ p : Addr, p = p + BitVec.ofNat 64 0 := fun p => (BitVec.add_zero p).symm
  have cw : Covers (pubWr s) t.wr := Covers.of_sub fun r hr => by
    simp only [pubWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hout, 0, z _, by dsimp only; omega_arith⟩
    · exact ⟨_, hscr, 0, z _, by dsimp only; omega_arith⟩
  refine ⟨Covers.append_left ?_ cw.right, cw⟩
  have cr : Covers [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩, ⟨s.gpr .r8, (s.gpr .r9).toNat⟩,
      ⟨stackArg s 0, (stackArg s 1).toNat⟩, ⟨stackArg s 2, (stackArg s 3).toNat⟩, ⟨stackArgAddr s 0, 48⟩]
      (t.rd ++ t.wr) := by rw [h.rd]; exact hp.hrd.left
  apply Covers.of_forall
  intro r hr
  simp only [pubRd, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (Covers.of_mem (by intro r hr; rw [List.mem_singleton.mp hr]; simp)).trans cr
  · exact (Covers.of_mem (by intro r hr; rw [List.mem_singleton.mp hr]; simp)).trans cr
  · exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_append_right _ hfr, oEM, rfl, by dsimp only; omega_arith⟩
  · exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_append_right _ hfr, 0, z _, by dsimp only; omega_arith⟩

/-- Memory changed by a call from the frame, within regions in the stack
the function uses, `out` or the working space. -/
theorem frame_call {s : State} {m₁ m₂ m₃ : Mem} (h₁ : Frame [stkR s, outR s, scrR s] m₁ m₂) {rs : List Region}
    (h₂ : Frame rs m₂ m₃) (hs : ∀ r ∈ rs, Region.Sub r (stkR s) ∨ Region.Sub r (outR s) ∨ Region.Sub r (scrR s)) :
    Frame [stkR s, outR s, scrR s] m₁ m₃ :=
  h₁.trans (h₂.sub fun r hr => by
    rcases hs r hr with h | h | h
    · exact ⟨_, List.mem_cons_self .., h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩)

theorem sub_refl (r : Region) : Region.Sub r r := fun _ h => h

/-- A buffer of the caller that the function does not write, from memory
changed only where it may write. -/
theorem bytes_of_frame {s : State} {m : Mem} (hf : Frame [stkR s, outR s, scrR s] s.mem m) {p : Addr} {len : Nat}
    (hk : (stkR s).Disjoint ⟨p, len⟩) (ho : (outR s).Disjoint ⟨p, len⟩) (hs : (scrR s).Disjoint ⟨p, len⟩)
    (hl : len ≤ 2 ^ 64) : Spec.Rsa.bytesAt m p len = Spec.Rsa.bytesAt s.mem p len := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => hf.bytes (R := ⟨p, len⟩) (fun r hr => ?_) hl (List.mem_range.mp hi)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hk.symm
  · exact ho.symm
  · exact hs.symm

/-- The modulus and the exponent of an entry state. -/
abbrev nB (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat
abbrev eB (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (s.gpr .r8) (s.gpr .r9).toNat

/-- After the call, whatever it wrote to `out`: the frame and its slots. -/
structure AfterCall (s t : State) : Prop where
  rsp : t.gpr .rsp = fb s
  rd : t.rd = s.rd
  wr : t.wr = ⟨fb s, frameBytes⟩ :: s.wr
  mem : Frame [stkR s, outR s, scrR s] s.mem t.mem
  slots : Slots s t.mem
  sZ : word t.mem (fb s) oZ = zmask (psB s)

/-- After the call. -/
structure PostCall (s t : State) : Prop extends AfterCall s t where
  res : Spec.Rsa.written t.mem (s.gpr .rdi) (kOf s) ((t.gpr .rax).setWidth 32)
    (Spec.Rsa.publicOpChecked (nB s) (eB s) (Spec.RsaPkcs1Enc.encode (msgB s) (psB s)))

/-- The return address a call from the frame stores. -/
theorem callEntry_frame {s t : State} (hsp : t.gpr .rsp = fb s) : Frame [below (fb s) 8] t.mem t.callEntry.mem := by
  rw [State.callEntry_mem, hsp]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))

theorem below_eq (s : State) : below (fb s) 8 = ⟨kb s, 8⟩ := by
  simp only [below]; rw [← fb_sub8]; rfl

/-- Words of the frame below `EM` are apart from what the call writes. -/
theorem slot_apart {s : State} (hp : EPre s) {d n : Nat} (hd : d + n ≤ frameBytes) :
    ∀ r ∈ pubWr s ++ [below (fb s) 16], (⟨off (fb s) d, n⟩ : Region).Disjoint r := by
  have ⟨hK1, _⟩ := kb_toNat hp
  have e3 : frameBytes = 1112 := rfl
  have hsi := hp.hsi
  intro r hr
  simp only [pubWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := hp.dKo; rw [hsi] at this; exact this.sub_left (frame_sub s hd)
  · exact hp.dKs.sub_left (frame_sub s hd)
  · exact Offset.disjoint_below (fb s) (by omega_arith)

end VG.Proof.RsaPkcs1Enc.X86_64
