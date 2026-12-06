module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Calls
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.PPC64LE.Bytes
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.PPC64LE.HashTop
import VerifiedGarbage.Proof.Gather.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-KEM on PPC64LE: copying bytes and zeroing a polynomial

`copy` copies bytes one at a time (`copy_loop`, which ML-DSA's short copies
use), and `copyD` a doubleword at a time, with the gathers' loop
(`Proof/Gather/PPC64LE/Copy.lean`; `copyL`: the destination holds the
source's bytes, and nothing else changes); `zeroPoly` stores zero to every
coefficient, eight at a time (`zeroPoly_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.WriteBytes

theorem setWidth_byte (b : Byte) : (b.setWidth 64).setWidth 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega_using [] : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt this]

/-! ## `copy` -/

section
variable {s : State} {x y c : BitVec 64}

theorem copyBody_ok (h3 : s.gpr .r3 = x) (h4 : s.gpr .r4 = y) (h5 : s.gpr .r5 = c)
    (ir : InRegions (s.rd ++ s.wr) x 1) (ow : InRegions s.wr y 1) :
    WP isa (.block copyBody) s fun s' =>
      s'.gpr .r3 = x + BitVec.ofNat 64 1 ∧ s'.gpr .r4 = y + BitVec.ofNat 64 1 ∧
      s'.gpr .r5 = c - BitVec.ofNat 64 1 ∧ s'.mem = s.mem.writeW y (s.mem x) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  prun [copyBody, exec_lbz, exec_stb, Sample.read_one, setWidth_byte, h3, h4, h5, ir, ow]
  and_intros <;> first | exact trivial | rfl | pres_tac

end

/-- After copying `k` bytes of `len` from `S` to `D`. -/
structure CopyInv (S D : Addr) (len : Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = S + BitVec.ofNat 64 (1 * k)
  r4 : s.gpr .r4 = D + BitVec.ofNat 64 (1 * k)
  r5 : s.gpr .r5 = BitVec.ofNat 64 (len - k)
  cs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [⟨D, len⟩] s₀.mem s.mem
  bytes : ∀ t < k, s.mem (D + BitVec.ofNat 64 t) = s₀.mem (S + BitVec.ofNat 64 t)

theorem copy_step {S D : Addr} {len : Nat} {s₀ : State} (hlen : len < 2 ^ 64)
    (hd : (⟨S, len⟩ : Region).Disjoint ⟨D, len⟩)
    (cr : Covers [⟨S, len⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨D, len⟩] s₀.wr)
    {k : Nat} (hk : k < len) {s : State} (h : CopyInv S D len s₀ k s) :
    WP isa (.block copyBody) s fun s' =>
      CopyInv S D len s₀ (k + 1) s' ∧ (s'.gpr .r5 != 0) = decide (k + 1 ≠ len) := by
  have cS : (⟨S, len⟩ : Region).Contains (S + BitVec.ofNat 64 k) 1 := Offset.contains_base _ (by omega_using [hk]) (by omega_using [hlen, hk])
  have cD : (⟨D, len⟩ : Region).Contains (D + BitVec.ofNat 64 k) 1 := Offset.contains_base _ (by omega_using [hk]) (by omega_using [hlen, hk])
  have h3 := h.r3; have h4 := h.r4
  rw [Nat.one_mul] at h3 h4
  refine WP.mono (copyBody_ok h3 h4 h.r5 (by rw [h.rd, h.wr]; exact cr _ _ ⟨_, List.mem_singleton_self _, cS⟩)
    (by rw [h.wr]; exact cw _ _ ⟨_, List.mem_singleton_self _, cD⟩))
    fun s' ⟨r3, r4, r5, m, rd, wr, sp, cs⟩ => ⟨⟨?_, ?_, ?_, fun r hr => (cs r hr).trans (h.cs r hr),
      rd.trans h.rd, wr.trans h.wr, sp.trans h.sp, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [r3]; simpa using ptr_succ S 1 k
  · rw [r4]; simpa using ptr_succ D 1 k
  · rw [r5]; exact count_sub hk
  · rw [m]; exact h.frame.writeW (List.mem_singleton_self _) _ cD
  · rw [m, byte_writeW8 _ _ (by omega_using [hlen, hk]) (by omega_using [hlen, hk, ht])]
    have hsrc : s.mem (S + BitVec.ofNat 64 k) = s₀.mem (S + BitVec.ofNat 64 k) :=
      h.frame _ fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hd _ cS
    by_cases e : t = k
    · subst e; rw [ite_eq_left rfl, hsrc]
    · rw [ite_eq_right e]; exact h.bytes t (by omega_using [ht, e])
  · rw [r5, count_sub hk]; exact count_nz hk hlen

/-- `len` bytes copied from `S` to `D`, with the pointers and the count set
up in `r3`–`r5`. -/
theorem copy_loop {S D : Addr} {len : Nat} {s₀ : State} (hlen : len < 2 ^ 64) (hl0 : 0 < len)
    (hd : (⟨S, len⟩ : Region).Disjoint ⟨D, len⟩)
    (cr : Covers [⟨S, len⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨D, len⟩] s₀.wr)
    (h3 : s₀.gpr .r3 = S) (h4 : s₀.gpr .r4 = D) (h5 : s₀.gpr .r5 = BitVec.ofNat 64 len) :
    WP isa (.loop (.block copyBody) (.nonzero .d .r5)) s₀ fun s =>
      (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
      Frame [⟨D, len⟩] s₀.mem s.mem ∧ bytesAt s.mem D len = bytesAt s₀.mem S len :=
  wp_loop_nz (CopyInv S D len s₀) hl0 (fun k hk s h => copy_step hlen hd cr cw hk h)
    (fun s h => ⟨h.cs, h.rd, h.wr, h.sp, h.frame, bytesAt_eq (bytesAt_length _ _ _) fun t ht => by
      rw [h.bytes t ht, bytesAt_getElem]⟩)
    ⟨by rw [h3]; simp, by rw [h4]; simp, by rw [h5]; simp, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩

theorem copy_setup {s : State} {sb db : Reg} {so dO len : Nat} (hsb : sb ∈ preserved)
    (hdb : db ∈ preserved) (hse : so < 32768) (hde : dO < 32768) (hle : len < 32768) :
    WP isa (.block [.addi .r3 sb so, .addi .r4 db dO, .li .r5 len]) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = s.gpr sb + BitVec.ofNat 64 so ∧ s'.gpr .r4 = s.gpr db + BitVec.ofNat 64 dO ∧
      s'.gpr .r5 = BitVec.ofNat 64 len := by
  obtain ⟨m0, m3, -, -, -, -, -⟩ := pres_ne hsb
  obtain ⟨n0, n3, -, -, -, -, -⟩ := pres_ne hdb
  prun [hse, hde, hle, m0, n0, n3, Ne.symm n3]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

theorem copyD_setup {s : State} {sb db : Reg} {so dO n : Nat} (hsb : sb ∈ preserved)
    (hdb : db ∈ preserved) (hse : so < 32768) (hde : dO < 32768) (hn : n < 32768) :
    WP isa (.block [.addi .r3 sb so, .addi .r9 db dO, .li .r5 n]) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = s.gpr sb + BitVec.ofNat 64 so ∧ s'.gpr .r9 = s.gpr db + BitVec.ofNat 64 dO ∧
      s'.gpr .r5 = BitVec.ofNat 64 n := by
  obtain ⟨m0, m3, -, -, -, -, -⟩ := pres_ne hsb
  obtain ⟨n0, n3, -, -, -, -, -⟩ := pres_ne hdb
  obtain n9 : db ≠ .r9 := fun e => by subst e; revert hdb; decide
  prun [hse, hde, hn, m0, n0, n3, n9, Ne.symm n3]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

/-- Bytes written with `writeBytes` read back. -/
private theorem bytesAt_writeBytes_self (m : Mem) (q : Addr) (xs : List Byte) (h : xs.length < 2 ^ 64) :
    bytesAt (writeBytes m q xs) q xs.length = xs := by
  apply List.ext_getElem
  · simp [bytesAt]
  · intro i h₁ h₂
    simp only [bytesAt, List.getElem_map, List.getElem_range, writeBytes, Offset.add_sub_cancel_left,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega_using [h, h₂]), h₂, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- `copyD`: the `len` bytes (a multiple of 8) at `S = sb + so` to `D = db + dO`, apart. -/
theorem copyD_ok {s : State} {sb db : Reg} {so dO len : Nat} {S D : Addr}
    (hsb : sb ∈ preserved) (hdb : db ∈ preserved) (gs : s.gpr sb + BitVec.ofNat 64 so = S)
    (gd : s.gpr db + BitVec.ofNat 64 dO = D) (hse : so < 32768) (hde : dO < 32768)
    (hle : len < 32768) (hl0 : 0 < len) (h8 : len % 8 = 0)
    (cr : Covers [⟨S, len⟩] (s.rd ++ s.wr)) (cw : Covers [⟨D, len⟩] s.wr)
    (hd : (⟨S, len⟩ : Region).Disjoint ⟨D, len⟩) :
    WP isa (copyD sb so db dO len) s fun s' =>
      Kept [⟨D, len⟩] s s' ∧ bytesAt s'.mem D len = bytesAt s.mem S len := by
  obtain e8 : 8 * (len / 8) = len := by omega_using [h8]
  refine WP.seq (WP.mono (copyD_setup hsb hdb hse hde (n := len / 8) (by omega_using [hle]))
    fun s₁ ⟨o₁, g3, g9, g5⟩ => ?_)
  rw [gs] at g3; rw [gd] at g9
  refine WP.mono (Gather.PPC64LE.copyWords_wp s₁ (S := S) (D := D) (k := len / 8)
    ⟨g3, g9, g5, by omega_using [hl0, h8], by omega_using [hle], by rw [e8, o₁.rd, o₁.wr]; exact cr,
      by rw [e8, o₁.wr]; exact cw, by rw [e8]; exact hd⟩) fun s' ⟨hm, _, _, _, kp⟩ => ?_
  rw [e8, o₁.mem] at hm
  have hl : (Spec.Aes.bytesAt s.mem S len).length = len := by simp [Spec.Aes.bytesAt]
  refine ⟨(o₁.kept _).trans ⟨fun r hr => kp.gpr r (by revert hr; revert r; decide), kp.sp, kp.rd, kp.wr, ?_⟩, ?_⟩
  · rw [hm, o₁.mem]
    exact writeBytes_frame _ _ _ (by rw [hl]; exact Region.contains_self _ _)
  · rw [hm]
    have := bytesAt_writeBytes_self s.mem D (Spec.Aes.bytesAt s.mem S len) (by rw [hl]; omega_using [hle])
    rw [hl] at this
    exact this

/-- `copyD`: `len` bytes (a multiple of 8) from offset `so` of buffer `i` (in
`sb`) to offset `dO` of buffer `j` (in `db`). -/
theorem copyL {L : Lay} {s : State} (hL : L.Ok) {sb db : Reg} {so dO len i j : Nat}
    (hsb : sb ∈ preserved) (hdb : db ∈ preserved)
    (gs : s.gpr sb = L.ptr i) (gd : s.gpr db = L.ptr j) (hse : so < 32768) (hde : dO < 32768)
    (hle : len < 32768) (hl0 : 0 < len) (hs : sepB L.sizes (i, so, len) (j, dO, len) = true)
    (ri : L.buf i ∈ s.rd ++ s.wr) (wj : L.buf j ∈ s.wr) (h8 : len % 8 = 0 := by decide) :
    WP isa (copyD sb so db dO len) s fun s' =>
      Kept (L.RL [(j, dO, len)]) s s' ∧ bytesAt s'.mem (L.A j dO) len = bytesAt s.mem (L.A i so) len :=
  copyD_ok hsb hdb (by rw [gs]) (by rw [gd]) hse hde hle hl0 h8 (Lay.covers ri (sepB_bounds hs).2)
    (Lay.covers wj (sepB_bounds (sepB_symm hs)).2) (Lay.disj hL hs)

/-! ## `zeroPoly` -/

private theorem toNat_sub_add4 (x a : Addr) :
    (x - (a + BitVec.ofNat 64 4)).toNat = ((x - a).toNat + (2 ^ 64 - 4)) % 2 ^ 64 := by
  rw [show x - (a + BitVec.ofNat 64 4) = (x - a) + BitVec.ofNat 64 (2 ^ 64 - 4) by bv_omega,
    BitVec.toNat_add, BitVec.toNat_ofNat]

/-- A zero doubleword, written as two zero words. -/
theorem writeW64_zero (m : Mem) (a : Addr) :
    m.writeW a (0 : BitVec 64) = (m.writeW a (0 : BitVec 32)).writeW (a + BitVec.ofNat 64 4) (0 : BitVec 32) := by
  funext x
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq, toNat_sub_add4]
  have ht := (x - a).isLt
  generalize (x - a).toNat = t at *
  by_cases h4 : t < 4
  · simp only [show ¬ (t + (2 ^ 64 - 4)) % 2 ^ 64 < 4 by omega_using [h4], h4, show t < 8 by omega_using [h4],
      ↓reduceIte]
    ext j hj; simp
  · by_cases h8 : t < 8
    · simp only [show (t + (2 ^ 64 - 4)) % 2 ^ 64 = t - 4 by omega_using [ht, h4], show t - 4 < 4 by omega_using [h8],
        h8, ↓reduceIte]
      ext j hj; simp
    · simp only [show ¬ (t + (2 ^ 64 - 4)) % 2 ^ 64 < 4 by omega_using [ht, h8], h4, h8, ↓reduceIte]

/-- The coefficients before `a` zero, and then those before `a + 2`. -/
theorem coeff_zero2 {m m₀ : Mem} {P : Addr} {a : Nat} (ha : a + 2 ≤ 256)
    (h : ∀ t < 256, coeffAt m P t = if t < a then 0 else coeffAt m₀ P t) :
    ∀ t < 256, coeffAt (m.writeW (coeffAddr P a) (0 : BitVec 64)) P t = if t < a + 2 then 0 else coeffAt m₀ P t := by
  rw [writeW64_zero, show coeffAddr P a + BitVec.ofNat 64 4 = coeffAddr P (a + 1) by
    simp only [coeffAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]]
  exact coeff_one (out := fun _ => 0) (by omega_using [ha]) (coeff_one (out := fun _ => 0) (by omega_using [ha]) h rfl) rfl

section
variable {s : State} {x c : BitVec 64}

theorem zeroBody_ok (h3 : s.gpr .r3 = x) (h4 : s.gpr .r4 = 0) (h5 : s.gpr .r5 = c)
    (o0 : InRegions s.wr x 8) (o8 : InRegions s.wr (x + BitVec.ofNat 64 8) 8)
    (o16 : InRegions s.wr (x + BitVec.ofNat 64 16) 8) (o24 : InRegions s.wr (x + BitVec.ofNat 64 24) 8) :
    WP isa (.block zeroBody) s fun s' =>
      s'.gpr .r3 = x + BitVec.ofNat 64 32 ∧ s'.gpr .r4 = 0 ∧ s'.gpr .r5 = c - BitVec.ofNat 64 1 ∧
      s'.mem = (((s.mem.writeW x (0 : BitVec 64)).writeW (x + BitVec.ofNat 64 8) (0 : BitVec 64)).writeW
        (x + BitVec.ofNat 64 16) (0 : BitVec 64)).writeW (x + BitVec.ofNat 64 24) (0 : BitVec 64) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  have z : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x
  prun [zeroBody, exec_store_d, h3, h4, h5, z, o0, o8, o16, o24]
  and_intros <;> first | exact trivial | rfl | pres_tac

end

/-- After zeroing `8 i` coefficients of the polynomial at `P`. -/
structure ZeroInv (P : Addr) (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = P + BitVec.ofNat 64 (32 * i)
  r4 : s.gpr .r4 = 0
  r5 : s.gpr .r5 = BitVec.ofNat 64 (32 - i)
  cs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [polyRegion P] s₀.mem s.mem
  zero : ∀ t < 256, coeffAt s.mem P t = if t < 8 * i then 0 else coeffAt s₀.mem P t

theorem zero_step {P : Addr} {s₀ : State} (cw : Covers [polyRegion P] s₀.wr) {i : Nat} (hi : i < 32) {s : State}
    (h : ZeroInv P s₀ i s) :
    WP isa (.block zeroBody) s fun s' => ZeroInv P s₀ (i + 1) s' ∧ (s'.gpr .r5 != 0) = decide (i + 1 ≠ 32) := by
  have ad : ∀ o, P + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * o) = coeffAddr P (8 * i + 2 * o) := fun o => by
    simp only [coeffAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega_using []
  have cP : ∀ o < 4, (polyRegion P).Contains (coeffAddr P (8 * i + 2 * o)) 8 := fun o ho =>
    Offset.contains_base _ (by omega_using [hi, ho]) (by omega_using [hi, ho])
  have ow : ∀ o < 4, InRegions s.wr (P + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * o)) 8 := fun o ho => by
    rw [ad, h.wr]; exact cw _ _ ⟨_, List.mem_singleton_self _, cP o ho⟩
  have a0 : P + BitVec.ofNat 64 (32 * i) = coeffAddr P (8 * i) := by simpa using ad 0
  refine WP.mono (zeroBody_ok h.r3 h.r4 h.r5 (by simpa using ow 0 (by decide)) (ow 1 (by decide))
    (ow 2 (by decide)) (ow 3 (by decide)))
    fun s' ⟨r3, r4, r5, m, rd, wr, sp, cs⟩ => ⟨⟨?_, r4, ?_, fun r hr => (cs r hr).trans (h.cs r hr),
      rd.trans h.rd, wr.trans h.wr, sp.trans h.sp, ?_, ?_⟩, ?_⟩
  · rw [r3]; exact ptr_succ _ 32 i
  · rw [r5]; exact count_sub hi
  · rw [m, ad 1, ad 2, ad 3, a0]
    exact (((h.frame.writeW (List.mem_singleton_self _) _ (by simpa using cP 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (cP 1 (by decide))).writeW (List.mem_singleton_self _) _ (cP 2 (by decide))).writeW
      (List.mem_singleton_self _) _ (cP 3 (by decide))
  · rw [m, ad 1, ad 2, ad 3, a0]
    have := coeff_zero2 (a := 8 * i + 2 * 3) (by omega_using [hi]) <| coeff_zero2 (a := 8 * i + 2 * 2) (by omega_using [hi]) <|
      coeff_zero2 (a := 8 * i + 2 * 1) (by omega_using [hi]) <| coeff_zero2 (a := 8 * i) (by omega_using [hi]) h.zero
    rwa [show 8 * i + 2 * 3 + 2 = 8 * (i + 1) by omega_using [], show 8 * i + 2 = 8 * i + 2 * 1 by omega_using [],
      show 8 * i + 2 * 1 + 2 = 8 * i + 2 * 2 by omega_using [], show 8 * i + 2 * 2 + 2 = 8 * i + 2 * 3 by omega_using []] at this
  · rw [r5, count_sub hi]; exact count_nz hi (by decide)

theorem zeroPoly_ok {L : Lay} {s : State} (hc : Ctx L s) {off : Nat} (hoff : off + 1024 ≤ 32768) :
    WP isa (zeroPoly off) s fun s' => Kept (L.RL [(0, off, 1024)]) s s' ∧ PolyIs s'.mem (L.A 0 off) zero := by
  have hfin : ∀ s', ZeroInv (L.A 0 off) s 32 s' →
      Kept (L.RL [(0, off, 1024)]) s s' ∧ PolyIs s'.mem (L.A 0 off) zero := fun s' h => by
    refine ⟨⟨h.cs, h.sp, h.rd, h.wr, h.frame⟩, ?_⟩
    refine polyIs_of_coeffAt fun t ht => ?_
    rw [h.zero t (by rw [VG.Proof.MlKem.n_eq] at ht; exact ht),
      ite_eq_left (by rw [VG.Proof.MlKem.n_eq] at ht; exact ht), zero,
      getElem!_pos (Vector.replicate n (0 : Zq)) t ht, Vector.getElem_replicate]
    rfl
  have ho : off < 32768 := by omega_using [hoff]
  have e31 := hc.r31
  refine WP.seq ?_
  prun [ho, e31]
  refine wp_loop_nz (ZeroInv (L.A 0 off) s) (N := 32) (by decide)
    (fun k hk s h => zero_step (hc.cs hoff) hk h) hfin ?_
  refine ⟨by simp [State.write], rfl, rfl, by pres_tac, rfl, rfl, rfl, Frame.refl _ _, fun t _ => rfl⟩

end VG.Proof.MlKem.PPC64LE
