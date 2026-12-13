module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.HambPlanes
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Mont.X86_64.Blocks
import VerifiedGarbage.Proof.Framework.BitByte
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

-- separate module: it needs none of the comb's proofs, so it builds next to them

/-!
# Short Weierstrass curves on x86-64: the planes of bits

`bitsPl s N src dst` writes the low `N` bits of the number at `src`, one byte each, as `s`
planes of `M = N / s` bytes at `dst` (`bitsPl_ok`): byte `M r + m` is bit `s m + r`, so byte
`q` is bit `q` of `planes` (`Proof/Weierstrass/HambPlanes.lean`). A loop over the number's
bytes (`bitsPlLoop_ok`), each giving eight bytes of the planes (`bitsBodyP_ok`), as `bits`
(`Proof/Weierstrass/X86_64/Bits.lean`) but at `plPos`: bit `t` to byte `t / s` of plane
`t mod s`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

/-- Where `bitsPl s N` puts bit `t` of the number: byte `t / s` of plane `t mod s`. -/
def plPos (s N t : Nat) : Nat := N / s * (t % s) + t / s

/-- `bitsPl`'s step for bit `j` of `rax` (a byte). -/
def bitJP (s N dst j : Nat) : List Instr :=
  ([.mov .rdx (.reg .rax)] : List Instr) ++ ((if j = 0 then [] else [.shift .shr .rdx j]) : List Instr) ++
    ([.alu .and .rdx (.imm 1), .store8 (bitPl s N dst j) .rdx] : List Instr)

/-- The body of `bitsPl`'s loop. -/
def bitsBodyP (s N src dst : Nat) : List Instr :=
  ([.movzx8 .rax (tbl src)] : List Instr) ++ ((List.range 8).flatMap (bitJP s N dst) : List Instr) ++
    ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 (N / 8)))] : List Instr)

theorem bitsPl_eq (s N src dst : Nat) :
    bitsPl s N src dst =
      .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block (bitsBodyP s N src dst)) .ne) :=
  rfl

/-- Bit `j` of byte `i` goes to byte `(8 / s) i + j / s` of plane `j mod s`, for `s ∣ 8`. -/
theorem plPos_byte {s a N : Nat} (hsa : s * a = 8) (i j : Nat) :
    plPos s N (8 * i + j) = N / s * (j % s) + j / s + 8 / s * i := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; simp at hsa
  have h8 : 8 / s = a := by rw [← hsa, Nat.mul_div_cancel_left _ hs]
  rw [plPos, h8, ← hsa, Nat.mul_assoc, Nat.mul_add_mod, Nat.mul_add_div hs]
  omega_arith

/-- Two bits below `N = s M` go to the same byte only if they are the same. -/
theorem plPos_inj {s M t t' : Nat} (ht : t < s * M) (ht' : t' < s * M)
    (h : plPos s (s * M) t = plPos s (s * M) t') : t = t' := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at ht
  have hM : s * M / s = M := Nat.mul_div_cancel_left _ hs
  have q1 : t / s < M := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact ht)
  have q2 : t' / s < M := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact ht')
  simp only [plPos, hM] at h
  have e1 := congrArg (· % M) h
  have e2 := congrArg (· / M) h
  have hM0 : 0 < M := by omega_arith
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt q1, Nat.mod_eq_of_lt q2] at e1
  simp only [Nat.mul_add_div hM0, Nat.div_eq_of_lt q1, Nat.div_eq_of_lt q2, Nat.add_zero] at e2
  rw [← Nat.div_add_mod t s, ← Nat.div_add_mod t' s, e1, e2]

/-- Bits below `N = s M` go below `N`. -/
theorem plPos_lt {s M t : Nat} (ht : t < s * M) : plPos s (s * M) t < s * M := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at ht
  have q1 : t / s < M := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact ht)
  have q2 : t % s + 1 ≤ s := Nat.mod_lt _ hs
  have := Nat.mul_le_mul_left M q2
  rw [plPos, Nat.mul_div_cancel_left _ hs, Nat.mul_comm s M]
  rw [Nat.mul_succ] at this; omega_arith

theorem ea_bitPl (st : State) (s N dst j : Nat) :
    st.ea (bitPl s N dst j) =
      st.gpr .rdi + st.gpr .rbx * BitVec.ofNat 64 (8 / s) + BitVec.ofNat 64 (dst + N / s * (j % s) + j / s) := by
  simp only [State.ea, bitPl, BitVec.ofInt_natCast]

theorem addr_bitPl (base : Addr) (i : Nat) {s a N dst j : Nat} (hsa : s * a = 8) :
    base + BitVec.ofNat 64 i * BitVec.ofNat 64 (8 / s) + BitVec.ofNat 64 (dst + N / s * (j % s) + j / s) =
      off base (dst + plPos s N (8 * i + j)) := by
  rw [← BitVec.ofNat_mul, BitVec.add_assoc, BitVec.ofNat_add_ofNat, plPos_byte hsa]
  exact congrArg (fun k => base + BitVec.ofNat 64 k) (by rw [Nat.mul_comm i]; omega_arith)

theorem bitJP_ok {st : State} {base : Addr} {size : Nat} (hs : Scr st base size) {i : Nat}
    (ht : st.gpr .rbx = BitVec.ofNat 64 i) {b : BitVec 8} (ha : st.gpr .rax = b.setWidth 64)
    {s a N dst j : Nat} (hsa : s * a = 8) (hj : j < 8) (hd : dst + plPos s N (8 * i + j) + 1 ≤ size) :
    WP isa (.block (bitJP s N dst j)) st fun st' => KeepRegs [.rdx] st st' ∧
      st'.mem = st.mem.writeW (off base (dst + plPos s N (8 * i + j))) (if b.getLsbD j then 1 else 0 : BitVec 8) := by
  have w : InRegions st.wr (off base (dst + plPos s N (8 * i + j))) 1 :=
    ⟨_, hs.wr, hs.contains (n := 1) hd (by decide)⟩
  apply WP.of_runBlock
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [bitJP, ite_true, List.nil_append, List.cons_append, runBlock_cons, runStep_some,
      runBlock_nil, exec, readSrc, execAlu, State.store8, ea_bitPl, hs.rdi, ht, addr_bitPl base i hsa,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.rd_setReg, RegUpd.rd_arithFlags, RegUpd.wr_setReg,
      RegUpd.wr_arithFlags, RegUpd.mem_setReg, RegUpd.mem_arithFlags, w, ite_false, reduceCtorEq,
      Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', ha, bit_byte0]
    refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  · simp only [bitJP, show ¬j = 0 by omega_arith, ite_false, List.nil_append, List.cons_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execShift, State.store8,
      ea_bitPl, hs.rdi, ht, addr_bitPl base i hsa, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags,
      RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags, RegUpd.wr_setReg,
      RegUpd.wr_setFlags, RegUpd.wr_arithFlags, RegUpd.mem_setReg, RegUpd.mem_setFlags,
      RegUpd.mem_arithFlags, w, show 1 ≤ j ∧ j ≤ 63 from ⟨hj0, by omega_arith⟩, ite_true, reduceCtorEq,
      Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', ha, bit_byte b j hj, and_self]
    refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr, ite_false]

/-- The first `k` bits of `rax` (a byte), to the planes. -/
theorem bitJsP_ok {st : State} {base : Addr} {size : Nat} (hs : Scr st base size) {i : Nat}
    (ht : st.gpr .rbx = BitVec.ofNat 64 i) {b : BitVec 8} (ha : st.gpr .rax = b.setWidth 64)
    {s a M dst : Nat} (hsa : s * a = 8) (hi : 8 * i + 8 ≤ s * M) (hd : dst + s * M ≤ size) : ∀ k ≤ 8,
    WP isa (.block ((List.range k).flatMap (bitJP s (s * M) dst))) st fun st' => KeepRegs [.rdx] st st' ∧
      (∀ j < k, st'.mem (off base (dst + plPos s (s * M) (8 * i + j))) = if b.getLsbD j then 1 else 0) ∧
      (∀ x, (∀ j < k, ofs base x ≠ dst + plPos s (s * M) (8 * i + j)) → st'.mem x = st.mem x)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (bitJsP_ok hs ht ha hsa hi hd k (by omega_arith)) fun s₁ ⟨k₁, e₁, O₁⟩ => ?_
    have hp := plPos_lt (s := s) (M := M) (t := 8 * i + k) (by omega_arith)
    refine WP.mono (bitJP_ok (hs.of_keepRegs k₁ (by decide)) (i := i) (by rw [k₁.gpr _ (by decide), ht])
      (b := b) (by rw [k₁.gpr _ (by decide), ha]) (N := s * M) (dst := dst) (j := k) hsa (by omega_arith)
      (by omega_arith)) fun s₂ ⟨k₂, m₂⟩ => ?_
    refine ⟨k₁.trans k₂, fun j hj => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_ge j k with h | h
      · have hpj := plPos_lt (s := s) (M := M) (t := 8 * i + j) (by omega_arith)
        have hne : plPos s (s * M) (8 * i + j) ≠ plPos s (s * M) (8 * i + k) := fun e =>
          absurd (plPos_inj (by omega_arith) (by omega_arith) e) (by omega_arith)
        have O₂ : Outside base (dst + plPos s (s * M) (8 * i + k)) 1 s₁.mem s₂.mem := by
          rw [m₂]; exact writeW8_outside _ _ _ (by omega_arith)
        rw [O₂ _ (by rw [ofs_off0 base (d := dst + plPos s (s * M) (8 * i + j)) (by omega_arith)]; omega_arith),
          e₁ j h]
      · obtain rfl : j = k := by omega_arith
        rw [m₂, writeW8_self]
    · have O₂ : Outside base (dst + plPos s (s * M) (8 * i + k)) 1 s₁.mem s₂.mem := by
        rw [m₂]; exact writeW8_outside _ _ _ (by omega_arith)
      have := hx k (by omega_arith)
      rw [O₂ x (by omega_arith), O₁ x fun j hj => hx j (by omega_arith)]

/-- One byte of the number at `src`: its bits to the planes at `dst`. -/
theorem bitsBodyP_ok {st : State} {base : Addr} {size : Nat} (hs : Scr st base size) {s a M src dst i : Nat}
    (hsa : s * a = 8) (ht : st.gpr .rbx = BitVec.ofNat 64 i) (hi : 8 * i + 8 ≤ s * M) (hN : s * M / 8 < 2 ^ 31)
    (hsrc : src + i + 1 ≤ size) (hd : dst + s * M ≤ size) :
    WP isa (.block (bitsBodyP s (s * M) src dst)) st fun st' =>
      st'.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ st'.zf = some (decide (i + 1 = s * M / 8)) ∧
      KeepRegs [.rax, .rdx, .rbx] st st' ∧
      (∀ j < 8, st'.mem (off base (dst + plPos s (s * M) (8 * i + j))) =
        if (st.mem (off base (src + i))).getLsbD j then 1 else 0) ∧
      (∀ x, (∀ j < 8, ofs base x ≠ dst + plPos s (s * M) (8 * i + j)) → st'.mem x = st.mem x) := by
  have hr : InRegions (st.rd ++ st.wr) (off base (src + i)) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, hs.contains (n := 1) hsrc (by decide)⟩
  rw [bitsBodyP, List.append_assoc, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.movzx8 .rax (tbl src)]) st (fun s₁ =>
      s₁.gpr .rax = (st.mem (off base (src + i))).setWidth 64 ∧ Keeps [.rax] st s₁) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, ea_tbl hs.rdi ht, State.load8, hr,
      ite_true, Option.map_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨a₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bitJsP_ok hs₁ (by rw [k₁.1 _ (by decide), ht]) a₁ hsa hi hd 8 (Nat.le_refl _))
    fun s₂ ⟨k₂, e₂, O₂⟩ => ?_
  have hb₂ : s₂.gpr .rbx = BitVec.ofNat 64 i := by rw [k₂.gpr _ (by decide), k₁.1 _ (by decide), ht]
  have hi8 : i + 1 ≤ s * M / 8 := by omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hb₂, inc_eq,
    ite_true, RegUpd.zf_arithFlags,
    RegUpd.mem_arithFlags, RegUpd.mem_setReg, cmp_eq hi8 hN]
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, ?_, ?_⟩, fun j hj => ?_, fun x hx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_eq_right hr.2.2, k₂.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.1),
      k₁.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.1)]
  · rw [RegUpd.rd_arithFlags, RegUpd.rd_setReg, RegUpd.rd_arithFlags, k₂.rd, k₁.2.2.1]
  · rw [RegUpd.wr_arithFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags, k₂.wr, k₁.2.2.2]
  · exact e₂ j hj
  · rw [O₂ x hx, k₁.2.1]

/-- `bitsPl`'s loop invariant, after `i` bytes. -/
structure BInvP (base : Addr) (size s M src dst : Nat) (s₀ st : State) (i : Nat) : Prop where
  scr : Scr st base size
  rbx : st.gpr .rbx = BitVec.ofNat 64 i
  keep : KeepRegs [.rax, .rdx, .rbx] s₀ st
  mem : Outside base dst (s * M) s₀.mem st.mem
  bits : ∀ t < 8 * i, st.mem (off base (dst + plPos s (s * M) t)) =
    if (s₀.mem (off base (src + t / 8))).getLsbD (t % 8) then 1 else 0

theorem bitsPlLoop_ok {s₀ : State} {base : Addr} {size s a M src dst : Nat} (hsa : s * a = 8)
    (h8 : 8 ∣ s * M) (hN : s * M < 2 ^ 31)
    (hsrc : src + s * M / 8 ≤ size) (hdst : dst + s * M ≤ size)
    (hsep : src + s * M / 8 ≤ dst ∨ dst + s * M ≤ src) :
    ∀ i, ∀ st, i < s * M / 8 → BInvP base size s M src dst s₀ st i →
      WP isa (.loop (.block (bitsBodyP s (s * M) src dst)) .ne) st fun st' =>
        BInvP base size s M src dst s₀ st' (s * M / 8) := by
  intro i st hi hb
  refine WP.loop (M := isa) (body := .block (bitsBodyP s (s * M) src dst)) (c := .ne)
    (Q := fun st' => BInvP base size s M src dst s₀ st' (s * M / 8))
    (fun m (st : State) => ∃ i, m = s * M / 8 - i ∧ i < s * M / 8 ∧ BInvP base size s M src dst s₀ st i) ?_
    (s * M / 8 - i) st ⟨i, rfl, hi, hb⟩
  rintro m st ⟨i, rfl, hi, hb⟩
  have hnw := hb.scr.nowrap
  obtain ⟨q, hq⟩ := h8
  have hiq : 8 * i + 8 ≤ s * M := by rw [hq] at hi ⊢; omega_arith
  refine WP.mono (bitsBodyP_ok hb.scr hsa hb.rbx hiq (by omega_arith) (by omega_arith) hdst)
    fun st' ⟨b', z', k', bits', O'⟩ => ?_
  have hbyte : st.mem (off base (src + i)) = s₀.mem (off base (src + i)) :=
    hb.mem _ (by rw [ofs_off0 base (d := src + i) (by omega_arith)]; omega_arith)
  have hout : ∀ x, (ofs base x < dst ∨ dst + s * M ≤ ofs base x) →
      ∀ j < 8, ofs base x ≠ dst + plPos s (s * M) (8 * i + j) := fun x hx j hj => by
    have := plPos_lt (s := s) (M := M) (t := 8 * i + j) (by omega_arith); omega_arith
  have inv : BInvP base size s M src dst s₀ st' (i + 1) := by
    refine ⟨hb.scr.of_keepRegs k' (by decide), b', hb.keep.trans k',
      fun x hx => by rw [O' x (hout x hx), hb.mem x hx], fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (8 * i) with h | h
    · have hpt := plPos_lt (s := s) (M := M) (t := t) (by omega_arith)
      rw [O' _ fun j hj => by
          rw [ofs_off0 base (d := dst + plPos s (s * M) t) (by omega_arith)]
          intro e
          exact absurd (plPos_inj (by omega_arith) (by omega_arith) (Nat.add_left_cancel e)) (by omega_arith),
        hb.bits t h]
    · have e := bits' (t - 8 * i) (by omega_arith)
      rw [show 8 * i + (t - 8 * i) = t by omega_arith, hbyte] at e
      rw [e, show t / 8 = i by omega_arith, show t % 8 = t - 8 * i by omega_arith]
  simp only [eval, z', Option.map_some]
  rcases Nat.lt_or_ge (i + 1) (s * M / 8) with h | h
  · exact .inr ⟨by simp only [decide_eq_false (by omega_arith : ¬i + 1 = s * M / 8), Bool.not_false],
      s * M / 8 - (i + 1), by omega_arith, i + 1, rfl, h, inv⟩
  · have h' : i + 1 = s * M / 8 := by omega_arith
    exact .inl ⟨by simp only [h', decide_true, Bool.not_true], h' ▸ inv⟩

/-- `bitsPl s (s M) src dst`: byte `M r + m` at `dst` (`r < s`, `m < M`) is bit `s m + r` of the
`n`-word number at `src`, so byte `q` is bit `q` of its planes (`planes`). -/
theorem bitsPl_ok {st : State} {base : Addr} {size : Nat} (hs : Scr st base size) {s a M n src dst : Nat}
    (hsa : s * a = 8) (h8 : 8 ∣ s * M) (hM : 0 < M) (hn : s * M ≤ 64 * n) (hN : s * M < 2 ^ 31)
    (hsrc : src + s * M / 8 ≤ size) (hdst : dst + s * M ≤ size)
    (hsep : src + s * M / 8 ≤ dst ∨ dst + s * M ≤ src) :
    WP isa (bitsPl s (s * M) src dst) st fun st' =>
      (∀ q < s * M, st'.mem (off base (dst + q)) =
        if (planes (wordsVal st.mem base src n) s M).testBit q then 1 else 0) ∧
      KeepRegs [.rax, .rdx, .rbx] st st' ∧ Outside base dst (s * M) st.mem st'.mem := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at hsa
  rw [bitsPl_eq]
  refine WP.seq (WP.mono (show WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) st (fun s' =>
      BInvP base size s M src dst st s' 0) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self,
      Option.some.injEq, exists_eq_left']
    refine ⟨⟨hs.rdi, hs.wr, hs.nowrap⟩, rfl, ⟨fun r hr => ?_, rfl, rfl⟩, Outside.refl _ _ _ _,
      fun t ht => absurd ht (by omega_arith)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.2.2, ite_false]) fun s₁ h₁ => ?_)
  obtain ⟨q8, hq8⟩ := h8
  have hpos : 0 < s * M := Nat.mul_pos hs0 hM
  refine WP.mono (bitsPlLoop_ok hsa ⟨q8, hq8⟩ hN hsrc hdst hsep 0 s₁ (by omega_arith) h₁)
    fun s₂ h₂ => ⟨fun q hq => ?_, h₂.keep, h₂.mem⟩
  -- byte `q` is bit `t = s m + r` of the number, `q = M r + m`
  have hr : q / M < s := (Nat.div_lt_iff_lt_mul hM).mpr hq
  have hm : q % M < M := Nat.mod_lt _ hM
  have hqe : q = M * (q / M) + q % M := (Nat.div_add_mod q M).symm
  have ht : s * (q % M) + q / M < s * M := by
    have := Nat.mul_le_mul_left s (show q % M + 1 ≤ M from hm); rw [Nat.mul_succ] at this; omega_arith
  have hpos : plPos s (s * M) (s * (q % M) + q / M) = q := by
    rw [plPos, Nat.mul_div_cancel_left _ hs0, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
      Nat.mul_add_div hs0, Nat.div_eq_of_lt hr, Nat.add_zero]
    exact hqe.symm
  have e := h₂.bits (s * (q % M) + q / M) (by omega_arith)
  rw [hpos] at e
  rw [e, hqe, planes_bit hr hm, ← hqe,
    testBit_byte st.mem base (a := src) (n := n) (i := (s * (q % M) + q / M) / 8) (by omega_arith)
      (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

end VG.Proof.Weierstrass.X86_64
