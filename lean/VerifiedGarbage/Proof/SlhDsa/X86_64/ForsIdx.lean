module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith

/-!
# SLH-DSA on x86-64: FORS's indices

`Fors.index`, a pass of the loop of `Fors.indices`: index `t` of
`base_2b(md, a, k)` from three bytes of `md` (`index_ok`), and the loop and
the block after it (`indices_ok`), which `forsSign` and `forsPk` both run.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Fors

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Fors
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_movzx8 wp_xori wp_addi wp_store wp_mov32i ea_at)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `and r64, imm32`. -/
private theorem wp_andI {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d &&& v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q :=
  Proof.Sha3.X86_64.WP.cons rfl (k _ (Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))

/-- `or r64, r64`. -/
private theorem wp_orR {d r : Reg} (k : ∀ s', Upd s s' d (s.gpr d ||| s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .or d (.reg r) :: is)) s Q :=
  Proof.Sha3.X86_64.WP.cons rfl (k _ (Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))

end

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a < 31) :
    ((((x₀.setWidth 64 <<< 16) ||| (x₁.setWidth 64 <<< 8)) ||| x₂.setWidth 64) >>> sh) &&&
        (BitVec.ofNat 32 (2 ^ a - 1)).signExtend 64 =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a - 1 < 2 ^ 31 := by have := Nat.pow_lt_pow_right (show 1 < 2 by decide) ha; omega_using [this]
  rw [Levels.sx_ofNat hm]
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega_using []
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₀]
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₁]
  have hlt : x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat < 2 ^ 64 := by omega_using [h₀, h₁, h₂]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega_using [h₀]), Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega_using [h₁]),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega_using [h₂]), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega_using [hm]), Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      have : 2 ^ a < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) ha
      omega_using [this])]

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- The shift count `index` computes from `t·a = x`: `(x mod 8) ⊕ 7 + (17 - a)`. -/
theorem count_val (x : Nat) {a : Nat} (ha : a ≤ 14) (hx : x < 2 ^ 63) :
    ((((BitVec.ofNat 64 x &&& (BitVec.ofNat 32 7).signExtend 64) ^^^ (BitVec.ofNat 32 7).signExtend 64) +
      (BitVec.ofNat 32 (17 - a)).signExtend 64).toNat % 64) = 24 - x % 8 - a := by
  rw [Levels.sx_ofNat (by decide), Levels.sx_ofNat (by omega)]
  have hx8 := Nat.mod_lt x (show 0 < 8 by decide)
  have hxor : ∀ n < 8, n ^^^ 7 = 7 - n := by decide
  have h7 : (BitVec.ofNat 64 x &&& BitVec.ofNat 64 7) ^^^ BitVec.ofNat 64 7 = BitVec.ofNat 64 (7 - x % 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 3 - 1 : Nat) = 7 from rfl, hxor _ hx8,
      Nat.mod_eq_of_lt (show 7 - x % 8 < 2 ^ 64 by omega)]
  rw [h7, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `[rbp + rdx + j]`, with `rbp` the digest and `rdx` a byte offset in it. -/
theorem ea_mdByte (w : State) {S : Addr} {o : Nat} (hbp : w.gpr .rbp = at' S Layout.oDigest)
    (hdx : w.gpr .rdx = BitVec.ofNat 64 o) (j : Nat) :
    w.ea (mdByte j) = at' S (Layout.oDigest + o + j) := by
  simp only [State.ea, mdByte, hbp, hdx, BitVec.mul_one, Proof.Sha3.X86_64.ofInt_natCast]
  rw [Levels.add_add, Levels.add_add, Nat.add_assoc]

/-- `[rbx + 8 r8 + oFidx]`, index `t`. -/
theorem ea_fidxR8 (w : State) {S : Addr} {t : Nat} (hbx : w.gpr .rbx = S) (h8 : w.gpr .r8 = BitVec.ofNat 64 t) :
    w.ea (fidxR .r8) = at' S (Layout.oFidx + 8 * t) := by
  simp only [State.ea, fidxR, hbx, h8, Proof.Sha3.X86_64.ofInt_natCast]
  rw [BitVec.ofNat_mul_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega

/-- A pass of the loop: index `t` to `oFidx + 8t`, then `t + 1` (`r8`) and
`(t + 1)·a` (`rsi`), with ZF set if `t + 1 = k`. -/
theorem index_ok {S : Addr} {a k t : Nat} {v : State} (ha : a ≤ 14) (hk : k < 2 ^ 31)
    (ht : t * a / 8 + 3 ≤ 64) (htk : t < 40)
    (hbx : v.gpr .rbx = S) (hbp : v.gpr .rbp = at' S Layout.oDigest) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ v.wr)
    (h8 : v.gpr .r8 = BitVec.ofNat 64 t) (hsi : v.gpr .rsi = BitVec.ofNat 64 (t * a)) :
    WP isa (.block (index a k)) v fun v' =>
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 → v'.gpr g = v.gpr g) ∧
      v'.gpr .r8 = BitVec.ofNat 64 (t + 1) ∧ v'.gpr .rsi = BitVec.ofNat 64 ((t + 1) * a) ∧
      v'.rd = v.rd ∧ v'.wr = v.wr ∧
      v'.mem = v.mem.writeW (at' S (Layout.oFidx + 8 * t)) (BitVec.ofNat 64 (ixv v.mem S a t)) ∧
      v'.zf = some (decide (t + 1 = k)) := by
  have eD : Layout.oDigest = 30304 := rfl
  have eF : Layout.oFidx = 31328 := rfl
  have hta : t * a ≤ 40 * 14 := Nat.mul_le_mul (by omega) ha
  have hin : ∀ (w : State), w.rd = v.rd → w.wr = v.wr → ∀ j, j < 3 →
      InRegions (w.rd ++ w.wr) (at' S (Layout.oDigest + t * a / 8 + j)) 1 := fun w hr hw' j hj => by
    rw [hr, hw']; exact Levels.in_scr' hw (by rw [eD]; omega)
  simp only [index]
  -- the byte offset
  refine wp_mov fun v₁ e₁ => Levels.wp_shr (by decide) (by decide) fun v₂ e₂ => ?_
  have hdx : v₂.gpr .rdx = BitVec.ofNat 64 (t * a / 8) := by
    rw [e₂.gpr, e₁.gpr, hsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have bp₂ : v₂.gpr .rbp = at' S Layout.oDigest := by rw [e₂.other _ (by decide), e₁.other _ (by decide), hbp]
  -- the three bytes
  refine wp_movzx8 (ea_mdByte v₂ bp₂ hdx 0) (hin v₂ (by rw [e₂.rd, e₁.rd]) (by rw [e₂.wr, e₁.wr]) 0 (by decide))
    fun v₃ e₃ => Levels.wp_shl (by decide) (by decide) fun v₄ e₄ => ?_
  have dx₄ : v₄.gpr .rdx = BitVec.ofNat 64 (t * a / 8) := by rw [e₄.other _ (by decide), e₃.other _ (by decide), hdx]
  have bp₄ : v₄.gpr .rbp = at' S Layout.oDigest := by rw [e₄.other _ (by decide), e₃.other _ (by decide), bp₂]
  refine wp_movzx8 (ea_mdByte v₄ bp₄ dx₄ 1)
    (hin v₄ (by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd]) (by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]) 1 (by decide))
    fun v₅ e₅ => Levels.wp_shl (by decide) (by decide) fun v₆ e₆ => wp_orR fun v₇ e₇ => ?_
  have dx₇ : v₇.gpr .rdx = BitVec.ofNat 64 (t * a / 8) := by
    rw [e₇.other _ (by decide), e₆.other _ (by decide), e₅.other _ (by decide), dx₄]
  have bp₇ : v₇.gpr .rbp = at' S Layout.oDigest := by
    rw [e₇.other _ (by decide), e₆.other _ (by decide), e₅.other _ (by decide), bp₄]
  refine wp_movzx8 (ea_mdByte v₇ bp₇ dx₇ 2)
    (hin v₇ (by rw [e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd])
      (by rw [e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr]) 2 (by decide))
    fun v₈ e₈ => wp_orR fun v₉ e₉ => ?_
  -- the shift count
  refine wp_mov fun v₁₀ e₁₀ => wp_andI fun v₁₁ e₁₁ => wp_xori fun v₁₂ e₁₂ => wp_addi fun v₁₃ e₁₃ => ?_
  have si₉ : v₉.gpr .rsi = BitVec.ofNat 64 (t * a) := by
    rw [e₉.other _ (by decide), e₈.other _ (by decide), e₇.other _ (by decide), e₆.other _ (by decide),
      e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
      e₁.other _ (by decide), hsi]
  have hcx : (v₁₃.gpr .rcx).toNat % 64 = 24 - t * a % 8 - a := by
    rw [e₁₃.gpr, e₁₂.gpr, e₁₁.gpr, e₁₀.gpr, si₉]; exact count_val _ ha (by omega)
  refine Levels.wp_shrcl fun v₁₄ e₁₄ => wp_andI fun v₁₅ e₁₅ => ?_
  have hm : v₈.mem = v.mem := by
    rw [e₈.mem, e₇.mem, e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have b₀ : v₄.gpr .rax = (v.mem (at' S (Layout.oDigest + t * a / 8 + 0))).setWidth 64 <<< 16 := by
    rw [e₄.gpr, e₃.gpr, e₂.mem, e₁.mem]
  have b₁ : v₇.gpr .rax = (v.mem (at' S (Layout.oDigest + t * a / 8 + 0))).setWidth 64 <<< 16 |||
      (v.mem (at' S (Layout.oDigest + t * a / 8 + 1))).setWidth 64 <<< 8 := by
    rw [e₇.gpr, e₆.other _ (by decide), e₅.other _ (by decide), b₀, e₆.gpr, e₅.gpr, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have b₂ : v₉.gpr .rax = (v.mem (at' S (Layout.oDigest + t * a / 8 + 0))).setWidth 64 <<< 16 |||
      (v.mem (at' S (Layout.oDigest + t * a / 8 + 1))).setWidth 64 <<< 8 |||
      (v.mem (at' S (Layout.oDigest + t * a / 8 + 2))).setWidth 64 := by
    rw [e₉.gpr, e₈.other _ (by decide), b₁, e₈.gpr, e₇.mem, e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have hax : v₁₅.gpr .rax = BitVec.ofNat 64 (ixv v.mem S a t) := by
    rw [e₁₅.gpr, e₁₄.gpr, hcx, e₁₃.other _ (by decide), e₁₂.other _ (by decide), e₁₁.other _ (by decide),
      e₁₀.other _ (by decide), b₂, idx_val _ _ _ (by omega), Nat.add_zero]
  -- the store
  have G : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 → v₁₅.gpr g = v.gpr g :=
    fun g h1 h2 h3 h4 h5 => by
      rw [e₁₅.other _ h1, e₁₄.other _ h1, e₁₃.other _ h2, e₁₂.other _ h2, e₁₁.other _ h2, e₁₀.other _ h2,
        e₉.other _ h1, e₈.other _ h2, e₇.other _ h1, e₆.other _ h2, e₅.other _ h2, e₄.other _ h1, e₃.other _ h1,
        e₂.other _ h3, e₁.other _ h3]
  have r8₁₅ : v₁₅.gpr .r8 = BitVec.ofNat 64 t := by
    rw [e₁₅.other _ (by decide), e₁₄.other _ (by decide), e₁₃.other _ (by decide), e₁₂.other _ (by decide),
      e₁₁.other _ (by decide), e₁₀.other _ (by decide), e₉.other _ (by decide), e₈.other _ (by decide),
      e₇.other _ (by decide), e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide),
      e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide), h8]
  have si₁₅ : v₁₅.gpr .rsi = BitVec.ofNat 64 (t * a) := by
    rw [e₁₅.other _ (by decide), e₁₄.other _ (by decide), e₁₃.other _ (by decide), e₁₂.other _ (by decide),
      e₁₁.other _ (by decide), e₁₀.other _ (by decide), si₉]
  have rd₁₅ : v₁₅.rd = v.rd := by
    rw [e₁₅.rd, e₁₄.rd, e₁₃.rd, e₁₂.rd, e₁₁.rd, e₁₀.rd, e₉.rd, e₈.rd, e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd]
  have wr₁₅ : v₁₅.wr = v.wr := by
    rw [e₁₅.wr, e₁₄.wr, e₁₃.wr, e₁₂.wr, e₁₁.wr, e₁₀.wr, e₉.wr, e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr]
  have m₁₅ : v₁₅.mem = v.mem := by
    rw [e₁₅.mem, e₁₄.mem, e₁₃.mem, e₁₂.mem, e₁₁.mem, e₁₀.mem, e₉.mem, hm]
  refine wp_store (a := at' S (Layout.oFidx + 8 * t))
    (ea_fidxR8 v₁₅ (by rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), hbx]) r8₁₅)
    (by rw [wr₁₅]; exact Levels.in_scr hw (by rw [eF]; omega)) fun v₁₆ g₁₆ m₁₆ r₁₆ w₁₆ => ?_
  -- the counters
  refine wp_addi fun v₁₇ e₁₇ => wp_addi fun v₁₈ e₁₈ => Levels.wp_cmpi fun v₁₉ g₁₉ m₁₉ r₁₉ w₁₉ z₁₉ =>
    WP.block_nil ⟨fun g h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g₁₉, e₁₈.other _ h5, e₁₇.other _ h4, g₁₆, G g h1 h2 h3 h4 h5]
  · rw [g₁₉, e₁₈.gpr, e₁₇.other _ (by decide), g₁₆, r8₁₅, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      Levels.sx_ofNat (by decide), BitVec.ofNat_add_ofNat]
  · rw [g₁₉, e₁₈.other _ (by decide), e₁₇.gpr, g₁₆, si₁₅, Levels.sx_ofNat (by omega), BitVec.ofNat_add_ofNat,
      Nat.succ_mul]
  · rw [r₁₉, e₁₈.rd, e₁₇.rd, r₁₆, rd₁₅]
  · rw [w₁₉, e₁₈.wr, e₁₇.wr, w₁₆, wr₁₅]
  · rw [m₁₉, e₁₈.mem, e₁₇.mem, m₁₆, m₁₅, hax]
  · rw [z₁₉, e₁₈.gpr, e₁₇.other _ (by decide), g₁₆, r8₁₅, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      Levels.sx_ofNat (by decide), BitVec.ofNat_add_ofNat, Levels.sx_ofNat (by omega),
      Proof.Sha3.sub_beq (by omega) (by omega)]

/-- After `t` passes of the loop, from `u`. -/
def IdxI (u : State) (S : Addr) (a t : Nat) (v : State) : Prop :=
  (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 → v.gpr g = u.gpr g) ∧
    v.gpr .r8 = BitVec.ofNat 64 t ∧ v.gpr .rsi = BitVec.ofNat 64 (t * a) ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
    (∀ i < t, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
    Frame [⟨at' S Layout.oFidx, 8 * t⟩] u.mem v.mem

/-- A byte of `scratch` below the indices, which a frame of the indices leaves. -/
theorem keep_below {S : Addr} {t : Nat} (ht : t ≤ 40) {m m' : Mem} (hf : Frame [⟨at' S Layout.oFidx, 8 * t⟩] m m')
    {q : Nat} (hq : q < Layout.oFidx) : m' (at' S q) = m (at' S q) := by
  have eF : Layout.oFidx = 31328 := rfl
  have e := hf.bytes (R := ⟨at' S q, 1⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Levels.disj_scr S (.inl (by omega)) (by omega) (by omega))
    (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
  simpa using e

/-- The loop and the block after it: the `k` indices, then tree 0 with its
signature at `sig` (`r14`). -/
theorem indices_ok {S : Addr} {a k : Nat} {u : State} (ha : a ≤ 14) (hk1 : 1 ≤ k) (hk : k ≤ 35)
    (hka : (k - 1) * a < 8 * 62) (hbx : u.gpr .rbx = S) (hbp : u.gpr .rbp = at' S Layout.oDigest)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr) :
    WP isa (indices a k) u fun u' =>
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 → u'.gpr g = u.gpr g) ∧ u'.rd = u.rd ∧
      u'.wr = u.wr ∧ u'.mxcsr = u.mxcsr ∧
      (∀ i < k, u'.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
      u'.mem.readW (at' S (Layout.oVar 2 0)) 64 = 0 ∧ u'.mem.readW (at' S (Layout.oVar 2 4)) 64 = 0 ∧
      u'.mem.readW (at' S (Layout.oVar 2 1)) 64 = u.gpr .r14 ∧
      Frame [⟨at' S Layout.oFidx, 320⟩, ⟨at' S (Layout.oVar 2 0), 40⟩] u.mem u'.mem := by
  have eF : Layout.oFidx = 31328 := rfl
  have eD : Layout.oDigest = 30304 := rfl
  have eV : Layout.oVar 2 0 = 2704 := rfl
  have oV : ∀ i, Layout.oVar 2 i = 2704 + 8 * i := fun _ => rfl
  refine WP.mono_mx (Q := fun u' => (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 →
      u'.gpr g = u.gpr g) ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
      (∀ i < k, u'.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
      u'.mem.readW (at' S (Layout.oVar 2 0)) 64 = 0 ∧ u'.mem.readW (at' S (Layout.oVar 2 4)) 64 = 0 ∧
      u'.mem.readW (at' S (Layout.oVar 2 1)) 64 = u.gpr .r14 ∧
      Frame [⟨at' S Layout.oFidx, 320⟩, ⟨at' S (Layout.oVar 2 0), 40⟩] u.mem u'.mem)
    (by simp [Code.allInstrs_eq, instrs, indices, index, var, loadsMxcsr]) ?_
    fun _ ⟨g, r, w, fi, v0, v4, v1, f⟩ hm => ⟨g, r, w, hm, fi, v0, v4, v1, f⟩
  unfold indices
  -- the counters
  refine WP.seq (wp_mov32i fun u₁ e₁ => wp_mov32i fun u₂ e₂ => WP.block_nil ?_)
  have I₀ : IdxI u S a 0 u₂ :=
    ⟨fun g h1 h2 h3 h4 h5 => by rw [e₂.other _ h5, e₁.other _ h4], by rw [e₂.gpr]; rfl,
      by rw [e₂.other _ (by decide), e₁.gpr, Nat.zero_mul]; rfl, by rw [e₂.rd, e₁.rd], by rw [e₂.wr, e₁.wr],
      fun _ h => absurd h (Nat.not_lt_zero _), by rw [e₂.mem, e₁.mem]; exact Frame.refl _ _⟩
  -- the loop
  refine WP.seq (WP.mono (Levels.wpLoop (I := fun m v => 1 ≤ m ∧ m ≤ k ∧ IdxI u S a (k - m) v)
    (Q := IdxI u S a k) (fun m => decide (m ≠ 1)) (fun m => m - 1)
    (fun m v ⟨hm1, hmk, g, h8, hsi, r, w, fi, f⟩ => ?_) k ⟨hk1, Nat.le_refl _, by rw [Nat.sub_self]; exact I₀⟩)
    fun v hv => ?_)
  · have htk : k - m < k := by omega
    have hta : (k - m) * a ≤ (k - 1) * a := Nat.mul_le_mul_right _ (by omega)
    refine WP.mono (index_ok (S := S) (t := k - m) ha (by omega) (by omega) (by omega)
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hbx])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hbp]) (by rw [w]; exact hw) h8 hsi)
      fun v' ⟨g', h8', hsi', r', w', m', z'⟩ => ?_
    have hix : ixv v.mem S a (k - m) = ixv u.mem S a (k - m) := by
      simp only [ixv]
      rw [keep_below (t := k - m) (by omega) f (by rw [eD, eF]; omega),
        keep_below (t := k - m) (by omega) f (by rw [eD, eF]; omega),
        keep_below (t := k - m) (by omega) f (by rw [eD, eF]; omega)]
    have fi' : ∀ i < k - m + 1, v'.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i) :=
      fun i hi => by
        rw [m']
        by_cases e : i = k - m
        · subst e; rw [Mem.readW_writeW_self64, hix]
        · rw [Mem.readW_writeW_sep (Offset.sep S (by omega) (by rw [eF]; omega) (by rw [eF]; omega)) (by decide),
            fi i (by omega)]
    have f' : Frame [⟨at' S Layout.oFidx, 8 * (k - m + 1)⟩] u.mem v'.mem := by
      rw [m']
      refine (f.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).writeW (List.mem_singleton_self _) _ ?_
      · simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega)
      · rw [show at' S (Layout.oFidx + 8 * (k - m)) = at' S Layout.oFidx + BitVec.ofNat 64 (8 * (k - m)) from
          (Levels.add_add S _ _).symm]
        exact Offset.contains_base _ (by omega) (by omega)
    have I' : IdxI u S a (k - m + 1) v' := ⟨fun x h1 h2 h3 h4 h5 => by rw [g' x h1 h2 h3 h4 h5, g x h1 h2 h3 h4 h5],
      h8', hsi', by rw [r', r], by rw [w', w], fi', f'⟩
    refine ⟨?_, fun hc => ?_, fun hc => ⟨by omega, ?_⟩⟩
    · show v'.zf.map (!·) = _
      rw [z']; simp only [Option.map_some, Option.some.injEq]
      by_cases e : m = 1
      · subst e; simp [show k - 1 + 1 = k by omega]
      · simp [e, show k - m + 1 ≠ k by omega]
    · have hkm : k - m + 1 = k := by
        have := of_decide_eq_false hc; omega
      rw [← hkm]; exact I'
    · have := of_decide_eq_true hc
      rw [show k - (m - 1) = k - m + 1 by omega]; exact ⟨by omega, by omega, I'⟩
  · obtain ⟨g, h8, hsi, r, w, fi, f⟩ := hv
    have hb : v.gpr .rbx = S := by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hbx]
    refine wp_mov32i fun v₁ e₁ => ?_
    have hb₁ : v₁.gpr .rbx = S := by rw [e₁.other _ (by decide), hb]
    refine wp_store (a := at' S (Layout.oVar 2 0)) (by rw [var, ea_at, hb₁])
      (by rw [e₁.wr, w]; exact Levels.in_scr hw (by rw [oV]; omega)) fun v₂ g₂ m₂ r₂ w₂ => ?_
    refine wp_store (a := at' S (Layout.oVar 2 4)) (by rw [var, ea_at, g₂, hb₁])
      (by rw [w₂, e₁.wr, w]; exact Levels.in_scr hw (by rw [oV]; omega)) fun v₃ g₃ m₃ r₃ w₃ => ?_
    refine wp_store (a := at' S (Layout.oVar 2 1)) (by rw [var, ea_at, g₃, g₂, hb₁])
      (by rw [w₃, w₂, e₁.wr, w]; exact Levels.in_scr hw (by rw [oV]; omega)) fun v₄ g₄ m₄ r₄ w₄ => WP.block_nil ?_
    have sp : ∀ i j, i ≠ j → i < 9 → j < 9 → Mem.Sep (at' S (Layout.oVar 2 i)) (64 / 8) (at' S (Layout.oVar 2 j)) (64 / 8) :=
      fun i j h hi hj => Offset.sep S (by rw [oV, oV]; omega) (by rw [oV]; omega) (by rw [oV]; omega)
    have spF : ∀ i, i < k → ∀ j, j < 9 → Mem.Sep (at' S (Layout.oFidx + 8 * i)) (64 / 8) (at' S (Layout.oVar 2 j)) (64 / 8) :=
      fun i hi j hj => Offset.sep S (by rw [oV, eF]; omega) (by rw [eF]; omega) (by rw [oV]; omega)
    have hax : v₁.gpr .rax = 0 := by rw [e₁.gpr]; rfl
    have c : ∀ i, i < 5 → (⟨at' S (Layout.oVar 2 0), 40⟩ : Region).Contains (at' S (Layout.oVar 2 i)) (64 / 8) :=
      fun i hi => by
        rw [show at' S (Layout.oVar 2 i) = at' S (Layout.oVar 2 0) + BitVec.ofNat 64 (8 * i) by
          rw [Levels.add_add, oV, oV]]
        exact Offset.contains_base _ (by omega) (by omega)
    refine ⟨fun x h1 h2 h3 h4 h5 => by rw [g₄, g₃, g₂, e₁.other _ h1, g x h1 h2 h3 h4 h5], by rw [r₄, r₃, r₂, e₁.rd, r],
      by rw [w₄, w₃, w₂, e₁.wr, w], fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [m₄, Mem.readW_writeW_sep (spF i hi 1 (by decide)) (by decide), m₃,
        Mem.readW_writeW_sep (spF i hi 4 (by decide)) (by decide), m₂,
        Mem.readW_writeW_sep (spF i hi 0 (by decide)) (by decide), e₁.mem, fi i hi]
    · rw [m₄, Mem.readW_writeW_sep (sp 0 1 (by decide) (by decide) (by decide)) (by decide), m₃,
        Mem.readW_writeW_sep (sp 0 4 (by decide) (by decide) (by decide)) (by decide), m₂, Mem.readW_writeW_self64, hax]
    · rw [m₄, Mem.readW_writeW_sep (sp 4 1 (by decide) (by decide) (by decide)) (by decide), m₃, Mem.readW_writeW_self64,
        g₂, hax]
    · rw [m₄, Mem.readW_writeW_self64, g₃, g₂, e₁.other _ (by decide),
        g _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [m₄, m₃, m₂, e₁.mem]
      have f₀ : Frame [⟨at' S Layout.oFidx, 320⟩, ⟨at' S (Layout.oVar 2 0), 40⟩] u.mem v.mem :=
        f.sub fun x hx => ⟨_, List.mem_cons_self .., by
          simp only [List.mem_singleton] at hx; subst hx; exact Region.sub_prefix (by omega)⟩
      exact ((f₀.writeW (r := ⟨at' S (Layout.oVar 2 0), 40⟩) (by simp) _ (c 0 (by decide))).writeW
        (r := ⟨at' S (Layout.oVar 2 0), 40⟩) (by simp) _ (c 4 (by decide))).writeW
        (r := ⟨at' S (Layout.oVar 2 0), 40⟩) (by simp) _ (c 1 (by decide))

/-- The prologue and the indices never write `rsp` itself. -/
theorem front_nosp (a k : Nat) : NoSp (front a k) :=
  Levels.nosp_seq (Levels.nosp_block (by simp [pro, Impl.SlhDsa.X86_64.saveRegs, Taint.clobbers, Taint.dstOf]))
    (Levels.nosp_seq (Levels.nosp_block (by simp [Taint.clobbers, Taint.dstOf]))
      (Levels.nosp_seq (fun i hi => Levels.nosp_block (is := index a k)
          (by simp [index, mdByte, fidxR, Taint.clobbers, Taint.dstOf]) i hi)
        (Levels.nosp_block (by simp [var, Taint.clobbers, Taint.dstOf]))))

/-- The prologue and the indices call nothing. -/
theorem front_depth (a k : Nat) : (front a k).depth = 0 := by
  simp [front, indices, Code.depth]

end VG.Proof.SlhDsa.X86_64.Fors
