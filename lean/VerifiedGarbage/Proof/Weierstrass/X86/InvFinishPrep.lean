module

public import VerifiedGarbage.Proof.Weierstrass.X86.InvShift
import VerifiedGarbage.Proof.X25519.X86.Column
public import VerifiedGarbage.Proof.Rc2.PairMem
public import VerifiedGarbage.Proof.Rc2.Select
public import VerifiedGarbage.Proof.Rc2.Word
public import VerifiedGarbage.Proof.Weierstrass.X86.MontBody
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Weierstrass.X86.Fprog
public import VerifiedGarbage.Impl.Weierstrass.X86.InvCfg
public import VerifiedGarbage.Proof.Divstep.Alg32Def
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Impl.Weierstrass.X86.Mont
import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.TCB.X86.State

/-! ### `Weierstrass.X86.InvState`, which this module and modules that import it used -/

section

/-! # Memory layout and state of the 256- and 384-bit divstep inversion -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Inv
open VG VG.X86 VG.Impl.Weierstrass.X86 VG.Proof.Mont VG.Proof.Mont.X86

/-- The field arithmetic's own working space, for `n` words, ends at byte 4096. -/
theorem own_eq (n : Nat) : Mont.own n = 4096 - 64 * n := rfl

structure WorkLay (P : InvCfg) (size : Nat) : Prop where
  nW : P.M.n = 4 ∨ P.M.n = 6 ∨ P.M.n = 9
  tbl_bound : P.tbl + (64 * P.M.n + 64) ≤ size
  mod_bound : P.M.mo + 8 * P.M.n ≤ size
  tmp_bound : P.M.tmp + 8 * P.M.n ≤ size
  tbl_mod : P.tbl + (64 * P.M.n + 64) ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ P.tbl
  tbl_tmp : P.tbl + (64 * P.M.n + 64) ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.tbl
  mod_tmp : P.M.mo + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.M.mo
  /-- The word past the table where `-m⁻¹ mod 2³²` is (`InvCfg.sMinv`). -/
  minv_bound : P.tbl + 64 * P.M.n + 68 ≤ size
  minv_tmp : P.tbl + 64 * P.M.n + 68 ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.tbl

structure InvLay (P : InvCfg) (size : Nat) : Prop extends WorkLay P size where
  base_bound : P.base + 8 * P.M.n ≤ size
  base_tbl : P.base + 8 * P.M.n ≤ P.tbl ∨ P.tbl + (64 * P.M.n + 64) ≤ P.base
  out_bound : P.out + 8 * P.M.n ≤ size
  out_tmp : P.out + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.out
  size_eq : size = 8192
  /-- The result and the temporary, the final multiplication's operands for nine words
  (`InvCfg.finalMul`), below the functions' own working space. -/
  out_own : P.out + 8 * P.M.n ≤ Mont.own P.M.n
  tmp_own : P.M.tmp + 8 * P.M.n ≤ Mont.own P.M.n
  /-- The table and the arguments past it (`InvCfg.args`): below the functions' own working
  space, but for nine words, past it; and the modulus, the input, the result and the temporary
  below the table. -/
  args_own : P.M.n ≠ 9 → P.tbl + 80 * P.M.n + 68 ≤ Mont.own P.M.n
  args_high : P.M.n = 9 → Mont.own P.M.n + 64 * P.M.n ≤ P.tbl
  args_size : P.tbl + 80 * P.M.n + 68 ≤ size
  mo_below : P.M.mo + 8 * P.M.n ≤ P.tbl
  tmp_below : P.M.tmp + 8 * P.M.n ≤ P.tbl
  base_below : P.base + 8 * P.M.n ≤ P.tbl
  out_below : P.out + 8 * P.M.n ≤ P.tbl

/-- The layout of a whole inversion (`InvCfg.inv`): its own (`InvLay`), and
where its shared function reads the modulus (`InvCfg.sm`, apart from the
slots, below the table) and the input (the table's first `8 n` bytes, its
table past them), below the functions' own working space
(`InvCfg.shared`). -/
structure InvLayS (P : InvCfg) (size : Nat) : Prop extends InvLay P size where
  sm_mo : P.sm + 8 * P.M.n ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ P.sm
  sm_tmp : P.sm + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.sm
  sm_base : P.sm + 8 * P.M.n ≤ P.base ∨ P.base + 8 * P.M.n ≤ P.sm
  sm_out : P.sm + 8 * P.M.n ≤ P.out ∨ P.out + 8 * P.M.n ≤ P.sm
  sm_tbl : P.sm + 8 * P.M.n ≤ P.tbl
  ld_own : P.M.n ≠ 9 → P.tbl + 88 * P.M.n + 68 ≤ Mont.own P.M.n
  sm_high : P.M.n = 9 → Mont.own P.M.n + 64 * P.M.n ≤ P.sm
  ld_size : P.tbl + 88 * P.M.n + 68 ≤ size

/-- The shared function's layout. -/
theorem InvLayS.shared {P : InvCfg} {size : Nat} (L : InvLayS P size) : InvLay P.shared size := by
  obtain rfl := L.size_eq
  have h1 := L.sm_mo; have h2 := L.sm_tmp; have h3 := L.sm_base; have h4 := L.sm_out
  have h5 := L.ld_own; have h6 := L.mo_below; have h7 := L.tmp_below; have h8 := L.out_below
  have h13 := L.out_own; have h14 := L.out_tmp; have h15 := L.sm_tbl; have hw := L.nW
  have h16 := L.sm_high; have h17 := L.ld_size; have h18 := L.tmp_own
  have ho := own_eq P.M.n
  rw [ho] at h5 h13 h16 h18
  refine ⟨⟨L.nW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intro hn9) <;> (simp only [InvCfg.shared, ho] at *; omega_arith)

structure StateAt (P : InvCfg) (base : Addr) (I : Divstep.W32.IState) (s : State) : Prop where
  d : s.mem.readW (off base P.sW) 32 = BitVec.ofInt 32 I.d
  f : (val32 s.mem base P.sF (P.w + 1) : Int) % 2 ^ (32 * (P.w + 1)) = I.f % 2 ^ (32 * (P.w + 1))
  g : (val32 s.mem base P.sG (P.w + 1) : Int) % 2 ^ (32 * (P.w + 1)) = I.g % 2 ^ (32 * (P.w + 1))
  a : (val32 s.mem base P.sA P.w : Int) = I.a
  b : (val32 s.mem base P.sB P.w : Int) = I.b

structure MatrixAt (P : InvCfg) (base : Addr) (T : Divstep.MSt) (s : State) : Prop where
  d : s.mem.readW (off base P.sW) 32 = BitVec.ofInt 32 T.d
  u : s.mem.readW (off base (P.sW + 12)) 32 = BitVec.ofInt 32 T.u
  v : s.mem.readW (off base (P.sW + 16)) 32 = BitVec.ofInt 32 T.v
  q : s.mem.readW (off base (P.sW + 20)) 32 = BitVec.ofInt 32 T.q
  r : s.mem.readW (off base (P.sW + 24)) 32 = BitVec.ofInt 32 T.r

end VG.Proof.Weierstrass.X86.Inv

end

end

/-! # Selecting the final Montgomery correction from the sign of f -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Inv
open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86
  VG.Proof.Mont.X86 VG.Proof.Mont

local macro "apart" : tactic => `(tactic|
  plain_simp_names ((try simp only [InvCfg.w, InvCfg.sF, InvCfg.sNF, InvCfg.sNG, InvCfg.sArgC, InvCfg.sArgCn]) <;> omega))

theorem finishPrep_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat}
    {dd : Nat} (hs : Scr s base size dd) (ht : P.tbl + 80 * P.M.n + 68 ≤ size) :
    WP isa (.block P.finishPrep) s fun z =>
      val32 z.mem base P.sNF P.w = (if 2 ^ 31 ≤ w32 s.mem base P.sF then val32 s.mem base P.sArgCn P.w
        else val32 s.mem base P.sArgC P.w) ∧
      Keeps clob s z ∧ Outside base P.sNF (16 * P.M.n + 4) s.mem z.mem := by
  have hn := hs.nowrap
  unfold InvCfg.finishPrep
  refine WP.block_append (WP.block_append (WP.block_append (WP.mono
    (copy_ok P.w hs (o := P.sNF) (a := P.sArgC) (by apart) (by apart) (by apart)) fun s₁ ⟨C₁, K₁, O₁⟩ => ?_)))
  have hs₁ := hs.of_keeps K₁ (by decide)
  refine WP.mono (copy_ok P.w hs₁ (o := P.sNG) (a := P.sArgCn) (by apart) (by apart) (by apart))
    fun s₂ ⟨C₂, K₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keeps K₂ (by decide)
  refine WP.mono (maskOf_ok hs₂ (coefficient := P.sF) (by apart)) fun s₃ ⟨C₃, K₃, M₃⟩ => ?_
  have hs₃ := hs₂.of_keeps K₃ (by decide)
  rw [O₂.w32 (by apart) (by apart), O₁.w32 (by apart) (by apart)] at C₃
  refine WP.mono (sel_ok (decide (2 ^ 31 ≤ w32 s.mem base P.sF)) P.w hs₃
    (by simpa only [decide_eq_true_eq] using C₃) (o := P.sNF) (a := P.sNF) (b := P.sNG)
    (by apart) (by apart) (by apart) (by apart) (by apart)) fun z ⟨V, K₄, O₄⟩ => ⟨?_, ?_, ?_⟩
  · rw [V, M₃, C₂, O₂.val32 (by apart) (by apart), C₁, O₁.val32 (by apart) (by apart)]
    simp only [decide_eq_true_eq]
  · exact (((K₁.mono (by decide)).trans (K₂.mono (by decide))).trans
      (K₃.mono (by decide))).trans (K₄.mono (by decide))
  · intro x hx
    simp only [InvCfg.sNF] at hx
    rw [O₄ x (by apart), M₃, O₂ x (by apart), O₁ x (by apart)]

end VG.Proof.Weierstrass.X86.Inv
