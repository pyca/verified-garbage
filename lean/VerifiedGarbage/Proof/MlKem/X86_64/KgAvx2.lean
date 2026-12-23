module

public import VerifiedGarbage.Impl.MlKem.X86_64.KgAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.EncAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on x86-64: K-PKE key generation with AVX2

The functions of `Impl/MlKem/X86_64/KgAvx2.lean`, in the steps of
`Kg512.lean`: `Y.keygen` meets `kpkeKgK` (`wp_keygen`), and `Y.kgNtt` and
`Y.kgRow` meet `kgNttK` and `kgRowK` (`wp_kgNtt`, `wp_kgRow`), with `ŝ` and
`ê` kept as `Z`'s functions keep them (`Z.kgRep`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Y
open VG.Impl.MlKem.X86_64.Z (ax r10Loop)
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Proof.MlKem.X86_64.NttR (wd)
open VG.Spec.Sha3 (bytesAt)
open DecMul (cov_one)
open Z (One Fac κ Acc add_ok sub_ok mov_ok r10Loop_ok rcxLoop_ok wordAt_off muls_ofNat e12_bytes rI rI_mul zq_one_mul rep_add rP encV_eq kgRep sH eH sH_get eH_get xF xE
  tH tH_get kgRegs GS contains_pre fac_inj rep_inj)

/-! ## `ByteEncode₁₂` -/

/-- The constants of `put12`. -/
abbrev pCs (z zn : Nat) : List (XReg × Nat) := [(.xmm12, z), (.xmm11, zn), (.xmm10, 251), (.xmm9, 252)]

theorem p_rows : ∀ e < 16, rowW 251 e = BitVec.ofNat 16 (if e % 2 = 0 then 1 else 4096) := by decide +kernel

theorem z_rows : (∀ e < 16, rowW 253 e = zw rI ∧ rowW 197 e = zw rI * 62209#16) ∧
    ∀ e < 16, rowW 5 e = zw (κ 128) ∧ rowW 6 e = zw (κ 128) * 62209#16 := by decide +kernel

/-- `s'` is `s` with the 16 values `v` of 12 bits after the bytes at `o`. -/
structure Put (o : Reg) (v : Nat → Zq) (s s' : State) : Prop where
  keep : Keep [o] s s'
  syms : s'.syms = s.syms
  vec : ∀ r, r ∉ cTmp → ∀ e < 16, wd s' r e = wd s r e
  ptr : s'.gpr o = s.gpr o + BitVec.ofNat 64 24
  frame : Frame [⟨s.gpr o, 24⟩] s.mem s'.mem
  bits : ∀ P < 192, (s'.mem (s.gpr o + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (v (P / 12)).val.testBit (P % 12)

/-- The bits of `put12`, before the stores. -/
def opsP : List VOp := [.vbin .vpshufb .l256 .xmm0 .xmm0 .xmm9, .vextracti128 .xmm1 .xmm0 1, .vshift .psrldq .l128 .xmm2 .xmm0 8,
  .vshift .pslldq .l128 .xmm1 .xmm1 4, .vbin .vpor .l128 .xmm1 .xmm1 .xmm2]

def bitsP : Bits := trace [(.xmm9, 252)] (pairs 12 .xmm0 .xmm1 0 bits0) opsP.reverse

theorem bitsP_ok : seq bitsP .xmm0 0 12 0 (8 * 8) = true ∧ seq (trace [(.xmm9, 252)] bitsP ([] : List VOp).reverse) .xmm1 0 12 (8 * 8) (192 - 8 * 8) = true := by
  decide +kernel

theorem put12_ok {o : Reg} {z zn : Nat} {c : Zq} (hz : ∀ e < 16, rowW z e = zw c ∧ rowW zn e = zw c * 62209#16) {s : State} (hc : Consts (pCs z zn) s)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) {y : Nat → Zq} (hy : ∀ e < 16, ((wd s .xmm0 e).toInt - ((y e).val : Int)) % 3329 = 0)
    (hw : Covers [⟨s.gpr o, 24⟩] s.wr) : WP isa (.block (put12 o)) s (Put o (fun e => c * y e) s) := by
  rw [show put12 o = Y.mt .xmm0 .xmm1 .xmm12 .xmm11 ++
    (([Y.ysh .psraw .xmm1 .xmm0 15, Y.yb .vpand .xmm1 .xmm1 .xmm15, Y.yb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr) ++
    (([Y.yb .vpmaddwd .xmm0 .xmm0 .xmm10] : List Instr) ++ (opsP.map .vop ++
    ((([.vmovdquStore .l128 (at_ o 0) .xmm0] : List Instr) ++ (([] : List VOp).map .vop ++ ([.vmovdquStore .l128 (at_ o 8) .xmm1] : List Instr))) ++
    ([.alu .add o (.imm (BitVec.ofNat 32 24))] : List Instr))))) from rfl]
  have c12 : ∀ e < 16, wd s .xmm12 e = zw c := fun e he => (hc (.xmm12, z) (by simp) e he).trans (hz e he).1
  refine WP.block_append_iff.mpr (WP.mono (mt_ok (by decide) (by decide) (by decide) (by decide) hq) fun s1 ⟨u1, v1⟩ => ?_)
  refine WP.block_append_iff.mpr (WP.mono (cadd_ok (by decide) (by decide) fun e he => by rw [u1.other _ (by decide) e he]; exact hq e he) fun s2 ⟨u2, v2⟩ => ?_)
  have v2' : ∀ e < 16, (wd s2 .xmm0 e).toNat = (c * y e).val := fun e he => by
    rw [v2 e he, v1 e he (by rw [c12 e he]; exact (hc (.xmm11, zn) (by simp) e he).trans (hz e he).2), c12 e he, cadd_rep (mont_rep c (hy e he))]
  have hv : ∀ x : Zq, x.val < 3329 := VG.Proof.MlKem.val_lt
  have hX : ∀ m, (BitVec.ofNat 16 (c * y m).val).toNat = (c * y m).val := fun m => by
    have := hv (c * y m)
    rw [BitVec.toNat_ofNat]; omega_using [this]
  refine WP.block_append_iff.mpr (wp_dop (dupd_madd s2 .xmm0 .xmm0 .xmm10) fun s3 u3 => WP.block_nil ?_)
  have c10 : ∀ e < 16, wd s2 .xmm10 e = BitVec.ofNat 16 (if e % 2 = 0 then 1 else 4096) := fun e he => by
    rw [u2.other _ (by decide) e he, u1.other _ (by decide) e he]; exact (hc (.xmm10, 251) (by simp) e he).trans (p_rows e he)
  have S3 : Same [.xmm0, .xmm1] s s3 := ((u1.trans u2).trans u3.same).mono (by decide)
  have b3 : Has (fun e => BitVec.ofNat 16 (c * y e).val) (pairs 12 .xmm0 .xmm1 0 bits0) s3 :=
    pairs_ok (fun m => by have := hv (c * y m); rw [hX]; omega_using [this]) S3 (fun j hj => by
      have h0 := hv (c * y (2 * j))
      have h1 := hv (c * y (2 * j + 1))
      rw [u3.val j hj, c10 _ (by omega_using [hj]), c10 _ (by omega_using [hj]), ifp (by omega_using []), ifn (by omega_using []),
        muls_ofNat (by rw [v2' _ (by omega_using [hj])]; omega_using [h0]) (by decide), muls_ofNat (by rw [v2' _ (by omega_using [hj])]; omega_using [h1]) (by decide),
        v2' _ (by omega_using [hj]), v2' _ (by omega_using [hj]), ← BitVec.ofNat_add, Nat.zero_add, Nat.zero_add, hX, hX,
        show (BitVec.ofNat 16 1).toNat = 1 from rfl, show (BitVec.ofNat 16 4096).toNat = 4096 from rfl]
      exact congrArg _ (by omega_using [])) (fun _ _ _ _ _ => trivial : Has _ bits0 s)
  have C3 : Consts [(.xmm9, 252)] s3 := (hc.mono (by simp)).same S3 (by decide)
  refine WP.block_append_iff.mpr (WP.mono (trace_ok (os := []) (ops := opsP) rfl (by decide) C3 b3) fun s4 ⟨u4, b4⟩ => ?_)
  rw [List.append_nil] at b4
  have S4 : Same cTmp s s4 := (S3.trans u4).mono (by decide)
  refine WP.block_append_iff.mpr (WP.mono (st2_ok (I := bitsP) (ds := []) (p := o) (o := 8) (d := 12) (N := 192) rfl (by decide) (by decide) (C3.same u4 (by decide)) b4
    (by decide) (by decide) bitsP_ok.1 bitsP_ok.2 (by rw [S4.gpr, S4.wr]; exact hw _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)) fun s5 P =>
      WP.mono (add_ok s5 o (c := 24) (by decide)) fun s6 o6 => ?_)
  have f5 := P.frame
  have p5 := P.bits
  rw [S4.gpr] at f5 p5
  rw [S4.mem] at f5
  have g5 : s5.gpr = s.gpr := P.same.gpr.trans S4.gpr
  exact {
    keep := ⟨fun r hr => by rw [o6.keep.gpr hr, g5], o6.keep.2.1.trans (P.same.rd.trans S4.rd), o6.keep.2.2.trans (P.same.wr.trans S4.wr)⟩
    syms := o6.syms.trans (P.same.syms.trans S4.syms)
    vec := fun r hr e he => by
      rw [One.wd o6 _ e he, ← S4.other r hr e he]
      exact P.same.other r hr e he
    ptr := by rw [o6.val, g5]
    frame := by rw [o6.mem]; exact f5
    bits := fun Q hQ => by
      have := hv (c * y (Q / 12))
      rw [o6.mem, p5 Q hQ, BitVec.getLsbD_ofNat, decide_eq_true (by omega_using []), Bool.true_and] }

/-- 16 more coefficients. -/
theorem bits_next {out : Addr} {i : Nat} (hi : i < 16) {F : Poly} {v : Nat → Zq} {m m' : Mem}
    (hf : Frame [⟨out + BitVec.ofNat 64 (24 * i), 24⟩] m m')
    (h : ∀ P < 192 * i, (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12))
    (hn : ∀ P < 192, (m' (out + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (v (P / 12)).val.testBit (P % 12))
    (hv : ∀ e < 16, v e = F[16 * i + e]!) :
    ∀ P < 192 * (i + 1), (m' (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12) := fun P hP => by
  by_cases hPi : P < 192 * i
  · rw [hf.bytes (R := ⟨out, 24 * i⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint out (Nat.le_refl _) (by omega)) (show 24 * i ≤ _ by omega) (show P / 8 < 24 * i by omega)]
    exact h P hPi
  · obtain ⟨Q, rfl⟩ : ∃ Q, P = 192 * i + Q := ⟨P - 192 * i, by omega⟩
    have a := hn Q (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hv _ (by omega)] at a
    rw [show (192 * i + Q) / 8 = 24 * i + Q / 8 by omega, show (192 * i + Q) % 8 = Q % 8 by omega, a,
      show (192 * i + Q) / 12 = 16 * i + Q / 12 by omega, show (192 * i + Q) % 12 = Q % 12 by omega]

/-! ## `dk` -/

/-- The constants of `dkStep`. -/
abbrev dCs : List (XReg × Nat) := pCs 253 197 ++ [(.xmm8, 1)]

theorem swap_row : ∀ e < 16, rowW 1 e = BitVec.ofNat 16 (2 * (e % 8 ^^^ 1) + 256 * (2 * (e % 8 ^^^ 1) + 1)) := by decide +kernel

/-- After `i` groups of the polynomial `F`, whose factor is at `p`, to `out`, from `σ`. -/
structure DI (σ : State) (p out : Addr) (F : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rsi, .rdi] σ s
  syms : s.syms = σ.syms
  c : Consts dCs s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rsi : s.gpr .rsi = p + BitVec.ofNat 64 (32 * i)
  rdi : s.gpr .rdi = out + BitVec.ofNat 64 (24 * i)
  frame : Frame [⟨out, 384⟩] σ.mem s.mem
  bits : ∀ P < 192 * i, (s.mem (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12)

theorem DI.rcx {σ : State} {p out : Addr} {F : Poly} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s') (h : DI σ p out F i s) : DI σ p out F i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  syms := o.syms.trans h.syms
  c := h.c.one o
  q := fun e he => (One.wd o _ e he).trans (h.q e he)
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  frame := by rw [o.mem]; exact h.frame
  bits := by rw [o.mem]; exact h.bits

/-- A register that is not one of `put12`'s, after it. -/
theorem Consts.put {l : List (XReg × Nat)} {o : Reg} {v : Nat → Zq} {s s' : State} (h : Consts l s) (P : Put o v s s') (hl : ∀ p ∈ l, p.1 ∉ cTmp) : Consts l s' :=
  fun p hp e he => (P.vec _ (hl p hp) e he).trans (h p hp e he)

section
variable {σ : State} {p out : Addr} {F : Poly} (hF : Fac σ.mem p F) (hp : Covers [pR p] (σ.rd ++ σ.wr)) (ho : Covers [⟨out, 384⟩] σ.wr)
  (dp : Region.Disjoint (pR p) ⟨out, 384⟩)
include hF hp ho dp

theorem dk_step {i : Nat} (hi : i < 16) {s : State} (h : DI σ p out F i s) :
    WP isa (.block dkStep) s fun s' => DI σ p out F (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have ea : s.ea (at_ .rsi 512) = p + BitVec.ofNat 64 (2 * (256 + 16 * i)) := by
    rw [ea_at, h.rsi, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i + 512 = 2 * (256 + 16 * i) by omega]
  rw [show dkStep = ([yld .xmm0 (at_ .rsi 512)] : List Instr) ++ (([Y.yb .vpshufb .xmm0 .xmm0 .xmm8] : List Instr) ++ (put12 .rdi ++
    ([.alu .add .rsi (.imm 32)] : List Instr))) from rfl]
  refine WP.block_append_iff.mpr (WP.mono (yld_ok (by
    rw [ea, h.keep.2.1, h.keep.2.2]
    exact hp _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩)) fun s1 u1 => ?_)
  refine WP.block_append_iff.mpr (wp_vop (upd_swap s1 .xmm0 .xmm0 .xmm8 fun e he => by
    rw [u1.other _ (by decide) e he, h.c (.xmm8, 1) (by simp) e he]; exact swap_row e he) fun s2 u2 => WP.block_nil (WP.block_append_iff.mpr ?_))
  have S2 : Same [.xmm0] s s2 := (u1.same.trans u2.same).mono (by decide)
  have hout : (⟨out, 384⟩ : Region).Contains (out + BitVec.ofNat 64 (24 * i)) 24 := Offset.contains_base _ (by omega) (by omega)
  refine WP.mono (put12_ok (o := .rdi) z_rows.1 (y := fun e => κ 131 * F[16 * i + e]!) ((h.c.mono fun _ h => List.mem_append_left _ h).same S2 (by decide))
    (fun e he => by rw [S2.other _ (by decide) e he]; exact h.q e he) (fun e he => ?_) ?_) fun s3 P => ?_
  · have := (hF (16 * i + (e + 1 - 2 * (e % 2))) (by omega)).2
    rw [u2.val e he, u1.val _ (by omega), ea, wordAt_off, show 256 + 16 * i + (e + 1 - 2 * (e % 2)) = 256 + (16 * i + (e + 1 - 2 * (e % 2))) by omega,
      wordAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dp) (by omega)]
    rw [show 16 * i + (e + 1 - 2 * (e % 2)) + 1 - 2 * ((16 * i + (e + 1 - 2 * (e % 2))) % 2) = 16 * i + e by omega] at this
    exact this.2.2
  · rw [S2.gpr, S2.wr, h.rdi, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, hout⟩).trans ho
  have hr : s2.gpr .rdi = out + BitVec.ofNat 64 (24 * i) := by rw [S2.gpr, h.rdi]
  have fP := P.frame
  have bP := P.bits
  rw [hr, S2.mem] at fP
  rw [hr] at bP
  refine WP.mono (add_ok s3 .rsi (c := 32) (by decide)) fun s4 o4 => ⟨?_, by rw [o4.keep.gpr (by decide), P.keep.gpr (by decide), S2.gpr]⟩
  exact {
    keep := (((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [S2.gpr], S2.rd, S2.wr⟩)).trans P.keep).trans o4.keep).mono (by decide)
    syms := by rw [o4.syms, P.syms, S2.syms]; exact h.syms
    c := ((h.c.same S2 (by decide)).put P (by decide)).one o4
    q := fun e he => by rw [One.wd o4 _ e he, P.vec _ (by decide) e he, S2.other _ (by decide) e he]; exact h.q e he
    rsi := by rw [o4.val, P.keep.gpr (by decide), S2.gpr, h.rsi]; exact ptr_step ..
    rdi := by rw [o4.keep.gpr (by decide), P.ptr, hr]; exact ptr_step ..
    frame := by
      rw [o4.mem]
      exact h.frame.trans (fP.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)
    bits := by rw [o4.mem]; exact bits_next hi fP h.bits bP fun e he => rI_mul _ }

theorem dkLoop_ok (hc : Consts dCs σ) (hq : ∀ e < 16, wd σ .xmm15 e = 3329#16) (h1 : σ.gpr .rsi = p) (h2 : σ.gpr .rdi = out) :
    WP isa (rcxLoop 16 dkStep) σ (DI σ p out F 16) :=
  rcxLoop_ok (by decide) (by decide) (DI σ p out F) (fun _ _ _ _ o h => h.rcx o) (fun i hi s h => dk_step hF hp ho dp hi h) {
    keep := Keep.refl _ _
    syms := rfl
    c := hc
    q := hq
    rsi := by rw [h1, Nat.mul_zero, add_ofNat_zero]
    rdi := by rw [h2, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    bits := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-! ## The transforms and `dk` -/

/-- What `nttP` needs, with `ê` at `ep`. -/
structure NIn (k : Nat) (ep : Addr) (s : State) : Prop where
  k1 : 1 ≤ k
  k4 : k ≤ 4
  cr : Covers [⟨s.gpr .rcx, 1024 * k⟩] (s.rd ++ s.wr)
  cs : Covers [⟨s.gpr .rsi, 1024 * k⟩] s.wr
  ce : Covers [⟨ep, 1024 * k⟩] s.wr
  cd : Covers [⟨s.gpr .rdi, 384 * k⟩] s.wr
  rs : Region.Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ⟨s.gpr .rsi, 1024 * k⟩
  re : Region.Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ⟨ep, 1024 * k⟩
  se : Region.Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ⟨ep, 1024 * k⟩
  ds : Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rsi, 1024 * k⟩
  de : Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨ep, 1024 * k⟩
  red : VG.Proof.MlKem.VecReducedW 16 s.mem (s.gpr .rcx) (2 * k)

abbrev nRegs : List Reg := [.rax, .rcx, .rsi, .rdi, .r9, .r10, .r11]

abbrev nW (k : Nat) (ep : Addr) (s : State) : List Region := [⟨s.gpr .rsi, 1024 * k⟩, ⟨ep, 1024 * k⟩]

/-- After `a` transforms of `s` and `b` of `e`, with the pointer `o`. -/
structure NT (k : Nat) (ep : Addr) (s₀ : State) (o : Addr) (a b : Nat) (s : State) : Prop extends Base nRegs (nW k ep s₀) s₀ s where
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rcx : s.gpr .rcx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * (a + b))
  r11 : s.gpr .r11 = o
  fac : ∀ j < a, Fac s.mem (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) (VG.Spec.MlKem.ntt (rP s₀ j))
  wor : ∀ j < b, ∀ i < 256, Rep 8 (wordAt s.mem (ep + BitVec.ofNat 64 (1024 * j)) i) (VG.Spec.MlKem.ntt (rP s₀ (k + j)))[i]!

theorem NT.r10 {k : Nat} {ep : Addr} {s₀ : State} {o : Addr} {a b : Nat} {v : BitVec 64} {s s' : State} (u : One .r10 v s s') (h : NT k ep s₀ o a b s) : NT k ep s₀ o a b s' where
  toBase := h.toBase.one u (by decide) (by decide)
  rsi := by rw [u.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [u.keep.gpr (by decide)]; exact h.rdi
  rcx := by rw [u.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [u.keep.gpr (by decide)]; exact h.r11
  fac := by rw [u.mem]; exact h.fac
  wor := by rw [u.mem]; exact h.wor

/-- After `j` polynomials of `dk`. -/
structure ND (k : Nat) (ep : Addr) (s₀ : State) (j : Nat) (s : State) : Prop where
  keep : Keep nRegs s₀ s
  frame : Frame (⟨s₀.gpr .rdi, 384 * k⟩ :: nW k ep s₀) s₀.mem s.mem
  r9 : s.gpr .r9 = s.syms yTbl
  c : Consts dCs s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (384 * j)
  fac : ∀ j < k, Fac s.mem (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) (VG.Spec.MlKem.ntt (rP s₀ j))
  wor : ∀ j < k, ∀ i < 256, Rep 8 (wordAt s.mem (ep + BitVec.ofNat 64 (1024 * j)) i) (VG.Spec.MlKem.ntt (rP s₀ (k + j)))[i]!
  done : ∀ i < j, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i)) 384 = Spec.MlKem.encode12 (VG.Spec.MlKem.ntt (rP s₀ i))

theorem ND.r10 {k : Nat} {ep : Addr} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (u : One .r10 v s s') (h : ND k ep s₀ j s) : ND k ep s₀ j s' where
  keep := (h.keep.trans u.keep).mono (by decide)
  frame := by rw [u.mem]; exact h.frame
  r9 := by rw [u.keep.gpr (by decide), u.syms]; exact h.r9
  c := h.c.one u
  q := fun e he => (One.wd u _ e he).trans (h.q e he)
  rsi := by rw [u.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [u.keep.gpr (by decide)]; exact h.rdi
  fac := by rw [u.mem]; exact h.fac
  wor := by rw [u.mem]; exact h.wor
  done := by rw [u.mem]; exact h.done

theorem wor_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (wR p).Disjoint r) {b : Nat} {f : Poly}
    (h : ∀ e < 256, Rep b (wordAt m p e) f[e]!) : ∀ e < 256, Rep b (wordAt m' p e) f[e]! := fun e he => by
  rw [Z.word_keep hf hd he]; exact h e he

section
variable {k : Nat} {ep : Addr} {s₀ : State} (I : NIn k ep s₀)
include I

theorem n_word {m : Mem} (hf : Frame (nW k ep s₀) s₀.mem m) {N : Nat} (hN : N < 2 * k) {n : Nat} (hn : n < 256) :
    (wordAt m (s₀.gpr .rcx + BitVec.ofNat 64 (512 * N)) n).toNat = ((rP s₀ N)[n]!).val := by
  have := I.k4
  have hs : Region.Sub ⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩ ⟨s₀.gpr .rcx, 1024 * k⟩ := Offset.sub_base _ (by omega)
  rw [Z.word_keep hf (fun r hr => ?_) hn]
  · exact VG.Proof.MlKem.polyIsW_toNat ⟨I.red N hN, rfl⟩ hn
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact I.rs.sub_left hs
    · exact I.re.sub_left hs

theorem n_src {s : State} (h : Base nRegs (nW k ep s₀) s₀ s) {N : Nat} (hN : N < 2 * k) :
    Covers [⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩] (s.rd ++ s.wr) := by
  have := I.k4
  rw [h.keep.2.1, h.keep.2.2]
  exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cr

theorem ns_step {j : Nat} (hj : j < k) {s : State} (h : NT k ep s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) j 0 s) (hk : Consts gCs s) :
    WP isa (nttB Y.fwdG) s fun s' => (NT k ep s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * (j + 1))) (j + 1) 0 s' ∧ Consts gCs s') ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  have hs : Region.Sub (pR (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j))) ⟨s₀.gpr .rsi, 1024 * k⟩ := Offset.sub_base _ (by omega)
  refine WP.mono (nttBG_ok (F := rP s₀ j) h.r9 h.q hk (by rw [h.rcx]; exact n_src I h.toBase (by omega)) ?_ ?_ fun i hi => ?_) fun s1 ⟨K, g1, g2, F⟩ =>
    ⟨⟨?_, K.cs⟩, K.keep.gpr (by decide)⟩
  · rw [h.r11, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cs
  · rw [h.rcx, h.r11]; exact (I.rs.sub_left (Offset.sub_base _ (by omega))).sub_right hs
  · rw [h.rcx]; exact Rep.of_can (n_word I h.frame (by omega) hi)
  rw [h.r11] at F K g2
  exact {
    toBase := h.toBase.left K (by decide) (by decide) fun r hr => ⟨_, List.mem_cons_self .., by rw [List.mem_singleton.mp hr]; exact hs⟩
    rsi := by rw [K.keep.gpr (by decide)]; exact h.rsi
    rdi := by rw [K.keep.gpr (by decide)]; exact h.rdi
    rcx := by rw [g1, h.rcx]; exact ptr_step ..
    r11 := by rw [g2]; exact ptr_step ..
    fac := fun j' hj' => by
      by_cases e : j' = j
      · subst e; exact F
      · exact (h.fac j' (by omega)).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega)
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem ne_step {j : Nat} (hj : j < k) {s : State} (h : NT k ep s₀ (ep + BitVec.ofNat 64 (1024 * j)) k j s) :
    WP isa (nttB Y.fwdW) s fun s' => NT k ep s₀ (ep + BitVec.ofNat 64 (1024 * (j + 1))) k (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  have hs : Region.Sub (wR (ep + BitVec.ofNat 64 (1024 * j))) ⟨ep, 1024 * k⟩ := Offset.sub_base _ (by omega)
  refine WP.mono (nttBW_ok (F := rP s₀ (k + j)) h.r9 h.q (by rw [h.rcx]; exact n_src I h.toBase (by omega)) ?_ ?_ fun i hi => ?_) fun s1 ⟨K, g1, g2, F⟩ =>
    ⟨?_, K.keep.gpr (by decide)⟩
  · rw [h.r11, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.ce
  · rw [h.rcx, h.r11]; exact (I.re.sub_left (Offset.sub_base _ (by omega))).sub_right hs
  · rw [h.rcx]; exact Rep.of_can (n_word I h.frame (by omega) hi)
  rw [h.r11] at F K g2
  exact {
    toBase := h.toBase.left K (by decide) (by decide) fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hr]; exact hs⟩
    rsi := by rw [K.keep.gpr (by decide)]; exact h.rsi
    rdi := by rw [K.keep.gpr (by decide)]; exact h.rdi
    rcx := by rw [g1, h.rcx]; exact ptr_step ..
    r11 := by rw [g2]; exact ptr_step ..
    fac := fun j' hj' => (h.fac j' hj').frame K.frame fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (I.se.sub_left (Offset.sub_base _ (by omega))).sub_right hs
    wor := fun j' hj' => by
      by_cases e : j' = j
      · subst e; exact F
      · exact wor_frame K.frame (fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega)) (h.wor j' (by omega)) }

theorem nd_step {j : Nat} (hj : j < k) {s : State} (h : ND k ep s₀ j s) :
    WP isa (.seq (rcxLoop 16 dkStep) (.block [.alu .add .rsi (.imm 512)])) s fun s' => ND k ep s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  have hd : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * j), 384⟩ ⟨s₀.gpr .rdi, 384 * k⟩ := Offset.sub_base _ (by omega)
  refine WP.seq (WP.mono (dkLoop_ok (h.fac j hj) ?_ ?_ ((I.ds.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd) h.c h.q h.rsi h.rdi) fun s1 D => ?_)
  · rw [h.keep.2.1, h.keep.2.2]
    exact Covers.right ((Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cs)
  · rw [h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cd
  refine WP.mono (add_ok s1 .rsi (c := 512) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), D.keep.gpr (by decide)]⟩
  exact {
    keep := ((h.keep.trans D.keep).trans o.keep).mono (by decide)
    frame := by
      rw [o.mem]
      exact h.frame.trans (D.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., hd⟩)
    r9 := by rw [o.keep.gpr (by decide), D.keep.gpr (by decide), o.syms, D.syms]; exact h.r9
    c := D.c.one o
    q := fun e he => (One.wd o _ e he).trans (D.q e he)
    rsi := by rw [o.val, D.rsi, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
    rdi := by rw [o.keep.gpr (by decide), D.rdi]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o.mem]
      exact (h.fac j' hj').frame D.frame fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (I.ds.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd
    wor := fun j' hj' => by
      rw [o.mem]
      exact wor_frame D.frame (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (I.de.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd) (h.wor j' hj')
    done := fun i hi => by
      rw [o.mem]
      by_cases e : i = j
      · subst e; exact e12_bytes D.bits
      · rw [bytesAt_frame D.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by omega)]
        exact h.done i (by omega) }

theorem nttP_ok {to : List Instr} (hto : ∀ s, s.gpr .r11 = s₀.gpr .rsi + BitVec.ofNat 64 (1024 * k) → s.gpr .rdx = s₀.gpr .rdx →
    WP isa (.block to) s (One .r11 ep s)) : WP isa (nttP k to) s₀ (ND k ep s₀ k) := by
  have := I.k1
  have := I.k4
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .rsi) fun s1 o1 =>
    WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩))
  have o2 : One .r9 (s1.syms yTbl) s1 (s1.setReg .r9 (s1.syms yTbl)) := Z.one_of ..
  generalize s1.setReg .r9 (s1.syms yTbl) = s2 at o2
  refine (WP.block_append_iff (M := isa) (l₁ := ([yrow .xmm15 0] : List Instr))).mpr (WP.mono (yrow_ok (by decide) (by rw [o2.val, o2.syms])) fun s3' u3' => ?_)
  refine WP.mono (rows_set gCs (by decide) (by decide) (by rw [u3'.gpr, o2.val, u3'.syms, o2.syms])) fun s3 ⟨u3, k3⟩ => ?_
  have g3 : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [u3.gpr, u3'.gpr, o2.keep.gpr (by simpa using h9), o1.keep.gpr (by simpa using h11)]
  have m3 : s3.mem = s₀.mem := by rw [u3.mem, u3'.mem, o2.mem, o1.mem]
  have h3 : NT k ep s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * 0)) 0 0 s3 := {
    keep := ⟨fun r hr => g3 r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [u3.rd, u3'.rd, o2.keep.2.1, o1.keep.2.1], by rw [u3.wr, u3'.wr, o2.keep.2.2, o1.keep.2.2]⟩
    frame := by rw [m3]; exact Frame.refl _ _
    r9 := by rw [u3.gpr, u3'.gpr, o2.val, u3.syms, u3'.syms, o2.syms]
    q := fun e he => by rw [u3.other _ (by decide) e he, u3'.val e he]; exact q_row e he
    rsi := g3 _ (by decide) (by decide)
    rdi := g3 _ (by decide) (by decide)
    rcx := by rw [g3 _ (by decide) (by decide)]; exact (add_ofNat_zero _).symm
    r11 := by rw [u3.gpr, u3'.gpr, o2.keep.gpr (by decide), o1.val]; exact (add_ofNat_zero _).symm
    fac := fun _ h => absurd h (Nat.not_lt_zero _)
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (fun j s => NT k ep s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) j 0 s ∧ Consts gCs s)
    (fun _ _ _ _ o h => ⟨h.1.r10 o, h.2.one o⟩) (fun i hi s h => ns_step I hi h.1 h.2) ⟨h3, k3⟩) fun s4 ⟨h4, _⟩ => ?_)
  refine WP.seq (WP.mono (hto s4 h4.r11 (h4.keep.gpr (by decide))) fun s5 o5 => ?_)
  have h5 : NT k ep s₀ (ep + BitVec.ofNat 64 (1024 * 0)) k 0 s5 := {
    toBase := h4.toBase.one o5 (by decide) (by decide)
    rsi := by rw [o5.keep.gpr (by decide)]; exact h4.rsi
    rdi := by rw [o5.keep.gpr (by decide)]; exact h4.rdi
    rcx := by rw [o5.keep.gpr (by decide)]; exact h4.rcx
    r11 := by rw [o5.val]; exact (add_ofNat_zero _).symm
    fac := by rw [o5.mem]; exact h4.fac
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (fun j => NT k ep s₀ (ep + BitVec.ofNat 64 (1024 * j)) k j) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => ne_step I hi h) h5) fun s6 h6 => ?_)
  refine WP.seq (WP.mono (rows_set dCs (by decide) (by decide) h6.r9) fun s7 ⟨u7, c7⟩ => ?_)
  have h7 := h6.toBase.same u7 (by decide)
  exact r10Loop_ok (by omega) (by omega) (ND k ep s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => nd_step I hi h) {
    keep := h7.keep
    frame := h7.frame.sub fun r hr => ⟨r, List.mem_cons_of_mem _ hr, fun _ h => h⟩
    r9 := h7.r9
    c := c7
    q := h7.q
    rsi := by rw [u7.gpr, h6.rsi, Nat.mul_zero, add_ofNat_zero]
    rdi := by rw [u7.gpr, h6.rdi, Nat.mul_zero, add_ofNat_zero]
    fac := by rw [u7.mem]; exact h6.fac
    wor := by rw [u7.mem]; exact h6.wor
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-! ## A row of `ek` -/

/-- The constants of `rowP`. -/
abbrev eCs : List (XReg × Nat) := tCs ++ pCs 5 6

/-- What `rowP` needs of memory: a row `a` at `A`, `ŝ` at `f`, `ê`'s polynomial `E` at `q` and the output `o`. -/
structure XM (k : Nat) (A f q o : Addr) (a ŝ : List Poly) (E : Poly) (s : State) : Prop where
  k1 : 1 ≤ k
  k4 : k ≤ 4
  la : a.length = k
  ls : ŝ.length = k
  aw : ∀ j < k, ∀ e < 256, (wordAt s.mem (A + BitVec.ofNat 64 (512 * j)) e).toNat = ((a[j]!)[e]!).val
  fw : ∀ j < k, Fac s.mem (f + BitVec.ofNat 64 (1024 * j)) ŝ[j]!
  ew : ∀ e < 256, Rep 8 (wordAt s.mem q e) E[e]!
  ca : Covers [⟨A, 512 * k⟩] (s.rd ++ s.wr)
  cf : Covers [⟨f, 1024 * k⟩] (s.rd ++ s.wr)
  cq : Covers [wR q] (s.rd ++ s.wr)
  co : Covers [⟨o, 384⟩] s.wr
  ao : Region.Disjoint ⟨A, 512 * k⟩ ⟨o, 384⟩
  fo : Region.Disjoint ⟨f, 1024 * k⟩ ⟨o, 384⟩
  qo : Region.Disjoint (wR q) ⟨o, 384⟩

/-- After `i` groups of the row `R`, to `o`, from `σ`. -/
structure XR (o : Addr) (R : Poly) (σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax, .r11] σ s
  syms : s.syms = σ.syms
  c : Consts eCs s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  r11 : s.gpr .r11 = o + BitVec.ofNat 64 (24 * i)
  frame : Frame [⟨o, 384⟩] σ.mem s.mem
  bits : ∀ P < 192 * i, (s.mem (o + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (R[P / 12]!).val.testBit (P % 12)

theorem XR.one {o : Addr} {R : Poly} {σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (u : One .rax v s s') (h : XR o R σ i s) : XR o R σ i s' where
  keep := (h.keep.trans u.keep).mono (by decide)
  syms := u.syms.trans h.syms
  c := h.c.one u
  q := fun e he => (One.wd u _ e he).trans (h.q e he)
  r11 := by rw [u.keep.gpr (by decide)]; exact h.r11
  frame := by rw [u.mem]; exact h.frame
  bits := by rw [u.mem]; exact h.bits

theorem rowP_ok {k : Nat} {A f q o : Addr} {a ŝ : List Poly} {E : Poly} {σ : State} (M : XM k A f q o a ŝ E σ) (hc : Consts eCs σ)
    (hq : ∀ e < 16, wd σ .xmm15 e = 3329#16) (h1 : σ.gpr .rsi = A) (h2 : σ.gpr .r8 = f) (h3 : σ.gpr .rdx = q) (h5 : σ.gpr .r11 = o) :
    WP isa (rowP k) σ (XR o (VG.Spec.MlKem.add (VG.Spec.MlKem.dot a ŝ) E) σ 16) := by
  have := M.k1
  have := M.k4
  have hA : Acc (fun j => a[j]!) (fun j => ŝ[j]!) (VG.Proof.MlKem.X86_64.dotP a ŝ) k :=
    ⟨VG.Proof.MlKem.X86_64.dotP_zero _ _, fun j hj => VG.Proof.MlKem.X86_64.dotP_succ (by rw [M.la]; exact hj) (by rw [M.ls]; exact hj)⟩
  refine axLoop_ok (by decide) (by decide) (by decide) (XR o _ σ) (fun i v s s' o h => h.one o) (fun i hi s h hr => ?_) {
    keep := Keep.refl _ _
    syms := rfl
    c := hc
    q := hq
    r11 := by rw [h5, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    bits := fun _ h => absurd h (Nat.not_lt_zero _) }
  have hr' : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * i) := hr
  have g : ∀ r, r ∉ [Reg.rax, .r11] → s.gpr r = σ.gpr r := fun r hr => h.keep.gpr hr
  rw [show terms (fun j => [yld .xmm0 (ax .rsi (512 * j))]) k ++ sums ++ [.vbinLoad .vpaddw .l256 .xmm0 .xmm0 (ax .rdx 0)] ++ put12 .r11 =
    (terms (fun j => [yld .xmm0 (ax .rsi (512 * j))]) k ++ sums) ++ (([.vbinLoad .vpaddw .l256 .xmm0 .xmm0 (ax .rdx 0)] : List Instr) ++ put12 .r11) from
      List.append_assoc ..]
  refine WP.block_append_iff.mpr (WP.mono (rowW_ok (by omega) (by omega) hi hA hr' (fun j hj => ?_) ?_ (fun j hj => ?_) (h.c.mono fun _ h => List.mem_append_left _ h))
    fun s1 ⟨u1, v1⟩ => ?_)
  · rw [g _ (by decide), h2]
    exact (M.fw j hj).frame h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact M.fo.sub_left (Offset.sub_base _ (by omega))
  · rw [g _ (by decide), h2, h.keep.2.1, h.keep.2.2]; exact M.cf
  · refine ld16_ok hi hr' (by rw [g _ (by decide), h1]) ?_ fun e he => ?_
    · rw [h.keep.2.1, h.keep.2.2]
      exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans M.ca
    · rw [Z.word_keep h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact M.ao.sub_left (Offset.sub_base _ (by omega))) he]
      exact M.aw j hj e he
  rw [VG.Proof.MlKem.X86_64.dotP_full M.la M.ls] at v1
  have ea1 : s1.ea (ax .rdx 0) = q + BitVec.ofNat 64 (2 * (16 * i)) := by
    rw [ea_ax s1 .rdx (w := 1) (i := i) (by rw [u1.gpr]; exact hr'), u1.gpr, g _ (by decide), h3, Nat.zero_add, show 32 * 1 * i = 2 * (16 * i) by omega]
  refine WP.block_append_iff.mpr (wp_addm (by
    rw [ea1, u1.rd, u1.wr, h.keep.2.1, h.keep.2.2]
    exact M.cq _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩) fun s2 u2 => WP.block_nil ?_)
  have S2 : Same tmps s s2 := (u1.trans u2.same).mono (by decide)
  have hout : (⟨o, 384⟩ : Region).Contains (o + BitVec.ofNat 64 (24 * i)) 24 := Offset.contains_base _ (by omega) (by omega)
  have hr2 : s2.gpr .r11 = o + BitVec.ofNat 64 (24 * i) := by rw [S2.gpr, h.r11]
  refine WP.mono (put12_ok (o := .r11) z_rows.2 (y := fun e => (VG.Spec.MlKem.add (VG.Spec.MlKem.dot a ŝ) E)[16 * i + e]!)
    ((h.c.mono fun _ h => List.mem_append_right _ h).same S2 (by decide)) (fun e he => by rw [S2.other _ (by decide) e he]; exact h.q e he) (fun e he => ?_) ?_) fun s3 P => ?_
  · have := rep_add (v1 e he) (M.ew (16 * i + e) (by omega)) (by decide)
    rw [u2.val e he, ea1, u1.mem, wordAt_off, Z.word_keep h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact M.qo) (by omega),
      VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega)]
    exact this.2.2
  · rw [hr2, S2.wr, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, hout⟩).trans M.co
  have fP := P.frame
  have bP := P.bits
  rw [hr2, S2.mem] at fP
  rw [hr2] at bP
  exact ⟨{
    keep := ((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [S2.gpr], S2.rd, S2.wr⟩)).trans P.keep).mono (by decide)
    syms := by rw [P.syms, S2.syms]; exact h.syms
    c := (h.c.same S2 (by decide)).put P (by decide)
    q := fun e he => by rw [P.vec _ (by decide) e he, S2.other _ (by decide) e he]; exact h.q e he
    r11 := by rw [P.ptr, hr2]; exact ptr_step ..
    frame := h.frame.trans (fP.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)
    bits := bits_next hi fP h.bits bP fun e he => zq_one_mul _ }, by rw [P.keep.gpr (by decide), S2.gpr]⟩

/-! ## Key generation -/

section
open KpkeKg (EPz)
open VG.Spec.MlKem (ntt)
open VG.Proof.MlKem (vecAtW matAtW polyAtW vecAtW16_get vecAtW_length)

/-- After `i` rows. -/
structure GR (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep kgRegs s₀ s
  c : Consts eCs s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rsi : s.gpr .rsi = s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))
  r8 : s.gpr .r8 = s₀.gpr .r8
  rdx : s.gpr .rdx = xE L s₀ i
  r11 : s.gpr .r11 = s₀.gpr .rdi + BitVec.ofNat 64 (384 * i)
  frame : Frame [⟨s₀.gpr .rdi, 384 * L.k⟩] σ.mem s.mem
  done : ∀ i' < i, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i')) 384 = Spec.MlKem.encode12 (tH L s₀ i')

theorem GR.r10 {L : Kem} {s₀ σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : GR L s₀ σ i s) : GR L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  c := h.c.one o
  q := fun e he => (One.wd o _ e he).trans (h.q e he)
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

variable {L : Kem} {s₀ : State} (E : EPz L.zl L s₀) (k1 : 1 ≤ L.k) (k4 : L.k ≤ 4 ∧ 9216 ≤ L.zl)
include E k1 k4

theorem gp_start {s : State} (hc : s.gpr .rcx = s₀.gpr .rcx) (hd : s.gpr .rdi = s₀.gpr .rsi) (hs : s.gpr .rsi = s₀.gpr .r8)
    (hm : s.mem = s₀.mem) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) : NIn L.k (xE L s₀ 0) s := by
  have ss : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, L.zl⟩ := Region.sub_prefix (by omega)
  have se : Region.Sub ⟨xE L s₀ 0, 1024 * L.k⟩ ⟨s₀.gpr .r8, L.zl⟩ := Offset.sub_base _ (by omega)
  have cs : Covers [⟨s₀.gpr .rcx, 1024 * L.k⟩] (s₀.rd ++ s₀.wr) := Covers.of_mem (by rw [E.rd, E.wr]; simp)
  exact {
    k1 := k1
    k4 := k4.1
    cr := by rw [hc, hrd, hwr]; exact cs
    cs := by
      rw [hs, hwr, E.wr]; exact cov_one (R := ⟨s₀.gpr .r8, L.zl⟩) (by simp) (contains_pre _ (by omega))
    ce := by
      rw [hwr, E.wr]; exact cov_one (R := ⟨s₀.gpr .r8, L.zl⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    cd := by rw [hd, hwr, E.wr]; exact Covers.of_mem (by simp)
    rs := by rw [hc, hs]; exact E.sX.sub_right ss
    re := by rw [hc]; exact E.sX.sub_right se
    se := by rw [hs]; exact Offset.base_disjoint _ (by omega) (by omega)
    ds := by rw [hd, hs]; exact E.dX.sub_right ss
    de := by rw [hd]; exact E.dX.sub_right se
    red := by rw [hc, hm]; exact E.redS }

omit E in
theorem gs_of {s σ : State} (K : Keep kgRegs s₀ s) (hc : s.gpr .rcx = s₀.gpr .rcx) (hd : s.gpr .rdi = s₀.gpr .rsi) (hs : s.gpr .rsi = s₀.gpr .r8)
    (hm : s.mem = s₀.mem) (D : ND L.k (xE L s₀ 0) s L.k σ) : GS L s₀ σ := by
  have rp : ∀ N, rP s N = rP s₀ N := fun N => by rw [rP, rP, hc, hm]
  have ss : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, L.zl⟩ := Region.sub_prefix (by omega)
  have se : Region.Sub ⟨xE L s₀ 0, 1024 * L.k⟩ ⟨s₀.gpr .r8, L.zl⟩ := Offset.sub_base _ (by omega)
  have f := D.frame
  rw [hm, nW, hd, hs] at f
  exact {
    keep := (K.trans D.keep).mono (by decide)
    frame := f.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ss⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), se⟩
    fac := fun j hj => by
      have := D.fac j hj
      rw [hs, rp] at this
      rw [sH_get hj]; exact this
    wor := fun j hj => by
      have := D.wor j hj
      rw [rp, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at this
      rw [eH_get hj]; exact this
    dk := encV_eq (by rw [sH, List.length_map, vecAtW_length]) fun i hi => by
      have := D.done i hi
      rw [hd, rp] at this
      rw [sH_get hi]; exact this }

theorem gr_mem {σ s : State} {i : Nat} (hi : i < L.k) (G : GS L s₀ σ) (h : GR L s₀ σ i s) :
    XM L.k (s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))) (s₀.gpr .r8) (xE L s₀ i) (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i))
      (vecAtW 16 s₀.mem (s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))) L.k) (sH L s₀) (eH L s₀)[i]! s := by
  have hkk : L.k * i + L.k ≤ L.k * L.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have h16 : L.k * L.k ≤ 16 := Nat.mul_le_mul k4.1 k4.1
  have sA : Region.Sub ⟨s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i)), 512 * L.k⟩ ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩ := Offset.sub_base _ (by omega)
  have sQ : Region.Sub (wR (xE L s₀ i)) ⟨s₀.gpr .r8, L.zl⟩ := Offset.sub_base _ (by omega)
  have sO : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * i), 384⟩ ⟨s₀.gpr .rdi, 384 * L.k⟩ := Offset.sub_base _ (by omega)
  have sF : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, L.zl⟩ := Region.sub_prefix (by omega)
  exact {
    k1 := k1
    k4 := k4.1
    la := vecAtW_length ..
    ls := by rw [sH, List.length_map, vecAtW_length]
    aw := fun j hj e he => by
      have sj : Region.Sub ⟨s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i + j)), 512⟩ ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩ := Offset.sub_base _ (by omega)
      rw [vecAtW16_get _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Z.word_keep h.frame (fun r hr => ?_) he,
        Z.word_keep G.frame (fun r hr => ?_) he]
      · exact VG.Proof.MlKem.polyIsW_toNat ⟨E.redA (L.k * i + j) (by omega), rfl⟩ he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact E.dA.symm.sub_left sj
        · exact E.aX.sub_left sj
      · rw [List.mem_singleton.mp hr]; exact E.cA.symm.sub_left sj
    fw := fun j hj => (G.fac j hj).frame h.frame fun r hr => by
      have sj : Region.Sub (pR (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j))) ⟨s₀.gpr .r8, L.zl⟩ := Offset.sub_base _ (by omega)
      rw [List.mem_singleton.mp hr]; exact E.cX.symm.sub_left sj
    ew := wor_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact E.cX.symm.sub_left sQ) (G.wor i hi)
    ca := by
      rw [h.keep.2.1, E.rd]
      exact cov_one (R := ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    cf := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .r8, L.zl⟩) (by simp) (contains_pre _ (by omega))
    cq := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .r8, L.zl⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    co := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .rdi, 384 * L.k⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    ao := (E.cA.symm.sub_left sA).sub_right sO
    fo := (E.cX.symm.sub_left sF).sub_right sO
    qo := (E.cX.symm.sub_left sQ).sub_right sO }

theorem gr_step {σ : State} {i : Nat} (hi : i < L.k) (G : GS L s₀ σ) {s : State} (h : GR L s₀ σ i s) :
    WP isa (.seq (rowP L.k) (.block [.alu .add .rdx (.imm 1024), .alu .add .rsi (.imm (BitVec.ofNat 32 (512 * L.k)))])) s fun s' =>
      GR L s₀ σ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have sO : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * i), 384⟩ ⟨s₀.gpr .rdi, 384 * L.k⟩ := Offset.sub_base _ (by omega)
  refine WP.seq (WP.mono (rowP_ok (gr_mem E k1 k4 hi G h) h.c h.q h.rsi h.r8 h.rdx h.r11) fun s1 R => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdx (.imm 1024)] : List Instr))).mpr (WP.mono (add_ok s1 .rdx (c := 1024) (by decide)) fun s2 o2 =>
    WP.mono (add_ok s2 .rsi (c := 512 * L.k) (by omega)) fun s4 o4 => ⟨?_, by rw [o4.keep.gpr (by decide), o2.keep.gpr (by decide), R.keep.gpr (by decide)]⟩)
  have m4 : s4.mem = s1.mem := by rw [o4.mem, o2.mem]
  exact {
    keep := (((h.keep.trans R.keep).trans o2.keep).trans o4.keep).mono (by decide)
    c := (R.c.one o2).one o4
    q := fun e he => by rw [One.wd o4 _ e he, One.wd o2 _ e he]; exact R.q e he
    rsi := by rw [o4.val, o2.keep.gpr (by decide), R.keep.gpr (by decide), h.rsi, Nat.mul_succ L.k i, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    r8 := by rw [o4.keep.gpr (by decide), o2.keep.gpr (by decide), R.keep.gpr (by decide)]; exact h.r8
    rdx := by
      rw [o4.keep.gpr (by decide), o2.val, R.keep.gpr (by decide), h.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun n => s₀.gpr .r8 + BitVec.ofNat 64 n) (by omega)
    r11 := by rw [o4.keep.gpr (by decide), o2.keep.gpr (by decide), R.r11]; exact ptr_step ..
    frame := by
      rw [m4]
      exact h.frame.trans (R.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sO⟩)
    done := fun i' hi' => by
      rw [m4]
      by_cases e : i' = i
      · subst e; exact e12_bytes R.bits
      · rw [bytesAt_frame R.frame (fun r hr => ?_) (by omega)]
        · exact h.done i' (by omega)
        · rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega) }

theorem wp_keygen : WP isa (keygen L.k) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeKgK L).post s₀ s' := by
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .rax .rdi) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s1 .rdi .rsi) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rsi (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s2 .rsi .r8) fun s3 o3 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s3 .r8 .rdx) fun s4 o4 =>
    WP.mono (mov_ok s4 .rdx .rax) fun s6 o6 => ?_))))
  have K6 : Keep kgRegs s₀ s6 := ((((o1.keep.trans o2.keep).trans o3.keep).trans o4.keep).trans o6.keep).mono (by decide)
  have m6 : s6.mem = s₀.mem := by rw [o6.mem, o4.mem, o3.mem, o2.mem, o1.mem]
  have hx : s6.gpr .rdx = s₀.gpr .rdi := by
    rw [o6.val, o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.val]
  have hd : s6.gpr .rdi = s₀.gpr .rsi := by
    rw [o6.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.val, o1.keep.gpr (by decide)]
  have hs : s6.gpr .rsi = s₀.gpr .r8 := by
    rw [o6.keep.gpr (by decide), o4.keep.gpr (by decide), o3.val, o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  have h8 : s6.gpr .r8 = s₀.gpr .rdx := by
    rw [o6.keep.gpr (by decide), o4.val, o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  have hc : s6.gpr .rcx = s₀.gpr .rcx := by
    rw [o6.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  refine WP.seq (WP.mono (nttP_ok (gp_start E k1 k4 hc hd hs m6 K6.2.1 K6.2.2) fun s h _ => WP.block_nil ?_) fun σ D => ?_)
  · rw [hs] at h
    exact ⟨h, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩
  have G := gs_of k1 k4 K6 hc hd hs m6 D
  have dr : ∀ r, r ∉ nRegs → σ.gpr r = s6.gpr r := fun r hr => D.keep.gpr hr
  clear o1 o2 o3 o4 o6
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok σ .r11 .rdx) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdx (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s1 .rdx .rsi) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s2 .rax .rsi) fun s4 o4 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rax (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))).mpr
      (WP.mono (sub_ok s4 .rax (c := 1024 * L.k) (by omega)) fun s5 o5 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rsi (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s5 .rsi .r8) fun s6' o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rax)] : List Instr))).mpr (WP.mono (mov_ok s6' .r8 .rax) fun s7 o7 =>
    WP.mono (rows_set eCs (by decide) (by decide) ?_) fun s8 ⟨u8, c8⟩ => ?_))))))
  · rw [o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide), D.r9,
      o7.syms, o6.syms, o5.syms, o4.syms, o2.syms, o1.syms]
  have si : σ.gpr .rsi = s₀.gpr .r8 + BitVec.ofNat 64 (1024 * L.k) := by rw [D.rsi, hs]
  have m8' : s8.mem = σ.mem := by rw [u8.mem, o7.mem, o6.mem, o5.mem, o4.mem, o2.mem, o1.mem]
  have h0 : GR L s₀ σ 0 s8 := {
    keep := (((((((G.keep.trans o1.keep).trans o2.keep).trans o4.keep).trans o5.keep).trans o6.keep).trans o7.keep).trans
      (show Keep [] s7 s8 from ⟨fun r _ => by rw [u8.gpr], u8.rd, u8.wr⟩)).mono (by decide)
    c := c8
    q := fun e he => by
      rw [u8.other _ (by decide) e he, One.wd o7 _ e he, One.wd o6 _ e he, One.wd o5 _ e he, One.wd o4 _ e he, One.wd o2 _ e he, One.wd o1 _ e he]
      exact D.q e he
    rsi := by
      rw [u8.gpr, o7.keep.gpr (by decide), o6.val, o5.keep.gpr (by decide), o4.keep.gpr (by decide), o2.keep.gpr (by decide),
        o1.keep.gpr (by decide), dr _ (by decide), h8, Nat.mul_zero, Nat.mul_zero, add_ofNat_zero]
    r8 := by
      rw [u8.gpr, o7.val, o6.keep.gpr (by decide), o5.val, o4.val, o2.keep.gpr (by decide), o1.keep.gpr (by decide), si, BitVec.add_sub_cancel]
    rdx := by
      rw [u8.gpr, o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o2.val, o1.keep.gpr (by decide), si,
        xE, Nat.add_zero]
    r11 := by
      rw [u8.gpr, o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o2.keep.gpr (by decide), o1.val,
        dr _ (by decide), hx, Nat.mul_zero, add_ofNat_zero]
    frame := by rw [m8']; exact Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (GR L s₀ σ) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => gr_step E k1 k4 hi G h) h0) fun s9 h9 => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h9.keep.gpr ?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (h9.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (G.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · rw [List.mem_singleton.mp hr]; exact E.xC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.xD
      · exact E.xX
  · change bytesAt s9.mem _ _ = _
    exact encV_eq (by simp [VG.Spec.MlKem.addVec, VG.Spec.MlKem.mulMatVec, matAtW, vecAtW]) fun i hi => by
      rw [h9.done i hi]; exact congrArg _ (tH_get hi).symm
  · change bytesAt s9.mem _ _ = _
    rw [bytesAt_frame h9.frame (fun r hr => ?_) (by omega)]
    · exact G.dk
    · rw [List.mem_singleton.mp hr]; exact E.cD.symm

end

/-! ## Key generation a row at a time -/

theorem wp_kgNtt {k : Nat} {s₀ : State} (k1 : 1 ≤ k) (k4 : k ≤ 4) (hp : (kgNttK kgRep k).pre s₀) :
    WP isa (kgNtt k) s₀ fun s' => gprPreserved s₀ s' ∧ (kgNttK kgRep k).post s₀ s' := by
  have E := KgNtt.ep hp
  refine WP.seq (WP.mono (nttP_ok {
    k1 := k1
    k4 := k4
    cr := by rw [E.rd]; exact cov_one (R := ⟨s₀.gpr .rcx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cs := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rsi, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    ce := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rdx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cd := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rdi, 384 * k⟩) (by simp) (Region.contains_self _ _)
    rs := E.sR.symm
    re := E.eR.symm
    se := E.sE
    ds := E.dS
    de := E.dE
    red := E.red } fun s _ h => WP.mono (mov_ok s .r11 .rdx) fun s' o => by rw [h] at o; exact o) fun s D => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => D.keep.gpr ?_, ?_⟩, D.fac, D.wor, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine D.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [E.xD, E.xS, E.xE]
  · exact encV_eq (by rw [List.length_map, VG.Proof.MlKem.vecAtW_length]) fun i hi => by
      rw [EncMulY.vecAtW16_map_get _ _ hi]; exact D.done i hi

theorem wp_kgRow {k : Nat} {s₀ : State} (k1 : 1 ≤ k) (k4 : k ≤ 4) (hp : (kgRowK kgRep k).pre s₀) :
    WP isa (kgRow k) s₀ fun s' => gprPreserved s₀ s' ∧ (kgRowK kgRep k).post s₀ s' := by
  obtain ⟨rd, wr, ka, ks, ke, kz, ae, az, se, sz, ez, xk, xa, xs, xe, xz, nk, na, ns, ne, nz, red, ⟨f, hf⟩, g, hg⟩ := hp
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .rdi) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s1 .r8 .rdx) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdx (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s2 .rdx .rcx) fun s3 o3 =>
    WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)))
  have o4 : One .r9 (s3.syms yTbl) s3 (s3.setReg .r9 (s3.syms yTbl)) := Z.one_of ..
  generalize s3.setReg .r9 (s3.syms yTbl) = s4 at o4
  refine (WP.block_append_iff (M := isa) (l₁ := ([yrow .xmm15 0] : List Instr))).mpr (WP.mono (yrow_ok (by decide) (by rw [o4.val, o4.syms])) fun s5 u5 => ?_)
  refine WP.mono (rows_set eCs (by decide) (by decide) (by rw [u5.gpr, o4.val, u5.syms, o4.syms])) fun s ⟨u6, c⟩ => ?_
  have q : ∀ e < 16, wd s .xmm15 e = 3329#16 := fun e he => by rw [u6.other _ (by decide) e he, u5.val e he]; exact q_row e he
  have K : Keep [.rdx, .r8, .r9, .r11] s₀ s := ((((o1.keep.trans o2.keep).trans o3.keep).trans o4.keep).trans
    (show Keep [] s4 s from ⟨fun r _ => by rw [u6.gpr, u5.gpr], u6.rd.trans u5.rd, u6.wr.trans u5.wr⟩)).mono (by decide)
  have hm : s.mem = s₀.mem := by rw [u6.mem, u5.mem, o4.mem, o3.mem, o2.mem, o1.mem]
  have h11 : s.gpr .r11 = s₀.gpr .rdi := by
    rw [u6.gpr, u5.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.val]
  have h8 : s.gpr .r8 = s₀.gpr .rdx := by rw [u6.gpr, u5.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.val, o1.keep.gpr (by decide)]
  have hdx : s.gpr .rdx = s₀.gpr .rcx := by rw [u6.gpr, u5.gpr, o4.keep.gpr (by decide), o3.val, o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  refine WP.seq (WP.mono (rowP_ok (a := VG.Proof.MlKem.vecAtW 16 s₀.mem (s₀.gpr .rsi) k) (ŝ := (List.range k).map f) (E := g) {
    k1 := k1
    k4 := k4
    la := VG.Proof.MlKem.vecAtW_length ..
    ls := by rw [List.length_map, List.length_range]
    aw := fun j hj e he => by
      rw [hm, VG.Proof.MlKem.vecAtW16_get _ _ hj]
      exact VG.Proof.MlKem.polyIsW_toNat ⟨red j hj, rfl⟩ he
    fw := fun j hj => by
      rw [hm, show ((List.range k).map f)[j]! = f j by simp [hj]]
      exact hf j hj
    ew := by rw [hm]; exact hg
    ca := by rw [K.2.1, rd]; exact cov_one (R := ⟨s₀.gpr .rsi, 512 * k⟩) (by simp) (Region.contains_self _ _)
    cf := by rw [K.2.1, rd]; exact cov_one (R := ⟨s₀.gpr .rdx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cq := by rw [K.2.2, wr]; exact cov_one (R := ⟨s₀.gpr .rcx, 1024⟩) (by simp) (contains_pre _ (by decide))
    co := by rw [K.2.2, wr]; exact cov_one (R := ⟨s₀.gpr .rdi, 384⟩) (by simp) (Region.contains_self _ _)
    ao := ka.symm
    fo := ks.symm
    qo := ke.symm.sub_left (Region.sub_prefix (by decide)) } c q (by rw [K.gpr (by decide)]) h8 hdx h11) fun s' R => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => (K.trans R.keep).gpr ?_, ?_⟩, fun f' g' hf' hg' => ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (R.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)) (by rw [hm])
    rw [List.mem_singleton.mp hr]; exact xk
  · rw [show (List.range k).map f' = (List.range k).map f from List.map_congr_left fun j hj =>
      fac_inj (hf' j (List.mem_range.mp hj)) (hf j (List.mem_range.mp hj)),
      show g' = g from VG.Proof.MlKem.ext_getElem! fun i hi => rep_inj (hg' i hi) (hg i hi)]
    exact e12_bytes R.bits

end VG.Proof.MlKem.X86_64.Y
