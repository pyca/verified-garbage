module

public import VerifiedGarbage.Impl.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
public import VerifiedGarbage.Proof.MlKem.X86_64.AddSub
meta import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-KEM on x86-64: the constants of 12-bit decoding with AVX2, and steps

What `d12Consts` leaves in `ymm8` to `ymm12` (`consts_ok`, `DC`), which the
check of an encapsulation key uses (`CheckEkAvx2.lean`), and the rules for
single AVX2 instructions that the proofs of ML-KEM and ML-DSA share.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.D12Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha3.X86_64 (WP.cons)
open S4 (shuf0 shuf1 shV maskV qV4 candN cb candV cand_dword LUpd wp_vbin wp_vvar wp_vbcast128 wp_vst256
  GUpd wp_addi' itT itF ext_app2 toNat_dword_ofBytes toNat_and_fff dword_qV4 candN_lt)

/-! ## The masks of the last group -/

def shuf0' : BitVec 128 := 0x80800908808008078080060580800504#128
def shuf1' : BitVec 128 := 0x80800f0e80800e0d80800c0b80800b0a#128

/-- The `vpshufb` mask of lane `l` for the last group. -/
abbrev shuf' (l : Nat) : BitVec 128 := if l = 0 then shuf0' else shuf1'

/-! ## The constants -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_movImm {d : Reg} {v : BitVec 64} (k : ∀ s', GUpd s s' d v → WP isa (.block is) s' Q) :
    WP isa (.block (.movImm64 d v :: is)) s Q :=
  WP.cons rfl (k _ (GUpd.setReg _ _ _))

theorem wp_mov32i {d : Reg} {v : BitVec 32} (k : ∀ s', GUpd s s' d (v.setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (GUpd.setReg _ _ _))

theorem wp_vpbcastd' {d a : XReg}
    (k : ∀ s', LUpd s s' d (fun _ => let v := dword (s.xmm a) 0; ofDwords v v v v) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vpbroadcastd .l256 d a) :: is)) s Q := S4.wp_vpbcastd k

theorem wp_vsh {op : XShiftOp} {d a : XReg} {n : BitVec 8}
    (k : ∀ s', LUpd s s' d (fun l => op.eval (s.lane a l) n) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vshift op .l256 d a n) :: is)) s Q :=
  WP.cons (s' := s.setV .l256 d (op.eval (s.lane a 0) n) (op.eval (s.lane a 1) n)) rfl (k _ (by
    have h := LUpd.setV256 s d (op.eval (s.lane a 0) n) (op.eval (s.lane a 1) n)
    exact ⟨fun l hl => by rw [h.val l hl]; rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl <;> rfl,
      h.other, h.gpr, h.mem, h.rd, h.wr, h.syms⟩))

theorem wp_subi' {d : Reg} {v : BitVec 32}
    (k : ∀ s', GUpd s s' d (s.gpr d - v.signExtend 64) → s'.zf = some (s.gpr d - v.signExtend 64 == 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (GUpd.withFlags _ _ _ _ _ _ _) rfl)

theorem wp_vzu (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vop .vzeroupper :: is)) s Q :=
  WP.cons rfl (k _ rfl rfl rfl rfl)

theorem wp_vmovq {d : XReg} {g : Reg}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then (0 : BitVec 64) ++ s.gpr g else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vmovq d g) :: is)) s Q :=
  WP.cons rfl (k _ (LUpd.setV128 s d _ 0))

theorem wp_vbin128 {op : VBinOp} {d a b : XReg}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then op.sse.eval (s.lane a 0) (s.lane b 0) else 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vbin op .l128 d a b) :: is)) s Q :=
  WP.cons rfl (k _ (LUpd.setV128 s d _ (op.sse.eval (s.lane a 1) (s.lane b 1))))

theorem wp_vpbcastq {d a : XReg}
    (k : ∀ s', LUpd s s' d (fun _ => qword (s.xmm a) 0 ++ qword (s.xmm a) 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vpbroadcastq .l256 d a) :: is)) s Q := by
  refine WP.cons (s' := s.setV .l256 d (qword (s.xmm a) 0 ++ qword (s.xmm a) 0)
    (qword (s.xmm a) 0 ++ qword (s.xmm a) 0)) rfl (k _ ?_)
  have h := LUpd.setV256 s d (qword (s.xmm a) 0 ++ qword (s.xmm a) 0) (qword (s.xmm a) 0 ++ qword (s.xmm a) 0)
  exact ⟨fun l hl => by rw [h.val l hl]; split <;> rfl, h.other, h.gpr, h.mem, h.rd, h.wr, h.syms⟩

end

theorem qword_zero_app (x : BitVec 64) : qword ((0 : BitVec 64) ++ x) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-- `yconst4 r q₀ q₁ q₂ q₃`: the lanes of `ymm r` are `q₁ ++ q₀` and `q₃ ++ q₂`,
when `ytab` holds the constant (which `decide` checks for literals). -/
theorem yconst4_ok {r : XReg} (_hr0 : r ≠ .xmm0) (_hr1 : r ≠ .xmm1) (q₀ q₁ q₂ q₃ : BitVec 64) {is : List Instr}
    {s : State} {Q : State → Prop}
    (k : ∀ s', s'.lane r 0 = (q₁ ++ q₀ : BitVec 128) → s'.lane r 1 = (q₃ ++ q₂ : BitVec 128) →
      (∀ x, x ≠ r → x ≠ .xmm0 → x ≠ .xmm1 → ∀ l < 2, s'.lane x l = s.lane x l) →
      (∀ g, g ≠ .rax → s'.gpr g = s.gpr g) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q)
    (hq : ytab.getD (4 * yfind q₀ q₁ q₂ q₃ ytab) 0 = q₀ ∧ ytab.getD (4 * yfind q₀ q₁ q₂ q₃ ytab + 1) 0 = q₁ ∧
      ytab.getD (4 * yfind q₀ q₁ q₂ q₃ ytab + 2) 0 = q₂ ∧ ytab.getD (4 * yfind q₀ q₁ q₂ q₃ ytab + 3) 0 = q₃ ∧
      4 * yfind q₀ q₁ q₂ q₃ ytab + 4 ≤ ytab.length := by decide +kernel) :
    WP isa (.block (yconst4 r q₀ q₁ q₂ q₃ ++ is)) s Q := by
  simp only [yconst4, List.cons_append, List.nil_append]
  generalize yfind q₀ q₁ q₂ q₃ ytab = i at hq
  obtain ⟨h0, h1, h2, h3, hl⟩ := hq
  have hlen : ytab.length = 8 := rfl
  have u1 := GUpd.setReg s .rax (s.syms "VG_MLKEM_YCONSTS")
  refine WP.cons (s' := s.setReg .rax (s.syms "VG_MLKEM_YCONSTS")) rfl ?_
  generalize s.setReg .rax (s.syms "VG_MLKEM_YCONSTS") = s1 at u1
  have hb : s1.gpr .rax = s1.syms "VG_MLKEM_YCONSTS" := by rw [u1.gpr, u1.syms]
  have ho : (s1.ea (at_ .rax (32 * i)) - s1.syms "VG_MLKEM_YCONSTS").toNat = 8 * (4 * i) := by
    simp only [State.ea, at_, hb, BitVec.ofInt_natCast, VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    omega_arith
  refine S4.wp_vtbl (o := 4 * i) hb ho hl fun s2 u2 => k s2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [u2.val 0 (by decide)]; simp only [ite_true, h0, h1]
  · rw [u2.val 1 (by decide)]
    simp only [Nat.one_ne_zero, ite_false, h2, h3]
  · intro x h1 _ _ l hl
    rw [u2.other x h1 l hl, u1.lane]
  · intro g hg
    rw [u2.gpr, u1.other g hg]
  · rw [u2.mem, u1.mem]
  · rw [u2.rd, u1.rd]
  · rw [u2.wr, u1.wr]

/-- The constants in `ymm8` to `ymm12`. -/
structure DC (s : State) : Prop where
  c8 : ∀ l < 2, s.lane .xmm8 l = S4.shuf l
  c9 : ∀ l < 2, s.lane .xmm9 l = shV
  c10 : ∀ l < 2, s.lane .xmm10 l = maskV
  c11 : ∀ l < 2, s.lane .xmm11 l = qV4
  c12 : ∀ l < 2, s.lane .xmm12 l = shuf' l

/-- `yconst r v`: each doubleword of `ymm r` is `v`. -/
theorem yconst_ok' (r : XReg) (v : BitVec 32) {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', (∀ l < 2, s'.lane r l = ofDwords v v v v) →
      (∀ x, x ≠ r → ∀ l < 2, s'.lane x l = s.lane x l) →
      (∀ g, g ≠ .rax → s'.gpr g = s.gpr g) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q) :
    WP isa (.block (yconst r v ++ is)) s Q := by
  simp only [yconst, List.cons_append, List.nil_append]
  refine wp_mov32i fun s1 u1 => wp_vmovq fun s2 u2 => wp_vpbcastd' fun s3 u3 => k s3 (fun l hl => ?_)
    (fun x hx l hl => ?_) (fun g hg => ?_) ?_ ?_ ?_
  · rw [u3.val l hl]
    have e : dword (s2.xmm r) 0 = v := by
      rw [show s2.xmm r = s2.lane r 0 from rfl, u2.val 0 (by decide), itT rfl, u1.gpr]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
      simp [hi, show i < 64 by omega_arith]
    simp only [e]
  · rw [u3.other x hx l hl, u2.other x hx l hl, u1.lane]
  · rw [u3.gpr, u2.gpr, u1.other g hg]
  · rw [u3.mem, u2.mem, u1.mem]
  · rw [u3.rd, u2.rd, u1.rd]
  · rw [u3.wr, u2.wr, u1.wr]

theorem consts_ok {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', DC s' → (∀ g, g ≠ .rax → s'.gpr g = s.gpr g) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q) :
    WP isa (.block (d12Consts ++ is)) s Q := by
  simp only [d12Consts, List.append_assoc, List.cons_append, List.nil_append]
  refine yconst4_ok (by decide) (by decide) _ _ _ _ fun s1 a1 b1 o1 g1 m1 r1 w1 =>
    yconst4_ok (by decide) (by decide) _ _ _ _ fun s2 a2 b2 o2 g2 m2 r2 w2 =>
    wp_movImm fun s3 u3 => wp_vmovq fun s4 u4 => wp_vpbcastq fun s5 u5 =>
    yconst_ok' _ _ fun s6 a6 o6 g6 m6 r6 w6 => yconst_ok' _ _ fun s7 a7 o7 g7 m7 r7 w7 =>
    k s7 ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩ (fun g hg => ?_) ?_ ?_ ?_
  · rw [o7 _ (by decide) l hl, o6 _ (by decide) l hl, u5.other _ (by decide) l hl, u4.other _ (by decide) l hl,
      u3.lane, o2 _ (by decide) (by decide) (by decide) l hl]
    rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl
    · rw [a1]; rfl
    · rw [b1]; rfl
  · rw [o7 _ (by decide) l hl, o6 _ (by decide) l hl, u5.val l hl]
    have e : s4.xmm .xmm9 = (0 : BitVec 64) ++ 0x0000000400000000#64 := by
      rw [show s4.xmm .xmm9 = s4.lane .xmm9 0 from rfl, u4.val 0 (by decide), itT rfl, u3.gpr]; rfl
    rw [e, qword_zero_app]; rfl
  · rw [o7 _ (by decide) l hl, a6 l hl]; rfl
  · rw [a7 l hl]; rfl
  · rw [o7 _ (by decide) l hl, o6 _ (by decide) l hl, u5.other _ (by decide) l hl, u4.other _ (by decide) l hl,
      u3.lane]
    rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl
    · rw [a2]; rfl
    · rw [b2]; rfl
  · rw [g7 g hg, g6 g hg, u5.gpr, u4.gpr, u3.other g hg, g2 g hg, g1 g hg]
  · rw [m7, m6, u5.mem, u4.mem, u3.mem, m2, m1]
  · rw [r7, r6, u5.rd, u4.rd, u3.rd, r2, r1]
  · rw [w7, w6, u5.wr, u4.wr, u3.wr, w2, w1]

theorem DC.lupd {s s' : State} (h : DC s) {d : XReg} {v : Nat → BitVec 128} (hu : LUpd s s' d v)
    (hd : d = .xmm0 ∨ d = .xmm1) : DC s' := by
  have e : ∀ r, r = XReg.xmm8 ∨ r = .xmm9 ∨ r = .xmm10 ∨ r = .xmm11 ∨ r = .xmm12 →
      ∀ l < 2, s'.lane r l = s.lane r l := fun r hr l hl => hu.other r (by
    rcases hd with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) l hl
  exact ⟨fun l hl => by rw [e _ (by simp) l hl, h.c8 l hl], fun l hl => by rw [e _ (by simp) l hl, h.c9 l hl],
    fun l hl => by rw [e _ (by simp) l hl, h.c10 l hl], fun l hl => by rw [e _ (by simp) l hl, h.c11 l hl],
    fun l hl => by rw [e _ (by simp) l hl, h.c12 l hl]⟩

theorem DC.gupd {s s' : State} (h : DC s) (hl : ∀ x l, s'.lane x l = s.lane x l) : DC s' :=
  ⟨fun l h' => by rw [hl, h.c8 l h'], fun l h' => by rw [hl, h.c9 l h'], fun l h' => by rw [hl, h.c10 l h'],
    fun l h' => by rw [hl, h.c11 l h'], fun l h' => by rw [hl, h.c12 l h']⟩

end VG.Proof.MlKem.X86_64.D12Y

