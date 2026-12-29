module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Block
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Hybrid
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Lit

/-!
# The doubling's seven products

Each is checked by itself (`Check.lean`), with what it needs of the ones before it.
-/

-- separate module: the kernel's check of the doubling, which builds beside those of `Leaf`
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Impl.Fe58.AArch64.Hyb VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass

/-! ## The checks -/

/-- The registers that point into the area. -/
def dptr : List (Reg × Nat) := [(.x0, 0), (.x24, 512), (.x25, 1024), (.x26, 1536)]
/-- The registers that the code writes. -/
def dreg : List (Nat × Nat) := [(4096, 4112), (4128, 4150), (4201, 4224)]

/-- A check of a segment, which writes `wr`. -/
def dchk (c : List Instr) (pre : List Sp) (wr : List (Nat × Nat)) (post : List Out) : Bool :=
  chk (csts ++ pre) (dptr.map fun x => (x.1, 0, x.2)) [(0, 256)] (wr ++ dreg) c post

kernel_fn dchk

/-- A product of a left factor and a right factor up to `m 2^50`, not finished. -/
def Pd (a m : Nat) : Sp := ⟨kM, a / 8, bd 9 cc ++ bd 9 m⟩

theorem uv_chk : dchk dblUV [El kE pV cc, El kR pU 520, El kS pS cc] [(36, 46), (62, 98)] [⟨Pd pB 520, .f 4 5, x2 1 2⟩, ⟨El kR pG cc, .w 8, x1 3⟩] = true := by
  lit_decide
theorem xg_chk : dchk dblXg [El kE pX cc, El kR pG cc, Pd pB 520, Fr pF 5200] [(10, 36), (98, 134)]
    [⟨Pd pA cc, .f 4 5, x2 1 2⟩, ⟨El kE pV cc, .w 8, ((x1 3).add (x1 2)).sub (x1 4)⟩] = true := by lit_decide
theorem ll_chk : dchk dblLL [El kE pV cc, Pd pA cc] [(62, 82), (196, 206)] [⟨El kS pB cc, .f 4 0, x2 1 1⟩, ⟨Fr pS 5200, .w 1, x1 2⟩] = true := by lit_decide
theorem gg_chk : dchk dblGG [El kR pG cc, El kS pB cc, Fr pS 5200] [(0, 10), (98, 118)]
    [⟨El kS pA cc, .f 4 0, x2 1 1⟩, ⟨El kR pU cc, .w 8, (x1 2).sub (x1 3)⟩] = true := by lit_decide
theorem ld_chk : dchk dblLD [El kE pV cc, El kR pU cc, El kS pA cc, Fr pS 5200] [(62, 98), (144, 170), (206, 216)]
    [⟨Pd pB cc, .f 4 5, x2 1 2⟩, ⟨Fr (pS + 80) 4910, .w 1, x1 3⟩, ⟨El kE pX cc, .w 8, (x1 2 3).add (x1 4)⟩] = true := by lit_decide
theorem zn_chk : dchk dblZN [El kE pZ cc, El kR pN cc, Pd pB cc, Fr (pS + 80) 4910] [(46, 56), (98, 134), (216, 226)]
    [⟨Pd pA cc, .f 4 5, x2 1 2⟩, ⟨Fr pF 5200, .w 1, x1 3⟩, ⟨El kR pN cc, .w 8, (x1 3 2).add (x1 4)⟩] = true := by lit_decide
theorem nn_chk : dchk dblNN [El kR pN cc, El kR pU cc, El kE pV cc, Pd pA cc] [(0, 10), (10, 36), (170, 196), (196, 216)]
    [⟨El kS pS cc, .f 4 0, x2 1 1⟩, ⟨El kE pZ cc, .w 8, x1 4⟩, ⟨El kR pU 520, .w 8, (x1 1).add (x1 2)⟩, ⟨El kE pV cc, .w 8, ((x1 2).add (x1 3)).sub (x1 1)⟩] = true := by
  lit_decide

/-! ## The doubling -/

variable {b : Area} {C : Curve}

/-- What a check gives. -/
theorem seg {c : List Instr} {pre : List Sp} {wr : List (Nat × Nat)} {post : List Out} (h : dchk c pre wr post = true)
    (o : (below 256 (((0, 256) :: wr) ++ dreg) && (wr ++ dreg).all (fun x => Nat.ble x.2 4299) && csts.all (·.off (wr ++ dreg)) && !inR (wr ++ dreg) 4200 &&
      !inR (wr ++ dreg) 4224 && !inR (wr ++ dreg) 4225 && !inR (wr ++ dreg) 4226) = true) {m : M}
    (hp : ∀ x ∈ dptr, m.g x.1 = b.base + BitVec.ofNat 64 x.2) (K : Cst C m) {xs : List (Fe C)} (hl : pre.length = xs.length) (h0 : pre ≠ []) (A : Pre C m pre xs) :
    T b (.block c) m fun m' => Pst C m' (vl (0 :: 0 :: 0 :: 0 :: xs)) post ∧ Kw (wr ++ dreg) m m' ∧ Cst C m' ∧ ∀ x ∈ dptr, m'.g x.1 = b.base + BitVec.ofNat 64 x.2 := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at o
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := o
  refine T.mono (chk_T (n := 256) (Nat.le_trans (by decide) b.le) h (by rw [Bool.and_eq_true]; exact ⟨o1, o2⟩) hp _ (by rw [List.length_append, hl]; exact Nat.add_comm 4 _) (K.pre A h0)) fun m' ⟨h1, h2⟩ => ⟨h1, h2, K.keep h2 o3, fun x hx => ?_⟩
  refine Eq.trans (h2.g x.1 ?_) (hp x hx)
  simp only [dptr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [o4, o5, o6, o7]

/-- What a doubling starts from and leaves: `3 X`, `2 Y`, `Z`, and `U`, `V` and `F` for `3 (X² - Z⁴)`. -/
structure DSt (C : Curve) (m : M) (x y z : Fe C) : Prop where
  hx : Hf C m (El kE pX cc) (3 * x)
  hn : Hf C m (El kR pN cc) (2 * y)
  hz : Hf C m (El kE pZ cc) z
  hs : Hf C m (El kS pS cc) (2 * y * (2 * y))
  ht : ∃ u v f, Hf C m (El kR pU 520) u ∧ Hf C m (El kE pV cc) v ∧ Hf C m (Fr pF 5200) f ∧ u * v - f + 2 * y * (2 * y) = 3 * (x * x - z * z * (z * z))

theorem DSt.keep {C : Curve} {wr : List (Nat × Nat)} {m m' : M} {x y z : Fe C} (S : DSt C m x y z) (K : Kw wr m m')
    (o : [El kE pX cc, El kR pN cc, El kE pZ cc, El kS pS cc, El kR pU 520, El kE pV cc, Fr pF 5200].all (·.off wr) = true) : DSt C m' x y z := by
  have o := List.all_eq_true.mp o
  obtain ⟨u, v, f, h1, h2, h3, h4⟩ := S.ht
  exact ⟨S.hx.keep K (o _ (by simp)), S.hn.keep K (o _ (by simp)), S.hz.keep K (o _ (by simp)), S.hs.keep K (o _ (by simp)),
    u, v, f, h1.keep K (o _ (by simp)), h2.keep K (o _ (by simp)), h3.keep K (o _ (by simp)), h4⟩

/-- The tangent's numerator at the double, from `D`, `N` and `L`. -/
theorem dbl_id {R : Type} [Lean.Grind.CommRing R] {x y z l n d : R} (hl : l = 3 * (x * x - z * z * (z * z))) (hd : d = l * l - 12 * (x * y * y))
    (hn : n = 2 * -(l * (4 * (x * y * y) - (l * l - 8 * (x * y * y))) - 8 * (y * y * (y * y)))) :
    (n + d) * (d + l - n) - l * d + n * n = 3 * ((l * l - 8 * (x * y * y)) * (l * l - 8 * (x * y * y)) - 2 * y * z * (2 * y * z) * (2 * y * z * (2 * y * z))) := by
  have h : 16 * (y * y * (y * y)) * (l - 3 * (x * x - z * z * (z * z))) = 0 := by rw [hl]; grind
  have e : (n + d) * (d + l - n) - l * d + n * n = n * l + d * d := by grind
  rw [e, hn, hd]
  clear hl hd hn e
  grind

/-- What a doubling writes. -/
def dblR : List (Nat × Nat) := [(0, 56), (62, 134), (144, 226), (4096, 4112), (4128, 4150), (4201, 4224)]

theorem dbl_ok {m : M} (hp : ∀ x ∈ dptr, m.g x.1 = b.base + BitVec.ofNat 64 x.2) (K : Cst C m) {x y z : Fe C} (S : DSt C m x y z) :
    T b (.block dblH) m fun m' => (∃ x' y' z', DSt C m' x' y' z' ∧ z' = 2 * y * z ∧ x' = (3 * (x * x - z * z * (z * z))) * (3 * (x * x - z * z * (z * z))) - 8 * (x * y * y) ∧
      y' = -((3 * (x * x - z * z * (z * z))) * (4 * (x * y * y) - x') - 8 * (y * y * (y * y)))) ∧
      Kw dblR m m' ∧ Cst C m' ∧ ∀ x ∈ dptr, m'.g x.1 = b.base + BitVec.ofNat 64 x.2 := by
  obtain ⟨hX, hN, hZ, hS, u, v, f, hU, hV, hF, hl⟩ := S
  unfold dblH
  simp only [List.append_assoc]
  refine T.app (T.mono (seg uv_chk (by decide) hp K (xs := [_, _, _]) rfl (by decide) ⟨hV, hU, hS⟩) fun m1 ⟨⟨hB, hG⟩, k1, K1, p1⟩ => ?_)
  have hB := hB.to (y := v * u) (by ev_f)
  have hG := hG.to (y := 4 * (y * y)) (by ev_f)
  refine T.app (T.mono (seg xg_chk (by decide) p1 K1 (xs := [_, _, _, _]) rfl (by decide) ⟨hX.keep k1 (by decide), hG, hB, hF.keep k1 (by decide)⟩) fun m2 ⟨⟨hA, hV⟩, k2, K2, p2⟩ => ?_)
  have hA := hA.to (y := 12 * (x * y * y)) (by ev_f)
  have hV := hV.to (y := 3 * (x * x - z * z * (z * z))) (by ev_f)
  generalize hq : 3 * (x * x - z * z * (z * z)) = l at *
  obtain ⟨d, hd⟩ : ∃ d, d = l * l - 12 * (x * y * y) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * -(l * (4 * (x * y * y) - (l * l - 8 * (x * y * y))) - 8 * (y * y * (y * y))) := ⟨_, rfl⟩
  refine T.app (T.mono (seg ll_chk (by decide) p2 K2 (xs := [_, _]) rfl (by decide) ⟨hV, hA⟩) fun m3 ⟨⟨hB, hF⟩, k3, K3, p3⟩ => ?_)
  have hB := hB.to (y := l * l) (by ev_f)
  have hF := hF.to (y := 12 * (x * y * y)) (by ev_f)
  have hV := hV.keep k3 (by decide)
  refine T.app (T.mono (seg gg_chk (by decide) p3 K3 (xs := [_, _, _]) rfl (by decide) ⟨(hG.keep k2 (by decide)).keep k3 (by decide), hB, hF⟩) fun m4 ⟨⟨hA, hU⟩, k4, K4, p4⟩ => ?_)
  have hA := hA.to (y := 16 * (y * y * (y * y))) (by ev_f)
  have hU := hU.to (y := d) (by rw [hd]; ev_f)
  have hV := hV.keep k4 (by decide)
  refine T.app (T.mono (seg ld_chk (by decide) p4 K4 (xs := [_, _, _, _]) rfl (by decide) ⟨hV, hU, hA, hF.keep k4 (by decide)⟩) fun m5 ⟨⟨hB, hF, hX⟩, k5, K5, p5⟩ => ?_)
  have hB := hB.to (y := l * d) (by ev_f)
  have hF := hF.to (y := 16 * (y * y * (y * y))) (by ev_f)
  have hX := hX.to (y := 3 * (l * l - 8 * (x * y * y))) (by ev_f)
  have hU := hU.keep k5 (by decide)
  have hV := hV.keep k5 (by decide)
  refine T.app (T.mono (seg zn_chk (by decide) p5 K5 (xs := [_, _, _, _]) rfl (by decide)
    ⟨(((hZ.keep k1 (by decide)).keep k2 (by decide)).keep k3 (by decide)).keep k4 (by decide) |>.keep k5 (by decide),
      (((hN.keep k1 (by decide)).keep k2 (by decide)).keep k3 (by decide)).keep k4 (by decide) |>.keep k5 (by decide), hB, hF⟩) fun m6 ⟨⟨hA, hF, hN⟩, k6, K6, p6⟩ => ?_)
  have hA := hA.to (y := 2 * y * z) (by ev_f)
  have hF := hF.to (y := l * d) (by ev_f)
  have hN := hN.to (y := n) (by ev_f)
  refine T.mono (seg nn_chk (by decide) p6 K6 (xs := [_, _, _, _]) rfl (by decide) ⟨hN, hU.keep k6 (by decide), hV.keep k6 (by decide), hA⟩) fun m7 ⟨⟨hS, hZ, hU, hV⟩, k7, K7, p7⟩ => ?_
  refine ⟨⟨l * l - 8 * (x * y * y), -(l * (4 * (x * y * y) - (l * l - 8 * (x * y * y))) - 8 * (y * y * (y * y))), 2 * y * z,
    ⟨(hX.keep k6 (by decide)).keep k7 (by decide), hn ▸ hN.keep k7 (by decide), hZ.to (by ev_f), hn ▸ hS.to (y := n * n) (by ev_f), _, _, _, hU.to (y := n + d) (by ev_f), hV.to (y := d + l - n) (by ev_f), hF.keep k7 (by decide), ?_⟩,
    rfl, rfl, rfl⟩, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).mono (by decide), K7, p7⟩
  rw [← hn]
  exact dbl_id hq.symm hd hn

end VG.Proof.Fe58.AArch64.Hyb
