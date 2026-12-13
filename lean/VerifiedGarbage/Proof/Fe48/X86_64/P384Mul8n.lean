module

public import VerifiedGarbage.Proof.Fe48.X86_64.Norm
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Mul8n
import VerifiedGarbage.Proof.Framework.KernelRfl

-- separate module: the kernel's checks of mul8n's products, which no change to the comb's proof should repeat
/-!
# P-384 on x86-64 with AVX512_IFMA: the product of limbs that are not carried first

`mul8n` (`Impl/Fe48/X86_64/P384Mul8n.lean`) on `ymm` registers, as each half of
its `zmm` registers runs it (`Wide.lean`): `mul8nY`. Its first part adds `K`,
a multiple of `p`, to each limb, which the check of a carry (`carry_ok`) shows
keeps the numbers modulo `p` and leaves each limb in `[0, 2^52)`; the rest is a
product whose operands are these limbs (`prod_ok`). Its operands' limbs may be
of up to 7 units of `D = 2^48 + 2^45` (`U8`), which is what its results' limbs
are below.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-- The same instruction on `ymm` registers. -/
def narI : Instr → Instr
  | .e5op o => match Wide.narO o with | some o' => .eop o' | none => .e5op o
  | .e5Broadcast d m => .evLoad d m
  | i => i

def biasY : List Instr := biasZ.map narI
def mulY : List Instr := (mulZ ++ carZ).map narI
def mul8nY : List Instr := biasY ++ mulY

/-- `mul8n` on `zmm` registers runs `mul8nY` in each half, whatever the slots. -/
theorem mul8n_nar (g : Wide.Geo) : Wide.nar g mul8nZ = some mul8nY := by
  kernel_rfl

/-- The bounds of the elements that `mul8n` takes and gives. -/
def U8 : Fu := ⟨0, 2 ^ 48 + 2 ^ 45, 7⟩

/-- What an operand's limbs are within. -/
def bO : Nat := 7 * (2 ^ 48 + 2 ^ 45)

/-- The constants at `r10` while `mul8n` runs: `P384.lean`'s, the masks of the two accumulators, and `K`'s rows. -/
def cstM (a b : Nat) : List Nat := kwLit ++ List.replicate 4 a ++ List.replicate 4 b ++ krows

/-- What the checks of `mul8n` take: the constants alone. -/
def parM (a b : Nat) : Par := ⟨.r10, cstM a b, fun _ => 0, 0, [], 0⟩

theorem bias_lo (a b : Nat) : check (parM a b) p (bd 16 (-(bO : Int)) (-2 ^ 63)) (bd 16 bO (2 ^ 63 - 1)) (linR (p - 1) (wds 8) (rg 0 8)) (wds 8) (rg 0 8)
    (ivO + (kb 2 - bO)) (ivO + (kb 0 + bO)) biasY = some () := by
  kernel_rfl

theorem bias_hi (a b : Nat) : check (parM a b) p (bd 16 (-(bO : Int)) (-2 ^ 63)) (bd 16 bO (2 ^ 63 - 1)) (linR (p - 1) (wds 8) (rg 8 8)) (wds 8) (rg 8 8)
    (ivO + (kb 2 - bO)) (ivO + (kb 0 + bO)) biasY = some () := by
  kernel_rfl

theorem mulY_ok (a b : Nat) : check (parM a b) p (bd 16 (kb 2 - bO : Nat) (-2 ^ 63)) (bd 16 (kb 0 + bO : Nat) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 8 8)) (wds 8) (rg 0 8) (ivO - U8.D) (ivO + U8.D) mulY = some () := by
  kernel_rfl

/-- The constants are those of a context's at `r10`. -/
theorem ctxM {P : Par} {a b : Nat} (hP : P.cst = cstM a b) (hcb : P.cb = .r10) {s : State} (hc : Ctx P s) : Ctx (parM a b) s where
  win d hd := absurd hd (by show ¬ d + 32 ≤ 0; omega)
  small := show 0 < 2 ^ 62 by decide
  rd _ d _ _ hd := absurd hd (by show ¬ d + 32 ≤ 0; omega)
  sep _ d _ _ hd := absurd hd (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    have := hc.crd d (by rw [hP]; exact hd)
    rwa [hcb] at this
  csep _ _ _ hz := absurd hz List.not_mem_nil
  cst i hi := by
    have := hc.cst i (by rw [hP]; exact hi)
    rwa [hcb, hP] at this
  cb := show Reg.r10 ≠ .rdi by decide

/-- Code that keeps the memory keeps any part of it. -/
theorem vs_any {a b : Nat} {P : Par} {s₀ s : State} (h : Vs (parM a b) s₀ s) : Vs P s₀ s :=
  ⟨h.eq, fun x _ => h.mem x fun _ hw => absurd hw List.not_mem_nil⟩

theorem cstM_len (a b : Nat) : (cstM a b).length = 50 := by
  simp only [cstM, List.length_append, List.length_replicate]; rfl

/-- `mul8n`'s results: the products, of one unit. -/
theorem mul8n_mulu {P : Par} {a b : Nat} (hP : P.cst = cstM a b) (hcb : P.cb = .r10) (zs : List (Nat × Nat)) :
    Mulu P p 8 8 U8 zs mul8nY where
  cst := by rw [hP, cstM_len]; decide
  ok := by decide
  mul_ok {s₀} hc K x hA hH := by
    have hm := ctxM hP hcb hc
    obtain ⟨hw, hx⟩ := argsu_reg (N := 2) (B := bO) (by decide) rfl (.inr ⟨rfl, rfl⟩) (Nat.le_refl _) hA hH
    unfold mul8nY
    rw [WP.block_append_iff]
    refine WP.mono (wp_and (carry_ok hm hw (by omega) (by decide) (by decide) (bias_lo a b))
      (carry_ok hm hw (by omega) (by decide) (by decide) (bias_hi a b))) fun s₁ ⟨⟨v1, h1⟩, _, h1'⟩ => ?_
    have e0 : kb 2 - bO = 35150012350448 := by decide
    have e1 : kb 0 + bO = 4468449615020024 := by decide
    have w1 : Within 16 ((kb 2 - bO : Nat) : Int) ((kb 0 + bO : Nat) : Int) s₁ := fun r hr k hk => by
      rw [e0, e1]
      by_cases hr' : r < 8
      · have := (h1 k hk).2 r hr'
        rw [Nat.zero_add, e0, e1] at this
        unfold ivO at this; omega
      · have := (h1' k hk).2 (r - 8) (by omega)
        rw [show 8 + (r - 8) = r by omega, e0, e1] at this
        unfold ivO at this; omega
    refine WP.mono (prod_ok (hm.vs (by show 4 ≤ (cstM a b).length; rw [cstM_len]; decide) v1) w1 (by omega) (by decide) (by decide) (mulY_ok a b)) fun s₂ ⟨v2, h2⟩ => ?_
    have v := vs_any (P := { P with zs }) (v1.trans v2)
    refine ⟨vs_any (v1.trans v2), holdsu_prod v hA hH fun k hk => (hdu_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      simp only [U8, ivO] at this ⊢
      omega
    · have e := hx k (by omega)
      rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.mul_zero] at e
      have e' := hx (4 + k) (by omega)
      rw [show (4 + k) / 4 = 1 by omega, show (4 + k) % 4 = k by omega, Nat.mul_one] at e'
      rw [(h2 k hk).1, (h1 k hk).1, (h1' k hk).1, e, e']

end VG.Proof.Fe48.X86_64.P384
