module

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on PPC64LE: the rows of a matrix key

Signing and verification with rows (`withRows`) keep their address in `r14`
and their length in `r15`, which is 0 if there are none. Here: the copy of a
part of them to `scratch` (`rowCopy_ok`, `rowCopy_tr`), and the branch on
`r15` (`pieceIte`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE

open VG VG.PPC64LE
open VG.Proof.MlKem.PPC64LE (Lay Kept)
open VG.Impl.MlDsa.PPC64LE (copyW)
open VG.Spec.Sha3 (bytesAt)

/-- `len = 8n` bytes at `off` of the `N` bytes at `c`, in `r14`, which are only read, to `scratch + o`. -/
theorem rowCopy_ok {L : Lay} {Wb : List Nat} {STK : Nat} {s : State} (hs : KeyGen.Site L Wb STK s)
    {c : Addr} {N off o len n : Nat} (hl : 8 * n = len) (h14 : s.gpr .r14 = c) (hr : (⟨c, N⟩ : Region) ∈ s.rd) (hd : (L.buf 0).Disjoint ⟨c, N⟩)
    (ho : off + len ≤ N) (ho31 : off < 2 ^ 31) (hb : o + len ≤ L.size 0) (hb31 : o + len < 2 ^ 31) (h0 : 1 ≤ n) :
    WP isa (copyW (.r14, off) (.r31, o) n) s fun s' =>
      Kept (L.RL [(0, o, len)]) s s' ∧
      bytesAt s'.mem (L.A 0 o) len = bytesAt s.mem (c + BitVec.ofNat 64 off) len := by
  subst hl
  have hS : s.gpr .r14 + BitVec.ofNat 64 off = c + BitVec.ofNat 64 off := by rw [h14]
  have hD : s.gpr .r31 + BitVec.ofNat 64 o = L.A 0 o := by rw [hs.r31]
  have csub : Region.Sub ⟨c + BitVec.ofNat 64 off, 8 * n⟩ ⟨c, N⟩ := Offset.sub_base _ ho
  refine WP.mono (copyW_ok (sb := .r14) (db := .r31) (by decide) (by decide) ho31 (by omega_using [hb31])
    (by omega_using [hb31]) h0
    (Covers.of_sub fun r hr' => by
      rw [List.mem_singleton] at hr'; subst hr'
      exact ⟨⟨c, N⟩, List.mem_append_left _ hr, off, by rw [hS], ho⟩)
    (by rw [hD]; exact Lay.covers (hs.cw 0 hs.w0 (by decide)) hb)
    (by rw [hS, hD]; exact ((hd.sub_left (Lay.R_sub (L := L) (i := 0) hb)).sub_right csub).symm))
    fun s' ⟨k, hb'⟩ => ?_
  rw [hD] at k hb'
  rw [hS] at hb'
  exact ⟨k, hb'⟩

/-- Two runs that agree on the stack pointer, `r14` and `scratch` leak the same. -/
theorem rowCopy_tr {off o len n : Nat} (hl : 8 * n = len) (ho31 : off < 2 ^ 31) (hb31 : o + len < 2 ^ 31) {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr .r14 = y.gpr .r14 ∧ x.gpr .r31 = y.gpr .r31) :
    RelCT isa P (copyW (.r14, off) (.r31, o) n) fun _ _ => True :=
  copyW_tr (by decide) (by decide) (by decide) ho31 (by omega_using [hl, hb31]) (by omega_using [hl, hb31]) hP

/-- A branch on `r15`, which the runs agree on, of the pieces of a function. -/
theorem pieceIte {Pre : State → Prop} {Pub : State → State → Prop} {I J : State → State → Prop}
    (hI : ∀ σ₁ σ₂ x y, Pre σ₁ → Pre σ₂ → Pub σ₁ σ₂ → I σ₁ x → I σ₂ y → x.gpr .r15 = y.gpr .r15) {c₁ c₂ : Prog isa}
    (h₁ : KeyGen.Piece Pre Pub (fun σ s => I σ s ∧ s.gpr .r15 ≠ 0) J c₁)
    (h₂ : KeyGen.Piece Pre Pub (fun σ s => I σ s ∧ s.gpr .r15 = 0) J c₂) :
    KeyGen.Piece Pre Pub I J (.ite (.nonzero .d .r15) c₁ c₂) := by
  refine ⟨fun σ s hp h => WP.ite _ (eval_nonzero s .r15) (fun hb => h₁.ok σ s hp ⟨h, by simpa using hb⟩)
    fun hb => h₂.ok σ s hp ⟨h, by simpa using hb⟩, ?_⟩
  have e3 : ∀ x y, KeyGen.Rel2 Pre Pub I x y → x.gpr .r15 = y.gpr .r15 :=
    fun x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => hI σ₁ σ₂ x y p₁ p₂ pub i₁ i₂
  refine RelCT.ite (fun x y h => by rw [eval_nonzero, eval_nonzero, e3 x y h]) ?_ ?_
  · refine RelCT.mono h₁.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ?_) fun _ _ h => h
    have ex := e3 x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩
    rw [eval_nonzero] at hb
    have hx : x.gpr .r15 ≠ 0 := by simpa using hb
    exact ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, hx⟩, i₂, by rw [← ex]; exact hx⟩
  · refine RelCT.mono h₂.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ?_) fun _ _ h => h
    have ex := e3 x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩
    rw [eval_nonzero] at hb
    have hx : x.gpr .r15 = 0 := by simpa using hb
    exact ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, hx⟩, i₂, by rw [← ex]; exact hx⟩

end VG.Proof.MlDsa.PPC64LE
