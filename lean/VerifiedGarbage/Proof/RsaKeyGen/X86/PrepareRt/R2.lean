module

public import VerifiedGarbage.Impl.RsaKeyGen.X86.PrepareRt
public import VerifiedGarbage.Proof.RsaKeyGen.X86.PreparedR2
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Mont.X86.PowerStep
import VerifiedGarbage.Proof.RsaKeyGen.X86.WitnessRt.Blocks
import VerifiedGarbage.Proof.MillerRabin.X86.Copy
public import VerifiedGarbage.Proof.RsaKeyGen.X86.PreparedR2State
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops
import VerifiedGarbage.Proof.Mont.X86.Instr
public import VerifiedGarbage.Proof.MillerRabin.X86.WorkspaceFrame
import VerifiedGarbage.Proof.Framework.X86.AllocFrame
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.RsaKeyGen.X86.FilterStack
import VerifiedGarbage.Proof.RsaKeyGen.X86.WorkspaceDisjoint
import VerifiedGarbage.Proof.Bignum.MemoryFrame
public import VerifiedGarbage.Proof.MillerRabin.X86.Context
public import VerifiedGarbage.Proof.MillerRabin.X86.Modulus
public import VerifiedGarbage.Proof.RsaKeyGen.X86.SieveStack
public import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops2
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Power

/-! ### `RsaKeyGen.X86.PrepareRt.Doubles`, which this module and modules that import it used -/

section

/-! ### `RsaKeyGen.X86.PrepareRt.Double`, which this module and modules that import it used -/

section

/-! ### `RsaKeyGen.X86.PrepareRt.DoubleMath`, which only this module used -/

section

/-! # One doubling of a residue: the sum where it is below the modulus, else the difference -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.PrepareRt

/-- `S = L + B carry = 2 T`, and `D + M = L + B c1` (`D`, `c1` the
difference and borrow of `L − M`): selecting `L` when `carry < c1`, else
`D`, gives `2 T mod M`. -/
theorem double_mod {B M T L D : Nat} {carry c1 : Nat} (hM : M < B) (hT : T < M) (carry1 : carry ≤ 1)
    (c11 : c1 ≤ 1) (hD : D < B) (sum : L + B * carry = T + T) (diff : D + M = L + B * c1) :
    (if carry < c1 then L else D) = (T + T) % M := by
  have hc : carry = 0 ∨ carry = 1 := by omega_using [carry1]
  have hb : c1 = 0 ∨ c1 = 1 := by omega_using [c11]
  by_cases hS : T + T < M
  · rw [Nat.mod_eq_of_lt hS]
    rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;> simp <;> omega_arith
  · rw [Nat.mod_eq_sub_mod (by omega_using [hS]), Nat.mod_eq_of_lt (by omega_using [hT])]
    rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;> simp <;> omega_arith

end VG.Proof.RsaKeyGen.X86.PrepareRt

end

end


/-! # One doubling of array 6 modulo the candidate, inside the doublings' frame

`esi`, `ebx` and `edi` walk arrays 2, 0 and 6; the workspace pointer, saved
at the frame's base, is read back before the next pointers and at the end. -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.PrepareRt
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.MillerRabin.X86
open VG.Impl.RsaKeyGen.X86.PrepareRt
open VG.Proof.RsaKeyGen.X86.Sieve (StackContext)

/-- Where a doubling writes: the sum with its carry, and array 6. -/
def doubleRanges (g : Geometry) : List (Nat × Nat) := [(g.array 2, 4 * g.words + 4), (g.array 6, 4 * g.words)]

/-- A context back once `edi` is: the header is outside what changed. -/
theorem Context.restore {g : Geometry} {s t : State} (C : Context g s) (wr : t.wr = s.wr)
    (edi : t.gpr .edi = s.gpr .edi) {rs : List (Nat × Nat)} (O : Outs g.W rs s.mem t.mem)
    (above : ∀ r ∈ rs, 256 ≤ r.1) : Context g t := by
  have word {d : Nat} (fit : d + 4 ≤ 256) : w32 t.mem g.W d = w32 s.mem g.W d :=
    congrArg BitVec.toNat (Mem.readW_congr fun i hi => O _ fun r mem => by
      have := above r mem
      rw [ofs_off g.W (by omega_using [fit, hi])]; omega_using [fit, hi, this])
  refine ⟨⟨wr ▸ C.ws.wr, C.ws.nowrap⟩, by rw [PtrAt, edi]; exact C.base, ?_, ?_, ?_⟩
  · rw [word (by decide)]; exact C.width
  · rw [word (by decide)]; exact C.stride
  · intro j index
    rw [word (by omega_using [index])]; exact C.pointers j index

open VG.Proof.Bignum.X86.PublicRt in
/-- `PublicRt.doubleLoop_ok` through `esi`. -/
theorem doubleLoopS_ok {t₀ : State} {W : Addr} {L : Nat} (hw : Ws t₀ W L) {x a N : Nat} (hN : 0 < N)
    (hx : x + 4 * N ≤ L) (ha : a + 4 * N ≤ L) (hxa : a + 4 * N ≤ x ∨ x + 4 * N ≤ a)
    (hebx : PtrAt t₀ W .ebx x) (hesi : PtrAt t₀ W .esi a)
    (hedx : (t₀.gpr .edx).toNat = 4 * N) (hecx : t₀.gpr .ecx = cmask false) :
    WP isa doubleLoop t₀
      fun u => Outside W a (4 * N) t₀.mem u.mem ∧ PtrAt u W .esi (a + 4 * N) ∧
        (∃ c : Bool, u.gpr .ecx = cmask c ∧
          val32 u.mem W a N + 2 ^ (32 * N) * c.toNat = val32 t₀.mem W x N + val32 t₀.mem W x N) ∧
        Keeps [.eax, .ebx, .ecx, .edx, .esi] t₀ u := by
  have hn := hw.nowrap
  unfold doubleLoop
  refine WP.mono (countLoop hN (fun j t => Keeps [.eax, .ebx, .ecx, .edx, .esi] t₀ t ∧
      PtrAt t W .ebx (x + 4 * j) ∧ PtrAt t W .esi (a + 4 * j) ∧ (t.gpr .edx).toNat = 4 * (N - j) ∧
      Outside W a (4 * j) t₀.mem t.mem ∧ ∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem W a j + 2 ^ (32 * j) * c.toNat = val32 t₀.mem W x j + val32 t₀.mem W x j) ?_
    ⟨Keeps.refl _ _, by simpa using hebx, by simpa using hesi, by simpa using hedx, Outside.refl _ _ _ _,
      false, hecx, by simp [val32]⟩) fun u ⟨K, _, esi, _, O, V⟩ => ⟨O, esi, V, K⟩
  rintro j t hj ⟨Kt, ebx, esi, edx, O, c, ec, V⟩
  obtain ht := hw.of_keeps Kt
  obtain xw : w32 t.mem W (x + 4 * j) = w32 t₀.mem W (x + 4 * j) :=
    O.w32 (by omega_using [hxa, hj]) (by omega_using [hx, hj, hn])
  refine wp_movS (readSrc_ptr ht ebx (d := 0) (by omega_using [hx, hj])) fun s₁ u₁ _ => ?_
  refine wp_carry (by rw [u₁.other _ (by decide), ec]) fun s₂ u₂ c₂ => ?_
  refine wp_adcS rfl c₂ fun s₃ u₃ c₃ => ?_
  obtain K₃ : Keeps [.eax, .ecx] t s₃ := ((u₁.keeps.mono (by decide)).widen u₂.keeps).widen u₃.keeps
  obtain ht₃ := ht.of_keeps K₃
  obtain esi₃ : PtrAt s₃ W .esi (a + 4 * j) := by rw [PtrAt, K₃.1 _ (by decide)]; exact esi
  refine wp_storeS (ea_ptr ht₃ esi₃ (d := 0) (by omega_using [ha, hj]))
    (ws_write ht₃ (y := a + 4 * j + 0) (n := 4) (by omega_using [ha, hj])) fun s₄ m₄ => ?_
  refine wp_sbb_self (by rw [m₄.cf]; exact c₃) fun s₅ u₅ => ?_
  refine wp_addS rfl fun s₆ u₆ _ => wp_addS rfl fun s₇ u₇ _ => wp_subZ rfl fun s₈ u₈ z₈ => WP.block_nil ?_
  obtain ⟨c₁, c₂'⟩ := count_zf edx hj
  obtain K₅ : Keeps [.eax, .ecx] t s₅ := (K₃.widen (m₄.keeps [])).widen u₅.keeps
  obtain r₅ : ∀ r, r = .ebx ∨ r = .esi ∨ r = .edx → s₅.gpr r = t.gpr r := by
    intro r hr; apply K₅.1; rcases hr with rfl | rfl | rfl <;> decide
  obtain eax₂ : s₂.gpr .eax = t.mem.readW (off W (x + 4 * j)) 32 := by
    rw [u₂.other _ (by decide), u₁.gpr, Nat.add_zero]
  obtain m₃ : s₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have xw' : (t.mem.readW (off W (x + 4 * j)) 32).toNat = w32 t₀.mem W (x + 4 * j) := xw
  refine ⟨⟨Kt.trans ((((K₅.mono (by decide)).widen u₆.keeps).widen u₇.keeps).widen u₈.keeps), ?_, ?_, ?_, ?_,
    decide (2 ^ 32 ≤ (s₂.gpr .eax).toNat + (s₂.gpr .eax).toNat + c.toNat), ?_, ?_⟩, ?_⟩
  · rw [PtrAt, u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, r₅ _ (.inl rfl)]; exact ptr4 ebx
  · rw [PtrAt, u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), r₅ _ (.inr (.inl rfl))]; exact ptr4 esi
  · rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), r₅ _ (.inr (.inr rfl))]; exact c₁
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, m₄.mem, m₃, Nat.add_zero]
    exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [ha, hj, hn])).mono (by omega_using []) (by omega_using []))
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr]
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, m₄.mem, m₃, Nat.add_zero, val32_store hn (by omega_using [ha, hj]),
      val32_succ t₀.mem W x, pow32_succ, u₃.gpr]
    obtain h := adc_rel (s₂.gpr .eax) (s₂.gpr .eax) c
    rw [eax₂, xw'] at h ⊢
    exact chain_add_step V h
  · rw [z₈, u₇.other _ (by decide), u₆.other _ (by decide), r₅ _ (.inr (.inr rfl)), c₂']

open VG.Proof.Bignum.X86.PublicRt in
/-- `PublicRt.reduceLoop_ok` through `esi`. -/
theorem reduceLoopS_ok {t₀ : State} {W : Addr} {L : Nat} (hw : Ws t₀ W L) {a m d N : Nat} (hN : 0 < N)
    (ha : a + 4 * N ≤ L) (hm : m + 4 * N ≤ L) (hd : d + 4 * N ≤ L)
    (hda : d ≤ a ∨ a + 4 * N ≤ d) (hdm : d ≤ m ∨ m + 4 * N ≤ d)
    (hesi : PtrAt t₀ W .esi a) (hebx : PtrAt t₀ W .ebx m) (hedi : PtrAt t₀ W .edi d)
    (hedx : (t₀.gpr .edx).toNat = 4 * N) (hecx : t₀.gpr .ecx = cmask false) :
    WP isa reduceLoop t₀
      fun u => Outside W d (4 * N) t₀.mem u.mem ∧ PtrAt u W .esi (a + 4 * N) ∧
        (∃ c : Bool, u.gpr .ecx = cmask c ∧
          val32 u.mem W d N + val32 t₀.mem W m N = val32 t₀.mem W a N + 2 ^ (32 * N) * c.toNat) ∧
        Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] t₀ u := by
  have hn := hw.nowrap
  unfold reduceLoop
  refine WP.mono (countLoop hN (fun j t => Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] t₀ t ∧
      PtrAt t W .esi (a + 4 * j) ∧ PtrAt t W .ebx (m + 4 * j) ∧ PtrAt t W .edi (d + 4 * j) ∧
      (t.gpr .edx).toNat = 4 * (N - j) ∧ Outside W d (4 * j) t₀.mem t.mem ∧ ∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem W d j + val32 t₀.mem W m j = val32 t₀.mem W a j + 2 ^ (32 * j) * c.toNat) ?_
    ⟨Keeps.refl _ _, by simpa using hesi, by simpa using hebx, by simpa using hedi, by simpa using hedx,
      Outside.refl _ _ _ _, false, hecx, by simp [val32]⟩) fun u ⟨K, esi, _, _, _, O, V⟩ => ⟨O, esi, V, K⟩
  rintro j t hj ⟨Kt, esi, ebx, edi, edx, O, c, ec, V⟩
  obtain ht := hw.of_keeps Kt
  obtain aw : w32 t.mem W (a + 4 * j) = w32 t₀.mem W (a + 4 * j) :=
    O.w32 (by omega_using [hda, hj]) (by omega_using [ha, hj, hn])
  obtain mw : w32 t.mem W (m + 4 * j) = w32 t₀.mem W (m + 4 * j) :=
    O.w32 (by omega_using [hdm, hj]) (by omega_using [hm, hj, hn])
  refine wp_movS (readSrc_ptr ht esi (d := 0) (by omega_using [ha, hj])) fun s₁ u₁ _ => ?_
  refine wp_carry (by rw [u₁.other _ (by decide), ec]) fun s₂ u₂ c₂ => ?_
  obtain K₂ : Keeps [.eax, .ecx] t s₂ := (u₁.keeps.mono (by decide)).widen u₂.keeps
  obtain ht₂ := ht.of_keeps K₂
  obtain ebx₂ : PtrAt s₂ W .ebx (m + 4 * j) := by rw [PtrAt, K₂.1 _ (by decide)]; exact ebx
  refine wp_sbbS (readSrc_ptr ht₂ ebx₂ (d := 0) (by omega_using [hm, hj])) c₂ fun s₃ u₃ c₃ => ?_
  obtain K₃ : Keeps [.eax, .ecx] t s₃ := K₂.widen u₃.keeps
  obtain ht₃ := ht.of_keeps K₃
  obtain edi₃ : PtrAt s₃ W .edi (d + 4 * j) := by rw [PtrAt, K₃.1 _ (by decide)]; exact edi
  refine wp_storeS (ea_ptr ht₃ edi₃ (d := 0) (by omega_using [hd, hj]))
    (ws_write ht₃ (y := d + 4 * j + 0) (n := 4) (by omega_using [hd, hj])) fun s₄ m₄ => ?_
  refine wp_sbb_self (by rw [m₄.cf]; exact c₃) fun s₅ u₅ => ?_
  refine wp_addS rfl fun s₆ u₆ _ => wp_addS rfl fun s₇ u₇ _ => wp_addS rfl fun s₈ u₈ _ => ?_
  refine wp_subZ rfl fun s₉ u₉ z₉ => WP.block_nil ?_
  obtain ⟨c₁, c₂'⟩ := count_zf edx hj
  obtain K₅ : Keeps [.eax, .ecx] t s₅ := (K₃.widen (m₄.keeps [])).widen u₅.keeps
  obtain r₅ : ∀ r, r = .esi ∨ r = .ebx ∨ r = .edi ∨ r = .edx → s₅.gpr r = t.gpr r := by
    intro r hr; apply K₅.1; rcases hr with rfl | rfl | rfl | rfl <;> decide
  obtain m₂ : s₂.mem = t.mem := by rw [u₂.mem, u₁.mem]
  obtain eax₂ : (s₂.gpr .eax).toNat = w32 t₀.mem W (a + 4 * j) := by
    rw [u₂.other _ (by decide), u₁.gpr, Nat.add_zero, ← aw]
  obtain src₂ : (s₂.mem.readW (off W (m + 4 * j + 0)) 32).toNat = w32 t₀.mem W (m + 4 * j) := by
    rw [m₂, Nat.add_zero, ← mw]
  refine ⟨⟨Kt.trans ((((K₅.mono (by decide)).widen u₆.keeps).widen u₇.keeps |>.widen u₈.keeps).widen u₉.keeps),
    ?_, ?_, ?_, ?_, ?_, decide ((s₂.gpr .eax).toNat < (s₂.mem.readW (off W (m + 4 * j + 0)) 32).toNat + c.toNat),
    ?_, ?_⟩, ?_⟩
  · rw [PtrAt, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr,
      r₅ _ (.inl rfl)]; exact ptr4 esi
  · rw [PtrAt, u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide),
      r₅ _ (.inr (.inl rfl))]; exact ptr4 ebx
  · rw [PtrAt, u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
      r₅ _ (.inr (.inr (.inl rfl)))]; exact ptr4 edi
  · rw [u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      r₅ _ (.inr (.inr (.inr rfl)))]; exact c₁
  · rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, m₄.mem, u₃.mem, m₂, Nat.add_zero]
    exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [hd, hj, hn])).mono (by omega_using []) (by omega_using []))
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr]
  · rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, m₄.mem, u₃.mem, m₂, Nat.add_zero,
      val32_store hn (by omega_using [hd, hj]), val32_succ t₀.mem W m, val32_succ t₀.mem W a, pow32_succ, u₃.gpr]
    obtain h := sbb_rel (s₂.gpr .eax) (s₂.mem.readW (off W (m + 4 * j + 0)) 32) c
    rw [eax₂, src₂] at h
    rw [eax₂, show (t.mem.readW (off W (m + 4 * j + 0)) 32).toNat = w32 t₀.mem W (m + 4 * j) by
      rw [← m₂]; exact src₂]
    exact chain_sub_step V h
  · rw [z₉, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      r₅ _ (.inr (.inr (.inr rfl))), c₂']

open VG.Proof.Bignum.X86.PublicRt in
/-- `PublicRt.selectLoop_ok` through `esi`. -/
theorem selectLoopS_ok {t₀ : State} {W : Addr} {L : Nat} (hw : Ws t₀ W L) {x d N : Nat} (k : Bool) (hN : 0 < N)
    (hx : x + 4 * N ≤ L) (hd : d + 4 * N ≤ L) (hdx : d + 4 * N ≤ x ∨ x + 4 * N ≤ d)
    (hesi : PtrAt t₀ W .esi x) (hebx : PtrAt t₀ W .ebx d)
    (hedi : (t₀.gpr .edi).toNat = 4 * N) (hecx : t₀.gpr .ecx = cmask k) :
    WP isa selectLoop t₀
      fun u => Outside W d (4 * N) t₀.mem u.mem ∧
        val32 u.mem W d N = (if k then val32 t₀.mem W x N else val32 t₀.mem W d N) ∧
        PtrAt u W .ebx (d + 4 * N) ∧ Keeps [.eax, .ebx, .edx, .esi, .edi] t₀ u := by
  have hn := hw.nowrap
  unfold selectLoop
  refine WP.mono (countLoop hN (fun j t => Keeps [.eax, .ebx, .edx, .esi, .edi] t₀ t ∧
      PtrAt t W .esi (x + 4 * j) ∧ PtrAt t W .ebx (d + 4 * j) ∧ (t.gpr .edi).toNat = 4 * (N - j) ∧
      Outside W d (4 * j) t₀.mem t.mem ∧
      val32 t.mem W d j = (if k then val32 t₀.mem W x j else val32 t₀.mem W d j)) ?_
    ⟨Keeps.refl _ _, by simpa using hesi, by simpa using hebx, by simpa using hedi, Outside.refl _ _ _ _,
      by cases k <;> rfl⟩) fun u ⟨K, _, P, _, O, V⟩ => ⟨O, V, P, K⟩
  rintro j t hj ⟨Kt, esi, ebx, edi, O, V⟩
  obtain ht := hw.of_keeps Kt
  obtain ecx : t.gpr .ecx = cmask k := by rw [Kt.1 _ (by decide)]; exact hecx
  obtain xw : w32 t.mem W (x + 4 * j) = w32 t₀.mem W (x + 4 * j) :=
    O.w32 (by omega_using [hdx, hj]) (by omega_using [hx, hj, hn])
  obtain dw : w32 t.mem W (d + 4 * j) = w32 t₀.mem W (d + 4 * j) :=
    O.w32 (by omega_using []) (by omega_using [hd, hj, hn])
  refine wp_movS (readSrc_ptr ht ebx (d := 0) (by omega_using [hd, hj])) fun s₁ u₁ _ => ?_
  obtain ht₁ := ht.of_keeps u₁.keeps
  obtain esi₁ : PtrAt s₁ W .esi (x + 4 * j) := by rw [PtrAt, u₁.other _ (by decide)]; exact esi
  refine wp_movS (readSrc_ptr ht₁ esi₁ (d := 0) (by omega_using [hx, hj])) fun s₂ u₂ _ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₃ u₃ => ?_
  refine wp_logicS (.inl rfl) rfl fun s₄ u₄ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₅ u₅ => ?_
  obtain K₅ : Keeps [.eax, .edx] t s₅ :=
    (((u₁.keeps.mono (by decide)).widen u₂.keeps).widen u₃.keeps |>.widen u₄.keeps).widen u₅.keeps
  obtain ht₅ := ht.of_keeps K₅
  obtain ebx₅ : PtrAt s₅ W .ebx (d + 4 * j) := by rw [PtrAt, K₅.1 _ (by decide)]; exact ebx
  refine wp_storeS (ea_ptr ht₅ ebx₅ (d := 0) (by omega_using [hd, hj]))
    (ws_write ht₅ (y := d + 4 * j + 0) (n := 4) (by omega_using [hd, hj])) fun s₆ m₆ => ?_
  refine wp_addS rfl fun s₇ u₇ _ => wp_addS rfl fun s₈ u₈ _ => wp_subZ rfl fun s₉ u₉ z₉ => WP.block_nil ?_
  obtain ⟨c₁, c₂⟩ := count_zf edi hj
  obtain r₆ : ∀ r, r = .esi ∨ r = .ebx ∨ r = .edi → s₆.gpr r = t.gpr r := by
    intro r hr; rw [m₆.gpr]; apply K₅.1; rcases hr with rfl | rfl | rfl <;> decide
  obtain mem₅ : s₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain ecx₃ : s₃.gpr .ecx = t.gpr .ecx := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  obtain eax₅ : s₅.gpr .eax = t.mem.readW (off W (d + 4 * j)) 32 ^^^
      ((t.mem.readW (off W (x + 4 * j)) 32 ^^^ t.mem.readW (off W (d + 4 * j)) 32) &&&
        (if k then BitVec.allOnes 32 else 0)) := by
    rw [u₅.gpr, u₄.other _ (by decide), u₄.gpr, ecx₃, ecx, u₃.other _ (by decide), u₃.gpr,
      u₂.other _ (by decide), u₂.gpr, u₁.gpr, u₁.mem, Nat.add_zero, Nat.add_zero]
    rfl
  rw [select_val] at eax₅
  refine ⟨⟨Kt.trans ((((K₅.mono (by decide)).widen (m₆.keeps [])).widen u₇.keeps |>.widen u₈.keeps).widen u₉.keeps),
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [PtrAt, u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, r₆ _ (.inl rfl)]; exact ptr4 esi
  · rw [PtrAt, u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), r₆ _ (.inr (.inl rfl))]; exact ptr4 ebx
  · rw [u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), r₆ _ (.inr (.inr rfl))]; exact c₁
  · rw [u₉.mem, u₈.mem, u₇.mem, m₆.mem, mem₅, Nat.add_zero]
    exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [hd, hj, hn])).mono (by omega_using []) (by omega_using []))
  · rw [u₉.mem, u₈.mem, u₇.mem, m₆.mem, mem₅, Nat.add_zero, val32_store hn (by omega_using [hd, hj]), V, eax₅,
      val32_succ t₀.mem W x, val32_succ t₀.mem W d]
    have xw' : (t.mem.readW (off W (x + 4 * j)) 32).toNat = w32 t₀.mem W (x + 4 * j) := xw
    have dw' : (t.mem.readW (off W (d + 4 * j)) 32).toNat = w32 t₀.mem W (d + 4 * j) := dw
    cases k
    · simp only [Bool.false_eq_true, ite_false, dw']
    · simp only [ite_true, xw']
  · rw [z₉, u₈.other _ (by decide), u₇.other _ (by decide), r₆ _ (.inr (.inr rfl)), c₂]

/-- `ebx` at array 6, `esi` at array 2, `edx` their octets and no carry. -/
theorem doubleArgs_ok {g : Geometry} (v : g.Valid) {a : State} (C : Context g a) :
    WP isa (.block doubleArgs) a fun b =>
      PtrAt b g.W .ebx (g.array 6) ∧ PtrAt b g.W .esi (g.array 2) ∧ (b.gpr .edx).toNat = 4 * g.words ∧
      b.gpr .ecx = cmask false ∧ b.mem = a.mem ∧ Keeps [.ebx, .esi, .edx, .ecx] a b := by
  obtain ⟨-, -, -, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  unfold doubleArgs
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C 6 (by decide) .ebx) fun a1 ⟨P1, M1, K1⟩ => ?_)
  have C1 := C.keepMem K1 (by decide) M1
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C1 2 (by decide) .esi) fun a2 ⟨P2, M2, K2⟩ => ?_)
  have C2 := C1.keepMem K2 (by decide) M2
  refine WP.block_append (WP.mono (WitnessRt.draw_ok v C2) fun a3 ⟨D3, M3, K3⟩ => ?_)
  refine wp_movS rfl fun b B _ => WP.block_nil ⟨?_, ?_, ?_, B.gpr, by rw [B.mem, M3, M2, M1],
    (((K1.mono (by decide)).widen K2).widen K3).widen B.keeps⟩
  · rw [PtrAt, B.other .ebx (by decide), K3.1 .ebx (by decide), K2.1 .ebx (by decide)]; exact P1
  · rw [PtrAt, B.other .esi (by decide), K3.1 .esi (by decide)]; exact P2
  · rw [B.other .edx (by decide), D3, BitVec.toNat_ofNat]; omega_using [words, bound]

/-- `esi` at the sum (array 2), `ebx` at the candidate, `edi` at array 6, `edx` their octets, no borrow. -/
theorem reduceArgs_ok {g : Geometry} (v : g.Valid) {e : State} (C : Context g e) :
    WP isa (.block reduceArgs) e fun f =>
      PtrAt f g.W .esi (g.array 2) ∧ PtrAt f g.W .ebx (g.array 0) ∧ PtrAt f g.W .edi (g.array 6) ∧
      (f.gpr .edx).toNat = 4 * g.words ∧ f.gpr .ecx = cmask false ∧ f.mem = e.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] e f := by
  obtain ⟨-, -, -, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  unfold reduceArgs
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C 2 (by decide) .esi) fun f1 ⟨Q1, N1, L1⟩ => ?_)
  have Cf1 := C.keepMem L1 (by decide) N1
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v Cf1 0 (by decide) .ebx) fun f2 ⟨Q2, N2, L2⟩ => ?_)
  have Cf2 := Cf1.keepMem L2 (by decide) N2
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v Cf2 6 (by decide) .eax) fun f3 ⟨Q3, N3, L3⟩ => ?_)
  have Cf3 := Cf2.keepMem L3 (by decide) N3
  refine WP.block_append (WP.mono (WitnessRt.draw_ok v Cf3) fun f4 ⟨D4, N4, L4⟩ => ?_)
  refine wp_movS rfl fun f5 F5 _ => wp_movS rfl fun f F _ => WP.block_nil ⟨?_, ?_, ?_, ?_, F.gpr,
    by rw [F.mem, F5.mem, N4, N3, N2, N1],
    (((((L1.mono (by decide)).widen L2).widen L3).widen L4).widen F5.keeps).widen F.keeps⟩
  · rw [PtrAt, F.other .esi (by decide), F5.other .esi (by decide), L4.1 .esi (by decide), L3.1 .esi (by decide),
      L2.1 .esi (by decide)]; exact Q1
  · rw [PtrAt, F.other .ebx (by decide), F5.other .ebx (by decide), L4.1 .ebx (by decide), L3.1 .ebx (by decide)]
    exact Q2
  · rw [PtrAt, F.other .edi (by decide), F5.gpr, L4.1 .eax (by decide)]; exact Q3
  · rw [F.other .edx (by decide), F5.other .edx (by decide), D4, BitVec.toNat_ofNat]; omega_using [words, bound]

/-- `esi` at the sum, `ebx` at array 6, `edi` their octets. -/
theorem selectArgs_ok {g : Geometry} (v : g.Valid) {i : State} (C : Context g i) :
    WP isa (.block selectArgs) i fun j =>
      PtrAt j g.W .esi (g.array 2) ∧ PtrAt j g.W .ebx (g.array 6) ∧ (j.gpr .edi).toNat = 4 * g.words ∧
      j.mem = i.mem ∧ Keeps [.ebx, .edx, .esi, .edi] i j := by
  obtain ⟨-, -, -, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  unfold selectArgs
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C 2 (by decide) .esi) fun j1 ⟨R1, Mj1, J1⟩ => ?_)
  have Cj1 := C.keepMem J1 (by decide) Mj1
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v Cj1 6 (by decide) .ebx) fun j2 ⟨R2, Mj2, J2⟩ => ?_)
  have Cj2 := Cj1.keepMem J2 (by decide) Mj2
  refine WP.block_append (WP.mono (WitnessRt.draw_ok v Cj2) fun j3 ⟨D5, Mj3, J3⟩ => ?_)
  refine wp_movS rfl fun j J _ => WP.block_nil ⟨?_, ?_, ?_, by rw [J.mem, Mj3, Mj2, Mj1],
    (((J1.mono (by decide)).widen J2).widen J3).widen J.keeps⟩
  · rw [PtrAt, J.other .esi (by decide), J3.1 .esi (by decide), J2.1 .esi (by decide)]; exact R1
  · rw [PtrAt, J.other .ebx (by decide), J3.1 .ebx (by decide)]; exact R2
  · rw [J.gpr, D5, BitVec.toNat_ofNat]; omega_using [words, bound]

theorem sum_ok {g : Geometry} (v : g.Valid) {a : State} {T : Nat} (C : Context g a)
    (value : val32 a.mem g.W (g.array 6) g.words = T) :
    WP isa sum a fun e =>
      Context g e ∧ Outside g.W (g.array 2) (4 * g.words + 4) a.mem e.mem ∧
      (∃ c0 : Bool, val32 e.mem g.W (g.array 2) g.words + 2 ^ (32 * g.words) * c0.toNat = T + T ∧
        w32 e.mem g.W (g.array 2 + 4 * g.words) = c0.toNat) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] a e := by
  obtain ⟨fit6, -, many, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  have nowrap := C.ws.nowrap
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  unfold sum
  refine WP.seq (WP.mono (doubleArgs_ok v C) fun b ⟨ebxB, ebpB, edxB, ecxB, Mb, Kb⟩ => ?_)
  refine WP.seq (WP.mono (doubleLoopS_ok (C.ws.of_keeps Kb) (x := g.array 6)
    (a := g.array 2) (N := g.words) (by omega_using [many]) fit6 (by omega_using [fit6, a26]) (Or.inl (by omega_using [a26])) ebxB ebpB edxB ecxB)
    fun d ⟨Od, Pd, ⟨c0, ecxD, sumD⟩, Kd⟩ => ?_)
  rw [Mb, value] at sumD
  unfold carry
  refine wp_movS rfl fun e1 E1 _ => ?_
  refine wp_subS rfl fun e2 E2 _ => ?_
  have Ke2 : Keeps [.eax] d e2 := E1.keeps.trans E2.keeps
  have Kae2 : Keeps [.eax, .ebx, .ecx, .edx, .esi] a e2 :=
    ((Kb.mono (by decide)).trans (Kd.mono (by decide))).trans (Ke2.mono (by decide))
  have hw2 := C.ws.of_keeps Kae2
  have Pe2 : PtrAt e2 g.W .esi (g.array 2 + 4 * g.words) := by rw [PtrAt, Ke2.1 .esi (by decide)]; exact Pd
  refine wp_storeS (ea_ptr hw2 Pe2 (d := 0) (by omega_using [fit6, a26]))
    (ws_write hw2 (y := g.array 2 + 4 * g.words + 0) (n := 4) (by omega_using [fit6, a26])) fun e E => WP.block_nil ?_
  have Me : e.mem = d.mem.writeW (off g.W (g.array 2 + 4 * g.words)) (e2.gpr .eax) := by
    rw [E.mem, E2.mem, E1.mem, Nat.add_zero]
  have Oe : Outside g.W (g.array 2 + 4 * g.words) 4 d.mem e.mem := by
    rw [Me]; exact writeW32_outside _ _ _ (by omega_using [fit6, nowrap, a26])
  have Ke : Keeps [.eax, .ebx, .ecx, .edx, .esi] a e := Kae2.widen (E.keeps [])
  have Oae : Outside g.W (g.array 2) (4 * g.words + 4) a.mem e.mem := by
    rw [← Mb]; exact (Od.mono (by omega_using []) (by omega_using [])).trans (Oe.mono (by omega_using []) (by omega_using []))
  refine ⟨C.keepOutside Ke (by decide) Oae (v.arrayHeader 2), Oae, ⟨c0, ?_, ?_⟩, Ke⟩
  · rw [Oe.val32 (Or.inl (by omega_using [])) (by omega_using [fit6, nowrap, a26])]; exact sumD
  · rw [Me, w32_write_self, E2.gpr, E1.gpr, E1.other .ecx (by decide), ecxD]
    cases c0 <;> rfl

theorem reduce_ok {g : Geometry} (v : g.Valid) {e : State} (C : Context g e) :
    WP isa reduce e fun h =>
      Outside g.W (g.array 6) (4 * g.words) e.mem h.mem ∧ PtrAt h g.W .esi (g.array 2 + 4 * g.words) ∧
      (∃ c1 : Bool, h.gpr .ecx = cmask c1 ∧ val32 h.mem g.W (g.array 6) g.words + val32 e.mem g.W (g.array 0) g.words =
        val32 e.mem g.W (g.array 2) g.words + 2 ^ (32 * g.words) * c1.toNat) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] e h := by
  obtain ⟨fit6, -, many, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  have a02 : g.array 0 + 4 * g.words ≤ g.array 2 := g.arrayBefore (by decide)
  unfold reduce
  refine WP.seq (WP.mono (reduceArgs_ok v C) fun f ⟨ebpF, ebxF, ediF, edxF, ecxF, Mf, Lf⟩ => ?_)
  refine WP.mono (reduceLoopS_ok (C.ws.of_keeps Lf) (a := g.array 2)
    (m := g.array 0) (d := g.array 6) (N := g.words) (by omega_using [many]) (by omega_using [fit6, a26]) (by omega_using [fit6, a26, a02]) fit6 (Or.inr (by omega_using [a26]))
    (Or.inr (by omega_using [a26, a02])) ebpF ebxF ediF edxF ecxF) fun h ⟨Oh, Ph, diff, Kh⟩ => ?_
  rw [Mf] at Oh diff
  exact ⟨Oh, Ph, diff, Lf.trans Kh⟩

theorem below_ok {h : State} {W : Addr} {L x : Nat} (hw : Ws h W L) (P : PtrAt h W .esi x) (fit : x + 4 ≤ L)
    {q : BitVec 32} (St : StackContext q h) {c0 c1 : Bool} (carry : w32 h.mem W x = c0.toNat)
    (mask : h.gpr .ecx = cmask c1) :
    WP isa (.block VG.Impl.RsaKeyGen.X86.PrepareRt.below) h fun i =>
      i.gpr .ecx = cmask (decide (c0.toNat < c1.toNat)) ∧
      i.gpr .edi = h.mem.readW (off (q.setWidth 64) 0) 32 ∧ i.mem = h.mem ∧ Keeps [.eax, .ecx, .edi] h i := by
  unfold VG.Impl.RsaKeyGen.X86.PrepareRt.below
  refine wp_movS (readSrc_ptr hw P (d := 0) (by omega_using [fit])) fun i1 I1 _ => ?_
  refine VG.Proof.Bignum.X86.PublicRt.wp_carry (c := c1) (by rw [I1.other .ecx (by decide)]; exact mask)
    fun i2 I2 cf2 => ?_
  refine wp_sbbS rfl cf2 fun i3 I3 cf3 => wp_sbb_self cf3 fun i4 I4 => wp_movS rfl fun i5 I5 _ => ?_
  have K5 : Keeps [.eax, .ecx] h i5 :=
    ((((I1.keeps.mono (by decide)).widen I2.keeps).widen I3.keeps).widen I4.keeps).widen I5.keeps
  have M5 : i5.mem = h.mem := by rw [I5.mem, I4.mem, I3.mem, I2.mem, I1.mem]
  refine wp_movS ((St.keep K5 (by decide)).read 0 (by decide)) fun i I _ => WP.block_nil ?_
  have carryI : (i2.gpr .eax).toNat = c0.toNat := by
    rw [I2.other .eax (by decide), I1.gpr, Nat.add_zero]; exact carry
  refine ⟨?_, by rw [I.gpr, M5], by rw [I.mem, M5], (K5.mono (by decide)).widen I.keeps⟩
  rw [I.other .ecx (by decide), I5.gpr, I4.gpr]
  have zero : (0 : BitVec 32).toNat = 0 := rfl
  simp only [carryI, zero, Nat.zero_add]

theorem select_ok {g : Geometry} (v : g.Valid) {i : State} {q : BitVec 32} (C : Context g i)
    (St : StackContext q i) {b : Bool} (mask : i.gpr .ecx = cmask b) :
    WP isa select i fun t =>
      val32 t.mem g.W (g.array 6) g.words =
        (if b then val32 i.mem g.W (g.array 2) g.words else val32 i.mem g.W (g.array 6) g.words) ∧
      Outside g.W (g.array 6) (4 * g.words) i.mem t.mem ∧
      t.gpr .edi = t.mem.readW (off (q.setWidth 64) 0) 32 ∧ Keeps [.eax, .ebx, .edx, .esi, .edi] i t := by
  obtain ⟨fit6, -, many, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  unfold select
  refine WP.seq (WP.mono (selectArgs_ok v C) fun j ⟨esiJ, ebxJ, ediJ, Mj, Kij⟩ => ?_)
  have ecxJ : j.gpr .ecx = cmask b := by rw [Kij.1 .ecx (by decide)]; exact mask
  refine WP.seq (WP.mono (selectLoopS_ok (C.ws.of_keeps Kij) (x := g.array 2)
    (d := g.array 6) (N := g.words) b (by omega_using [many]) (by omega_using [fit6, a26]) fit6 (Or.inr (by omega_using [a26]))
    esiJ ebxJ ediJ ecxJ) fun l ⟨Ol, Vl, _, Kl⟩ => ?_)
  rw [Mj] at Ol Vl
  unfold next
  have Kil : Keeps [.eax, .ebx, .edx, .esi, .edi] i l := (Kij.mono (by decide)).trans Kl
  refine wp_movS ((St.keep Kil (by decide)).read 0 (by decide)) fun t T _ => WP.block_nil ?_
  exact ⟨by rw [T.mem]; exact Vl, by rw [T.mem]; exact Ol, by rw [T.gpr, T.mem],
    (Kil.mono (by decide)).widen T.keeps⟩

theorem double_ok {g : Geometry} (v : g.Valid) {a : State} {c T : Nat} {q : BitVec 32}
    (C : Context g a) (M : Modulus g c a.mem) (St : StackContext q a)
    (saved : a.mem.readW (off (q.setWidth 64) 0) 32 = a.gpr .edi)
    (far : ∀ i < 4, ∀ r ∈ doubleRanges g, ofs g.W (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) < r.1 ∨
      r.1 + r.2 ≤ ofs g.W (off (q.setWidth 64) 0 + BitVec.ofNat 64 i))
    (value : val32 a.mem g.W (g.array 6) g.words = T) (lt : T < c) :
    WP isa double a fun t =>
      Context g t ∧ Modulus g c t.mem ∧ StackContext q t ∧
      t.mem.readW (off (q.setWidth 64) 0) 32 = t.gpr .edi ∧
      val32 t.mem g.W (g.array 6) g.words = (T + T) % c ∧ Outs g.W (doubleRanges g) a.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] a t := by
  obtain ⟨fit6, -, many, words⟩ := WitnessRt.fits v
  have nowrap := C.ws.nowrap
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  have a02 : g.array 0 + 4 * g.words ≤ g.array 2 := g.arrayBefore (by decide)
  have h0 := v.arrayHeader 0
  have h2 := v.arrayHeader 2
  have cand := M.candidate
  have above : ∀ r ∈ doubleRanges g, 256 ≤ r.1 := fun r mem => by
    simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> omega
  have readSaved {m : Mem} (O : Outs g.W (doubleRanges g) a.mem m) :
      m.readW (off (q.setWidth 64) 0) 32 = a.gpr .edi := by
    rw [← saved]
    exact Mem.readW_congr fun j hj => O _ (far j hj)
  unfold double
  refine WP.seq (WP.mono (sum_ok v C value) fun e ⟨Ce, Oe, ⟨c0, sumE, carryE⟩, Ke⟩ => ?_)
  refine WP.seq (WP.mono (reduce_ok v Ce) fun h ⟨Oh, Ph, ⟨c1, ecxH, diffH⟩, Kh⟩ => ?_)
  have Oah : Outs g.W (doubleRanges g) a.mem h.mem :=
    (Outs.of_outside Oe (by simp [doubleRanges])).trans (Outs.of_outside Oh (by simp [doubleRanges]))
  have Kah : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] a h := (Ke.mono (by decide)).trans Kh
  have carryH : w32 h.mem g.W (g.array 2 + 4 * g.words) = c0.toNat := by
    rw [Oh.w32 (Or.inl (by omega_using [a26])) (by omega_using [fit6, nowrap, a26])]; exact carryE
  refine WP.seq (WP.mono (below_ok (C.ws.of_keeps Kah) Ph (by omega_using [fit6, a26]) (St.keep Kah (by decide)) carryH ecxH)
    fun i ⟨maskI, ediI, Mi, Ki⟩ => ?_)
  rw [readSaved Oah] at ediI
  have Kai : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] a i := Kah.trans (Ki.mono (by decide))
  have Ci : Context g i := Context.restore C Kai.2.2 ediI (by rw [Mi]; exact Oah) above
  refine WP.mono (select_ok v Ci (St.keep Kai (by decide)) maskI)
    fun t ⟨Vt, Ot, ediT, Kt⟩ => ?_
  rw [Mi] at Vt Ot
  have Oat : Outs g.W (doubleRanges g) a.mem t.mem := Oah.trans (Outs.of_outside Ot (by simp [doubleRanges]))
  rw [readSaved Oat] at ediT
  have Kall : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] a t := (Kai.mono (by decide)).trans (Kt.mono (by decide))
  have K : Keeps [.eax, .ebx, .ecx, .edx, .esi] a t := by
    refine ⟨fun r mem => ?_, Kall.2⟩
    by_cases same : r = .edi
    · subst r; exact ediT
    · exact Kall.1 r (by revert mem same; cases r <;> decide)
  refine ⟨Context.restore C K.2.2 ediT Oat above,
    M.keep v (WorkspaceFrame.of_outs nowrap Oat) (fun r mem => Or.inl (by have := above r mem; omega_using [this]))
      (fun r mem => by
        simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> left <;> omega_arith),
    St.keep K (by decide), by rw [readSaved Oat, ediT], ?_, Oat, K⟩
  rw [Vt]
  have candE : val32 e.mem g.W (g.array 0) g.words = c := by
    rw [Oe.val32 (Or.inl (by omega_using [a02])) (by omega_using [fit6, nowrap, a26, a02])]; exact cand
  rw [candE] at diffH
  have sameSum : val32 h.mem g.W (g.array 2) g.words = val32 e.mem g.W (g.array 2) g.words :=
    Oh.val32 (Or.inl (by omega_using [a26])) (by omega_using [fit6, nowrap, a26])
  rw [sameSum]
  simp only [decide_eq_true_eq]
  have hc : c < 2 ^ (32 * g.words) := by rw [← cand]; exact val32_lt _ _ _ _
  exact double_mod (B := 2 ^ (32 * g.words)) hc lt (Bool.toNat_le c0) (Bool.toNat_le c1)
    (val32_lt _ _ _ _) sumE diffH

end VG.Proof.RsaKeyGen.X86.PrepareRt

end

end

/-! # `w + 1` doublings of array 6 modulo the candidate, in a frame keeping the workspace pointer -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.PrepareRt
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.MillerRabin.X86
open VG.Impl.RsaKeyGen.X86.PrepareRt
open VG.Proof.RsaKeyGen.X86.Sieve (StackContext)
open VG.Proof.RsaKeyGen.X86.PreparedR2 (Ready phaseRanges phase_header phase_candidate)

/-- The frame's words are beyond every range of the workspace. -/
theorem stack_far {g : Geometry} {q : BitVec 32}
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) {o n : Nat} (fit : o + n ≤ g.L)
    {i : Nat} (hi : i < 20) : o + n ≤ ofs g.W (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) := by
  have inside : (⟨q.setWidth 64, 20⟩ : Region).Contains (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) 1 := by
    simp only [Region.Contains, off, BitVec.add_zero, VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    omega_using [hi]
  have outside : ¬ (⟨g.W, g.L⟩ : Region).Contains (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) 1 :=
    fun h => apart _ h inside
  simp only [Region.Contains] at outside
  simp only [ofs]
  omega_using [fit, outside]

/-- The frame's first word is unchanged by writes to a range of the workspace. -/
theorem stack_read {g : Geometry} {q : BitVec 32}
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) {o n : Nat} (fit : o + n ≤ g.L)
    {m m' : Mem} (O : Outside g.W o n m m') :
    m'.readW (off (q.setWidth 64) 0) 32 = m.readW (off (q.setWidth 64) 0) 32 :=
  Mem.readW_congr fun _ hj => O _ (Or.inr (stack_far apart fit (by omega_using [hj])))

/-- The frame's words are beyond every range a doubling writes. -/
theorem far_of_apart {g : Geometry} (v : g.Valid) {q : BitVec 32}
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) :
    ∀ i < 4, ∀ r ∈ doubleRanges g, ofs g.W (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) < r.1 ∨
      r.1 + r.2 ≤ ofs g.W (off (q.setWidth 64) 0 + BitVec.ofNat 64 i) := by
  intro i hi r mem
  obtain ⟨fit6, -, -, -⟩ := WitnessRt.fits v
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  have fit : r.1 + r.2 ≤ g.L := by
    simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;> omega_arith
  exact Or.inr (stack_far apart fit (by omega_using [hi]))

/-- The frame's second word is beyond every range a doubling writes. -/
theorem far4_of_apart {g : Geometry} (v : g.Valid) {q : BitVec 32}
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) :
    ∀ i < 4, ∀ r ∈ doubleRanges g, ofs g.W (off (q.setWidth 64) 4 + BitVec.ofNat 64 i) < r.1 ∨
      r.1 + r.2 ≤ ofs g.W (off (q.setWidth 64) 4 + BitVec.ofNat 64 i) := by
  intro i hi r mem
  rw [show off (q.setWidth 64) 4 + BitVec.ofNat 64 i = off (q.setWidth 64) 0 + BitVec.ofNat 64 (4 + i) by
    simp only [off, BitVec.ofNat_add, BitVec.add_assoc]; rw [BitVec.zero_add]]
  obtain ⟨fit6, -, -, -⟩ := WitnessRt.fits v
  have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
    unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
  have fit : r.1 + r.2 ≤ g.L := by
    simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;> omega_arith
  exact Or.inr (stack_far apart fit (by omega_using [hi]))

/-- A context kept through memory that changed only in ranges past the header. -/
theorem Context.keepWork {g : Geometry} (v : g.Valid) {s t : State} (C : Context g s)
    {rs : List Reg} (K : Keeps rs s t) (base : .edi ∉ rs)
    {ranges : List (Nat × Nat)} (W : WorkspaceFrame g ranges s.mem t.mem)
    (header : ∀ r ∈ ranges, 256 ≤ r.1) : Context g t := by
  have read {d : Nat} (fit : d + 4 ≤ 256) : w32 t.mem g.W d = w32 s.mem g.W d :=
    congrArg BitVec.toNat (W.read32 (Nat.le_trans fit v.headerFit)
      (fun r mem => Or.inl (Nat.le_trans fit (header r mem))))
  refine ⟨C.ws.of_keeps K, ?_, ?_, ?_, ?_⟩
  · rw [PtrAt, K.1 .edi base]; exact C.base
  · rw [read (by decide)]; exact C.width
  · rw [read (by decide)]; exact C.stride
  · intro j index
    rw [read (by omega_using [index])]; exact C.pointers j index

/-- The prepared state kept through writes to workspace ranges past the candidate and to the caller's stack. -/
theorem _root_.VG.Proof.RsaKeyGen.X86.PreparedR2.Ready.keepWorkOf {g : Geometry} (v : g.Valid)
    {c capacity : Nat} {p : BitVec 32} {s t : State} (S : Ready g c capacity p s)
    {rs : List Reg} (K : Keeps rs s t) (sp : .esp ∉ rs) (base : .edi ∉ rs)
    {ranges : List (Nat × Nat)} (W : WorkspaceFrame g ranges s.mem t.mem)
    (header : ∀ r ∈ ranges, 256 ≤ r.1) (candidate : ∀ r ∈ ranges, g.array 0 + 4 * g.words ≤ r.1)
    (F : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem t.mem) : Ready g c capacity p t :=
  ⟨Context.keepWork v S.context K base W header,
    S.modulus.keep v W (fun r mem => Or.inl (by have := header r mem; omega_using [this]))
      (fun r mem => Or.inl (candidate r mem)),
    S.caller.keepFrame K sp F, S.scratch.of_keeps K base sp⟩

/-- The prepared state kept through writes to the phase's ranges and the caller's stack. -/
theorem _root_.VG.Proof.RsaKeyGen.X86.PreparedR2.Ready.keepWork {g : Geometry} (v : g.Valid)
    {c capacity : Nat} {p : BitVec 32} {s t : State} (S : Ready g c capacity p s)
    {rs : List Reg} (K : Keeps rs s t) (sp : .esp ∉ rs) (base : .edi ∉ rs)
    (W : WorkspaceFrame g (phaseRanges g) s.mem t.mem)
    (F : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem t.mem) : Ready g c capacity p t :=
  S.keepWorkOf v K sp base W (fun _ mem => phase_header g mem) (fun _ mem => phase_candidate g mem) F

/-- What a doubling writes is among the phase's ranges. -/
theorem doubleRanges_cover {g : Geometry} {m m' : Mem} (W : WorkspaceFrame g (doubleRanges g) m m') :
    WorkspaceFrame g (phaseRanges g) m m' := by
  refine W.cover fun r mem => ?_
  simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨(g.array 2, accLen (VG.Impl.Bignum.X86.PublicContext.modulus g.w)), by simp [phaseRanges], Nat.le_refl _, ?_⟩
    change g.array 2 + (4 * g.words + 4) ≤ g.array 2 + 4 * (2 * (2 * g.w) + 1)
    unfold Geometry.words; omega_using []
  · refine ⟨(g.array 6, 8 * g.w), by simp [phaseRanges], Nat.le_refl _, ?_⟩
    change g.array 6 + 4 * g.words ≤ g.array 6 + 8 * g.w
    unfold Geometry.words; omega_using []

/-- Memory changed only in the frame keeps the workspace. -/
theorem frame_workspace {g : Geometry} {q : BitVec 32} {m m' : Mem} (nowrap : g.W.toNat + g.L ≤ 2 ^ 32)
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) {d : Nat} (fit : d + 4 ≤ 20)
    (O : Outside (q.setWidth 64) d 4 m m') :
    Frame [⟨q.setWidth 64, 20⟩] m m' ∧ WorkspaceFrame g [] m m' := by
  have F : Frame [⟨q.setWidth 64, 20⟩] m m' := by
    simpa only [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      VG.Proof.Bignum.outside_frame (O.mono (o' := 0) (n' := 20) (by omega_using []) (by omega_using [fit])) (by decide)
  exact ⟨F, VG.Proof.RsaKeyGen.X86.workspace_of_frame F nowrap fun r mem => by
    obtain rfl := List.mem_singleton.mp mem; exact apart⟩

/-- The workspace pointer saved at the frame's base, and `w + 1` doublings to do in its second word. -/
theorem doublesArgs_ok {g : Geometry} (v : g.Valid) {a : State} {q : BitVec 32} (C : Context g a)
    (St : StackContext q a) (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩) :
    WP isa (.block doublesArgs) a fun b =>
      Context g b ∧ Frame [⟨q.setWidth 64, 20⟩] a.mem b.mem ∧ WorkspaceFrame g [] a.mem b.mem ∧
      StackContext q b ∧ b.mem.readW (off (q.setWidth 64) 0) 32 = b.gpr .edi ∧
      b.mem.readW (off (q.setWidth 64) 4) 32 = BitVec.ofNat 32 (g.w + 1) ∧ Keeps [.esi] a b := by
  rw [show doublesArgs = [.store (VG.Impl.RsaKeyGen.X86.Sieve.slot 0) .edi] ++
    [.mov .esi (.mem (VG.Impl.Mont.X86.sc 48)), .alu .add .esi (.imm 1)] ++
    [.store (VG.Impl.RsaKeyGen.X86.Sieve.slot 4) .esi] from rfl]
  refine WP.block_append (WP.block_append (WP.mono (St.store 0 (by decide) .edi) fun e ⟨Me, Oe, Ke, Se⟩ => ?_))
  obtain ⟨Fe, We⟩ := frame_workspace C.ws.nowrap apart (by decide) Oe
  have Ce := Context.keepWork v C Ke (by decide) We fun _ mem => nomatch mem
  refine wp_movS (readSrc_ptr Ce.ws (r := .edi) (x := 0) (d := 48) Ce.base (by have := v.headerFit; omega_using [this]))
    fun f F _ => wp_addS rfl fun b B _ => WP.block_nil ?_
  have K : Keeps [.esi] e b := (F.keeps.mono (by decide)).widen B.keeps
  have Mb : b.mem = e.mem := by rw [B.mem, F.mem]
  have Sb := Se.keep K (by decide)
  refine WP.mono (Sb.store 4 (by decide) .esi) fun t ⟨Mt, Ot, Kt, St'⟩ => ?_
  obtain ⟨Ft, Wt⟩ := frame_workspace C.ws.nowrap apart (by decide) Ot
  have Ct := Context.keepWork v (Ce.keepMem K (by decide) Mb) Kt (by decide) Wt fun _ mem => nomatch mem
  refine ⟨Ct, Fe.trans (by rw [← Mb]; exact Ft), We.trans (by rw [← Mb]; exact Wt), St', ?_, ?_,
    ((Ke.mono (by decide)).trans K).trans (Kt.mono (by decide))⟩
  · rw [BitVec.eq_of_toNat_eq (Ot.w32 (d := 0) (Or.inl (by decide)) (by decide)), Mb, Me, Mem.readW_writeW_self32,
      Kt.1 .edi (by decide), K.1 .edi (by decide), Ke.1 .edi (by decide)]
  · rw [Mt, Mem.readW_writeW_self32, B.gpr, F.gpr, Nat.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
    change (w32 e.mem g.W 48 + 1) % 2 ^ 32 = _
    rw [Ce.width]

/-- One doubling fewer left: the frame's second word counted down, `ZF` set at the last. -/
theorem count_ok {s : State} {q : BitVec 32} (St : StackContext q s) {k : Nat} (bound : k + 1 < 2 ^ 32)
    (cnt : s.mem.readW (off (q.setWidth 64) 4) 32 = BitVec.ofNat 32 (k + 1)) :
    WP isa (.block count) s fun t =>
      t.mem = s.mem.writeW (off (q.setWidth 64) 4) (BitVec.ofNat 32 k) ∧
      Outside (q.setWidth 64) 4 4 s.mem t.mem ∧ t.zf = some (decide (k = 0)) ∧ Keeps [.esi] s t ∧
      StackContext q t := by
  unfold count
  refine wp_movS (St.read 4 (by decide)) fun t1 T1 _ => wp_subZ rfl fun t2 T2 z2 => ?_
  have K2 : Keeps [.esi] s t2 := (T1.keeps.mono (by decide)).widen T2.keeps
  have S2 := St.keep K2 (by decide)
  have esi1 : (t1.gpr .esi).toNat = (k + 1) - 0 := by
    rw [T1.gpr, cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.sub_zero]
  obtain ⟨step, last⟩ := VG.Proof.Bignum.X86.PublicRt.count1_zf esi1 (by omega_using [])
  have esi2 : t2.gpr .esi = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [T2.gpr, step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [bound])]
    omega_using []
  have M2 : t2.mem = s.mem := by rw [T2.mem, T1.mem]
  refine wp_storeS (ea_ptr S2.ws S2.base (d := 4) (by decide)) (ws_write S2.ws (y := 0 + 4) (n := 4) (by decide))
    fun t T => WP.block_nil ?_
  have Mt : t.mem = s.mem.writeW (off (q.setWidth 64) 4) (BitVec.ofNat 32 k) := by
    rw [T.mem, M2, esi2]
  have Kt : Keeps [.esi] s t := K2.widen (T.keeps [])
  refine ⟨Mt, by rw [Mt]; exact writeW32_outside _ _ _ (by have := S2.ws.nowrap; omega_using [this]), ?_, Kt,
    St.keep Kt (by decide)⟩
  rw [T.zf, z2, last]
  congr 1
  exact decide_eq_decide.mpr (by omega_using [])

/-- The doublings: array 6 times `2^N` modulo the candidate. -/
theorem loop_ok {g : Geometry} (v : g.Valid) {b : State} {c X N : Nat} {q : BitVec 32}
    (C : Context g b) (M : Modulus g c b.mem) (St : StackContext q b)
    (saved : b.mem.readW (off (q.setWidth 64) 0) 32 = b.gpr .edi)
    (apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨q.setWidth 64, 20⟩)
    (value : val32 b.mem g.W (g.array 6) g.words = X % c) (positive : 0 < c)
    (counted : b.mem.readW (off (q.setWidth 64) 4) 32 = BitVec.ofNat 32 N) (hN : 0 < N) (bound : N < 2 ^ 32) :
    WP isa (.loop (.seq double (.block count)) .ne) b fun t =>
      Context g t ∧ Modulus g c t.mem ∧ StackContext q t ∧
      val32 t.mem g.W (g.array 6) g.words = 2 ^ N * X % c ∧ WorkspaceFrame g (doubleRanges g) b.mem t.mem ∧
      Frame [⟨g.W, g.L⟩, ⟨q.setWidth 64, 20⟩] b.mem t.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .esi] b t := by
  have nowrap := C.ws.nowrap
  have fitR : ∀ r ∈ doubleRanges g, r.1 + r.2 ≤ g.L := fun r mem => by
    obtain ⟨fit6, -, -, -⟩ := WitnessRt.fits v
    have a26 : g.array 2 + 4 * g.words + 4 ≤ g.array 6 := by
      unfold Geometry.array Geometry.words Proof.Rsa.Mont.arrAt Proof.Rsa.Mont.hdrBytes; omega_using []
    simp only [doubleRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;> omega_arith
  refine WP.mono (VG.Proof.Bignum.X86.PublicRt.countLoop hN (fun j t =>
      Context g t ∧ Modulus g c t.mem ∧ StackContext q t ∧
      t.mem.readW (off (q.setWidth 64) 0) 32 = t.gpr .edi ∧
      val32 t.mem g.W (g.array 6) g.words = 2 ^ j * X % c ∧
      t.mem.readW (off (q.setWidth 64) 4) 32 = BitVec.ofNat 32 (N - j) ∧
      WorkspaceFrame g (doubleRanges g) b.mem t.mem ∧ Frame [⟨g.W, g.L⟩, ⟨q.setWidth 64, 20⟩] b.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] b t) ?_
    ⟨C, M, St, saved, by rw [value, Nat.pow_zero, Nat.one_mul], by rw [counted, Nat.sub_zero],
      fun _ _ _ => rfl, Frame.refl _ _, Keeps.refl _ _⟩) fun t ⟨Ct, Mt, St, _, Vt, _, Wt, Ft, Kt⟩ => ⟨Ct, Mt, St, Vt, Wt, Ft, Kt⟩
  rintro j t index ⟨Ct, Mt, Stt, sv, Vt, Et, Wt, Ft, Kt⟩
  refine WP.seq (WP.mono (double_ok v Ct Mt Stt sv (far_of_apart v apart) Vt (Nat.mod_lt _ positive))
    fun u ⟨Cu, Mu, Su, svu, Vu, Ou, Ku⟩ => ?_)
  have Eu : u.mem.readW (off (q.setWidth 64) 4) 32 = BitVec.ofNat 32 (N - j - 1 + 1) := by
    rw [show N - j - 1 + 1 = N - j by omega_using [index], ← Et]
    exact Mem.readW_congr fun i hi => Ou _ (far4_of_apart v apart i hi)
  refine WP.mono (count_ok Su (by omega_using [bound]) Eu) fun w ⟨Mw, Ow, zw, Kw, Sw⟩ => ?_
  obtain ⟨Fw, Ww⟩ := frame_workspace nowrap apart (by decide) Ow
  refine ⟨⟨Context.keepWork v Cu Kw (by decide) Ww (fun _ mem => nomatch mem),
    Mu.keep v Ww (fun _ mem => nomatch mem) (fun _ mem => nomatch mem), Sw, ?_, ?_, ?_,
    (Wt.trans (WorkspaceFrame.of_outs nowrap Ou)).trans (Ww.mono fun _ mem => nomatch mem),
    (Ft.trans ((workspaceGlobalFrame Ou fitR).mono fun r mem => by
      obtain rfl := List.mem_singleton.mp mem; exact List.mem_cons_self ..)).trans
      (Fw.mono fun r mem => by
        obtain rfl := List.mem_singleton.mp mem; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    Kt.trans (Ku.trans (Kw.mono (by decide)))⟩, ?_⟩
  · rw [BitVec.eq_of_toNat_eq (Ow.w32 (d := 0) (Or.inl (by decide)) (by decide)), svu, Kw.1 .edi (by decide)]
  · rw [Ww.val32 (WitnessRt.fits v).1 (fun _ mem => nomatch mem), Vu, ← Nat.add_mod, Nat.pow_succ,
      Nat.mul_right_comm, Nat.mul_two]
  · rw [Mw, Mem.readW_writeW_self32]
    congr 1
  · rw [zw]
    congr 1
    exact decide_eq_decide.mpr (by omega_using [index])

theorem doubles_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) (odd : c % 2 = 1) (top : 2 ^ (64 * g.w - 1) ≤ c)
    (value : val32 s.mem g.W (g.array 6) g.words = 2 ^ (64 * g.w - 1)) :
    WP isa doubles s fun t =>
      Ready g c capacity p t ∧ val32 t.mem g.W (g.array 6) g.words = 2 ^ g.w * 2 ^ (64 * g.w) % c ∧
      WorkspaceFrame g (phaseRanges g) s.mem t.mem ∧ Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem t.mem ∧
      Keeps VG.Proof.Mont.X86.Dynamic.powerClob s t := by
  have sp := S.caller.sp
  have low := S.caller.low
  have C := S.context
  have nowrap := C.ws.nowrap
  have minW := v.minWidth
  have maxW := v.maxWidth
  have seedLt : 2 ^ (64 * g.w - 1) < c := by
    have even : 2 ^ (64 * g.w - 1) = 2 * 2 ^ (64 * g.w - 2) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [minW]
    omega_using [odd, top, even]
  unfold doubles
  refine WP.frameAlloc (by decide) (by decide) (by decide) (by rw [sp]; omega_using [low]) (NoSp.of_all (by rfl)) ?_
  have St : StackContext (s.gpr .esp - 20#32) (allocFrame 20 s) :=
    VG.Proof.RsaKeyGen.X86.FilterStack.allocated_context (by rw [sp]; omega_using [low])
  have Ci : Context g (allocFrame 20 s) :=
    ⟨⟨List.mem_cons_of_mem _ C.ws.wr, C.ws.nowrap⟩, by rw [PtrAt, allocFrame_gpr _ _ (by decide)]; exact C.base,
      C.width, C.stride, C.pointers⟩
  have apart : (⟨g.W, g.L⟩ : Region).Disjoint ⟨(s.gpr .esp - 20#32).setWidth 64, 20⟩ := by
    have A := S.caller.stackFar.sub_right (below_sub (a := 20) (by decide) low)
    rw [← sp] at A
    exact A
  refine WP.seq (WP.mono (doublesArgs_ok v Ci St apart) fun b ⟨Cb, Fb, Wb, Sb, saved, counted, Kb⟩ => ?_)
  have Mb : Modulus g c b.mem := S.modulus.keep v Wb (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
  have Vb : val32 b.mem g.W (g.array 6) g.words = 2 ^ (64 * g.w - 1) % c := by
    have fit6 := (WitnessRt.fits v).1
    rw [Wb.val32 fit6 (fun _ mem => nomatch mem), allocFrame_mem, value, Nat.mod_eq_of_lt seedLt]
  refine WP.mono (loop_ok v Cb Mb Sb saved apart Vb (by omega_using [odd]) counted (by omega_using []) (by omega_using [maxW]))
    fun t ⟨_, _, _, Vt, Wt, Ft, Kt⟩ mm uu fl => ?_
  have wk : WorkspaceFrame g [] t.mem mm := fun i index _ => fl.bytes (R := ⟨g.W, g.L⟩)
    (by intro r mem; obtain rfl := List.mem_singleton.mp mem; exact apart)
    (by change g.L ≤ 2 ^ 64; omega_using [nowrap]) index
  have Kall : Keeps VG.Proof.Mont.X86.Dynamic.powerClob (allocFrame 20 s) t :=
    (Kb.mono (by decide)).trans (Kt.mono (by decide))
  have K : Keeps VG.Proof.Mont.X86.Dynamic.powerClob s { freed 20 t with mem := mm, unknowns := uu } :=
    VG.Proof.RsaKeyGen.X86.FilterStack.freed_keeps Kall (by decide)
  have W : WorkspaceFrame g (phaseRanges g) s.mem mm :=
    ((Wb.mono fun _ mem => nomatch mem).trans (doubleRanges_cover Wt)).trans
      (wk.mono fun _ mem => nomatch mem)
  have F : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem mm := by
    have stackSub : Region.Sub ⟨(s.gpr .esp - 20#32).setWidth 64, 20⟩ (below p 80) := by
      rw [sp]
      exact below_sub (sp := p) (a := 20) (b := 80) (by decide) low
    refine (Frame.trans (Fb.sub fun r mem => ?_) (Ft.sub fun r mem => ?_)).trans (fl.sub fun r mem => ?_)
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨below p 80, List.mem_append_right _ (List.mem_singleton_self _), stackSub⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), fun _ h => h⟩
      · exact ⟨below p 80, List.mem_append_right _ (List.mem_singleton_self _), stackSub⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨below p 80, List.mem_append_right _ (List.mem_singleton_self _), stackSub⟩
  refine ⟨S.keepWork v K (by decide) (by decide) W F, ?_, W, F, K⟩
  show val32 mm _ _ _ = _
  rw [wk.val32 (WitnessRt.fits v).1 (fun _ mem => nomatch mem), Vt, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  omega_using [minW]

end VG.Proof.RsaKeyGen.X86.PrepareRt

end

end

/-! ### `RsaKeyGen.X86.PrepareRt.Zero`, which this module and modules that import it used -/

section

/-! # Array 6 zeroed, seeded with the candidate's top bit, or set to one, at the run-time width -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.PrepareRt
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.MillerRabin.X86
open VG.Proof.RsaKeyGen.X86.PreparedR2 (Ready)
open VG.Impl.RsaKeyGen.X86.PrepareRt

/-- What leaves the prepared state: a write to an array above the candidate. -/
theorem _root_.VG.Proof.RsaKeyGen.X86.PreparedR2.Ready.keepRange {g : Geometry} (v : g.Valid) {s t : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) {d n : Nat} (low : g.array 0 + 4 * g.words ≤ d) (fit : d + n ≤ g.L)
    {rs : List Reg} (K : Keeps rs s t) (edi : .edi ∉ rs) (esp : .esp ∉ rs)
    (O : Outside g.W d n s.mem t.mem) : Ready g c capacity p t := by
  have header := v.arrayHeader 0
  have W := Outs.of_outside O (List.mem_singleton_self _)
  have F := WorkspaceFrame.of_outs S.scratch.nowrap W
  exact ⟨S.context.keepOutside K edi O (by omega_using [low, header]),
    S.modulus.keep v F (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact Or.inl (by omega))
      (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact Or.inl low),
    S.caller.keepOuts K esp W (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact fit),
    S.scratch.of_keeps K edi esp⟩

/-- What leaves the prepared state: no write to memory. -/
theorem _root_.VG.Proof.RsaKeyGen.X86.PreparedR2.Ready.keepSame {g : Geometry} {s t : State} {c capacity : Nat}
    {p : BitVec 32} (S : Ready g c capacity p s) {rs : List Reg} (K : Keeps rs s t) (edi : .edi ∉ rs)
    (esp : .esp ∉ rs) (M : t.mem = s.mem) : Ready g c capacity p t :=
  ⟨S.context.keepMem K edi M, by rw [M]; exact S.modulus,
    S.caller.keepFrame K esp (by rw [M]; exact Frame.refl _ _), S.scratch.of_keeps K edi esp⟩

/-- `ebx` at array 6, `ecx` its octets and `eax` zero. -/
theorem zeroArgs_ok {g : Geometry} (v : g.Valid) {s : State} (C : Context g s) :
    WP isa (.block zeroArgs) s fun t =>
      PtrAt t g.W .ebx (g.array 6) ∧ (t.gpr .ecx).toNat = 4 * g.words ∧ t.gpr .eax = 0 ∧ t.mem = s.mem ∧
      Keeps [.eax, .ecx, .edx, .ebx] s t := by
  obtain ⟨-, -, -, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  unfold zeroArgs
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C 6 (by decide) .ebx) fun a ⟨P, Ma, Ka⟩ => ?_)
  have Ca := C.keepMem Ka (by decide) Ma
  refine WP.block_append (WP.mono (WitnessRt.draw_ok v Ca) fun b ⟨D, Mb, Kb⟩ => ?_)
  refine wp_movS rfl fun d Dd _ => wp_movS rfl fun e E _ => WP.block_nil ⟨?_, ?_, E.gpr,
    by rw [E.mem, Dd.mem, Mb, Ma], (((Ka.mono (by decide)).widen Kb).widen Dd.keeps).widen E.keeps⟩
  · rw [PtrAt, E.other .ebx (by decide), Dd.other .ebx (by decide), Kb.1 .ebx (by decide)]; exact P
  · rw [E.other .ecx (by decide), Dd.gpr, D, BitVec.toNat_ofNat]; omega_using [words, bound]

open VG.Proof.Bignum.X86.PublicRt in
/-- `PublicRt.zeroLoop_ok` through `ebx`. -/
theorem zeroLoopB_ok {t₀ : State} {W : Addr} {L : Nat} (hw : Ws t₀ W L) {x N : Nat} (hN : 0 < N)
    (hx : x + 4 * N ≤ L) (hebx : PtrAt t₀ W .ebx x) (hecx : (t₀.gpr .ecx).toNat = 4 * N)
    (heax : t₀.gpr .eax = 0) :
    WP isa zeroLoop t₀
      fun u => Outside W x (4 * N) t₀.mem u.mem ∧ val32 u.mem W x N = 0 ∧ Keeps [.ebx, .ecx] t₀ u := by
  have hn := hw.nowrap
  unfold zeroLoop
  refine WP.mono (countLoop hN (fun j t => Keeps [.ebx, .ecx] t₀ t ∧ PtrAt t W .ebx (x + 4 * j) ∧
      (t.gpr .ecx).toNat = 4 * (N - j) ∧ Outside W x (4 * j) t₀.mem t.mem ∧ val32 t.mem W x j = 0) ?_
    ⟨Keeps.refl _ _, by simpa using hebx, by simpa using hecx, Outside.refl _ _ _ _, rfl⟩)
    fun u ⟨K, _, _, O, V⟩ => ⟨O, V, K⟩
  rintro j t hj ⟨Kt, ebx, ecx, O, V⟩
  have ht := hw.of_keeps Kt
  have eax : t.gpr .eax = 0 := by rw [Kt.1 _ (by decide)]; exact heax
  refine wp_storeS (ea_ptr ht ebx (d := 0) (by omega_using [hx, hj]))
    (ws_write ht (y := x + 4 * j + 0) (n := 4) (by omega_using [hx, hj])) fun s₁ m₁ => ?_
  refine wp_addS rfl fun s₂ u₂ _ => wp_subZ rfl fun s₃ u₃ z₃ => WP.block_nil ?_
  obtain ⟨c₁, c₂⟩ := count_zf ecx hj
  have ecx₂ : s₂.gpr .ecx = t.gpr .ecx := by rw [u₂.other _ (by decide), m₁.gpr]
  refine ⟨⟨((Kt.widen (m₁.keeps [])).widen u₂.keeps).widen u₃.keeps, ?_, by rw [u₃.gpr, ecx₂]; exact c₁, ?_, ?_⟩,
    by rw [z₃, ecx₂, c₂]⟩
  · rw [PtrAt, u₃.other _ (by decide), u₂.gpr, m₁.gpr]; exact ptr4 ebx
  · rw [u₃.mem, u₂.mem, m₁.mem, Nat.add_zero]
    exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [hx, hj, hn])).mono (by omega_using []) (by omega_using []))
  · rw [u₃.mem, u₂.mem, m₁.mem, Nat.add_zero, val32_store hn (by omega_using [hx, hj]), V, eax]; rfl

/-- The zeroing loop, from `zeroArgs`. -/
theorem zeroLoop_run {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) (P : PtrAt s g.W .ebx (g.array 6)) (count : (s.gpr .ecx).toNat = 4 * g.words)
    (zero : s.gpr .eax = 0) :
    WP isa zeroLoop s fun t =>
      Ready g c capacity p t ∧ val32 t.mem g.W (g.array 6) g.words = 0 ∧
      Outside g.W (g.array 6) (4 * g.words) s.mem t.mem ∧ Keeps [.ebx, .ecx] s t := by
  obtain ⟨fit, below, many, -⟩ := WitnessRt.fits v
  exact WP.mono (zeroLoopB_ok S.context.ws (N := g.words) (by omega_using [many]) fit P count zero)
    fun t ⟨O, V, Kt⟩ => ⟨S.keepRange v below fit Kt (by decide) (by decide) O, V, O, Kt⟩

theorem zero_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) :
    WP isa zero s fun t =>
      Ready g c capacity p t ∧ val32 t.mem g.W (g.array 6) g.words = 0 ∧
      Outside g.W (g.array 6) (4 * g.words) s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebx] s t := by
  unfold zero
  refine WP.seq (WP.mono (zeroArgs_ok v S.context) fun e ⟨P, count, zero, Me, K⟩ => ?_)
  have E : Ready g c capacity p e := S.keepSame K (by decide) (by decide) Me
  refine WP.mono (zeroLoop_run v E P count zero) fun t ⟨T, V, O, Kt⟩ => ⟨T, V, ?_, K.trans (Kt.mono (by decide))⟩
  rw [Me] at O
  exact O

/-- `ebx` at array 6 and `edx` its octets. -/
theorem topArgs_ok {g : Geometry} (v : g.Valid) {s : State} (C : Context g s) :
    WP isa (.block topArgs) s fun t =>
      PtrAt t g.W .ebx (g.array 6) ∧ t.gpr .edx = BitVec.ofNat 32 (8 * g.w) ∧ t.mem = s.mem ∧
      Keeps [.edx, .ebx] s t := by
  unfold topArgs
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v C 6 (by decide) .ebx) fun a ⟨P, Ma, Ka⟩ => ?_)
  refine WP.mono (WitnessRt.draw_ok v (C.keepMem Ka (by decide) Ma)) fun b ⟨D, Mb, Kb⟩ =>
    ⟨by rw [PtrAt, Kb.1 .ebx (by decide)]; exact P, D, by rw [Mb, Ma], (Ka.mono (by decide)).widen Kb⟩

/-- `2^31` in array 6's top word, from `topArgs`. -/
theorem topStore_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) (P : PtrAt s g.W .ebx (g.array 6)) (D : s.gpr .edx = BitVec.ofNat 32 (8 * g.w)) :
    WP isa (.block topStore) s fun t =>
      Ready g c capacity p t ∧ w32 t.mem g.W (g.array 6 + 4 * g.words - 4) = 2 ^ 31 ∧
      Outside g.W (g.array 6 + 4 * g.words - 4) 4 s.mem t.mem ∧ Keeps [.eax, .ebx] s t := by
  obtain ⟨fit, below, many, words⟩ := WitnessRt.fits v
  have bound := v.maxWidth
  have nowrap := S.scratch.nowrap
  unfold topStore
  refine wp_addS rfl fun d Dd _ => wp_subS rfl fun e E _ => wp_movS rfl fun f F _ => ?_
  have Kf : Keeps [.eax, .ebx] s f := ((Dd.keeps.mono (by decide)).widen E.keeps).widen F.keeps
  have hw := S.context.ws.of_keeps Kf
  have sum : PtrAt d g.W .ebx (g.array 6 + 4 * g.words) := by
    rw [PtrAt, Dd.gpr, ptr_add P, D, BitVec.toNat_ofNat]
    congr 2
    omega_using [words, bound]
  have ebp : PtrAt f g.W .ebx (g.array 6 + 4 * g.words - 4) := by
    rw [PtrAt, F.other .ebx (by decide), E.gpr, ptr_sub sum 4 (by change 4 ≤ _; omega_using [many])]
    rfl
  refine wp_storeS (ea_ptr hw ebp (d := 0) (by omega_using [fit, many]))
    (ws_write hw (y := g.array 6 + 4 * g.words - 4 + 0) (n := 4) (by omega_using [fit, many])) fun t T => WP.block_nil ?_
  have Mt : t.mem = s.mem.writeW (off g.W (g.array 6 + 4 * g.words - 4)) (f.gpr .eax) := by
    rw [T.mem, F.mem, E.mem, Dd.mem, Nat.add_zero]
  have O : Outside g.W (g.array 6 + 4 * g.words - 4) 4 s.mem t.mem := by
    rw [Mt]; exact writeW32_outside _ _ _ (by omega_using [fit, nowrap])
  have Kt := Kf.widen (T.keeps [])
  refine ⟨S.keepRange v (by omega_using [below, many]) (by omega_using [fit, many]) Kt (by decide) (by decide) O, ?_, O, Kt⟩
  rw [Mt, w32_write_self, F.gpr]
  rfl

/-- The top word of array 6 set to `2^31`. -/
theorem top_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) :
    WP isa (.block top) s fun t =>
      Ready g c capacity p t ∧ w32 t.mem g.W (g.array 6 + 4 * g.words - 4) = 2 ^ 31 ∧
      Outside g.W (g.array 6 + 4 * g.words - 4) 4 s.mem t.mem ∧ Keeps [.eax, .edx, .ebx] s t := by
  unfold top
  refine WP.block_append (WP.mono (topArgs_ok v S.context) fun a ⟨P, D, Ma, Ka⟩ => ?_)
  have A : Ready g c capacity p a := S.keepSame Ka (by decide) (by decide) Ma
  refine WP.mono (topStore_ok v A P D) fun t ⟨T, V, O, Kt⟩ => ⟨T, V, ?_, (Ka.mono (by decide)).trans (Kt.mono (by decide))⟩
  rw [Ma] at O
  exact O

theorem seed_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) :
    WP isa seed s fun t =>
      Ready g c capacity p t ∧ val32 t.mem g.W (g.array 6) g.words = 2 ^ (64 * g.w - 1) ∧
      Outside g.W (g.array 6) (4 * g.words) s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebx] s t := by
  obtain ⟨fit, below, many, words⟩ := WitnessRt.fits v
  have nowrap := S.scratch.nowrap
  unfold seed
  refine WP.seq (WP.mono (zero_ok v S) fun a ⟨A, Va, Oa, Ka⟩ => ?_)
  refine WP.mono (top_ok v A) fun t ⟨T, topT, Ot, Kt⟩ => ⟨T, ?_, Oa.trans (Ot.mono (by omega_using [many]) (by omega_using [many])),
    Ka.trans (Kt.mono (by decide))⟩
  have split := val32_succ t.mem g.W (g.array 6) (g.words - 1)
  have lowA := val32_succ a.mem g.W (g.array 6) (g.words - 1)
  rw [Nat.sub_add_cancel (by omega_using [many])] at split lowA
  have zeroLow : val32 a.mem g.W (g.array 6) (g.words - 1) = 0 := by omega
  have sameLow : val32 t.mem g.W (g.array 6) (g.words - 1) = val32 a.mem g.W (g.array 6) (g.words - 1) :=
    Ot.val32 (Or.inl (by omega_using [many])) (by omega_using [fit, nowrap])
  rw [split, sameLow, zeroLow, show g.array 6 + 4 * (g.words - 1) = g.array 6 + 4 * g.words - 4 by omega_using [many], topT,
    Nat.zero_add, ← Nat.pow_add]
  congr 1
  omega_using [many, words]

/-- One in array 6's lowest word, from `ebx` at array 6. -/
theorem oneStore_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) (P : PtrAt s g.W .ebx (g.array 6)) :
    WP isa (.block oneStore) s fun t =>
      Ready g c capacity p t ∧ t.mem = s.mem.writeW (off g.W (g.array 6)) (1#32) ∧
      Outside g.W (g.array 6) 4 s.mem t.mem ∧ Keeps [.eax] s t := by
  obtain ⟨fit, below, many, -⟩ := WitnessRt.fits v
  have nowrap := S.scratch.nowrap
  unfold oneStore
  refine wp_movS rfl fun d Dd _ => ?_
  have hw := S.context.ws.of_keeps Dd.keeps
  have ebp : PtrAt d g.W .ebx (g.array 6) := by rw [PtrAt, Dd.other .ebx (by decide)]; exact P
  refine wp_storeS (ea_ptr hw ebp (d := 0) (by omega_using [fit, many])) (ws_write hw (y := g.array 6 + 0) (n := 4) (by omega_using [fit, many]))
    fun t T => WP.block_nil ?_
  have Mt : t.mem = s.mem.writeW (off g.W (g.array 6)) (1#32) := by
    rw [T.mem, Dd.mem, Nat.add_zero, Dd.gpr]; rfl
  have Ot : Outside g.W (g.array 6) 4 s.mem t.mem := by rw [Mt]; exact writeW32_outside _ _ _ (by omega_using [fit, nowrap])
  have Kt : Keeps [.eax] s t := Dd.keeps.widen (T.keeps [])
  exact ⟨S.keepRange v below (by omega_using [fit, many]) Kt (by decide) (by decide) Ot, Mt, Ot, Kt⟩

theorem one_ok {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (S : Ready g c capacity p s) :
    WP isa one s fun t =>
      Ready g c capacity p t ∧ val32 t.mem g.W (g.array 6) g.words = 1 ∧
      Outside g.W (g.array 6) (4 * g.words) s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebx] s t := by
  obtain ⟨fit, below, many, words⟩ := WitnessRt.fits v
  have nowrap := S.scratch.nowrap
  unfold one
  refine WP.seq (WP.mono (zero_ok v S) fun a ⟨A, Va, Oa, Ka⟩ => ?_)
  refine WP.block_append (WP.mono (WitnessRt.ptr_short v A.context 6 (by decide) .ebx) fun b ⟨P, Mb, Kb⟩ => ?_)
  have B : Ready g c capacity p b := A.keepSame Kb (by decide) (by decide) Mb
  refine WP.mono (oneStore_ok v B P) fun t ⟨T, Mt, Ot, Kt⟩ => ?_
  rw [Mb] at Mt Ot
  refine ⟨T, ?_, Oa.trans (Ot.mono (by omega_using []) (by omega_using [many])), Ka.trans ((Kb.mono (by decide)).widen Kt)⟩
  have rest : val32 t.mem g.W (g.array 6 + 4) (g.words - 1) = val32 a.mem g.W (g.array 6 + 4) (g.words - 1) :=
    Ot.val32 (Or.inr (by omega_using [])) (by omega_using [fit, nowrap])
  have restZero : val32 a.mem g.W (g.array 6 + 4) (g.words - 1) = 0 := by
    have := Va
    rw [show g.words = g.words - 1 + 1 by omega_using [many], val32] at this
    omega_using [this]
  rw [show g.words = g.words - 1 + 1 by omega_using [many], val32, rest, restZero, Mt, w32_write_self]
  rfl

end VG.Proof.RsaKeyGen.X86.PrepareRt

end

end

/-! # R² in array 4 at the run-time width -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.PrepareRt
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.MillerRabin.X86
open VG.Impl.RsaKeyGen.X86.PrepareRt (r2)
open VG.Proof.RsaKeyGen.X86.PreparedR2 (Ready phaseRanges coreRanges ranges)

theorem r2_ok {mont : Prog isa} {name : String}
    (verified : Verified target mont (Proof.Rsa.Mont.mulContract abi 56))
    (noSp : NoSp mont) (stack : stackUse mont ≤ 56)
    {g : Geometry} (v : g.Valid) {s : State} {c capacity : Nat} {p : BitVec 32}
    (length : g.L = 8 * capacity) (S : Ready g c capacity p s)
    (odd : c % 2 = 1) (top : 2 ^ (64 * g.w - 1) ≤ c) :
    WP isa (r2 name mont) s fun t =>
      Ready g c capacity p t ∧
      val32 t.mem g.W (g.array 4) g.words = 2 ^ (64 * g.w) * 2 ^ (64 * g.w) % c ∧
      Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem t.mem ∧
      Keeps VG.Proof.Mont.X86.Dynamic.powerClob s t ∧ WorkspaceFrame g (ranges g) s.mem t.mem := by
  obtain ⟨fit6, -, -, words⟩ := WitnessRt.fits v
  have nowrap := S.scratch.nowrap
  unfold r2
  refine WP.seq (WP.seq (WP.mono (seed_ok v S) fun a ⟨A, Va, Oa, Ka⟩ => ?_))
  have Wa : WorkspaceFrame g (phaseRanges g) s.mem a.mem :=
    (WorkspaceFrame.of_outs nowrap (Outs.of_outside Oa (List.mem_singleton_self _))).cover fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(g.array 6, 8 * g.w), by simp [phaseRanges], Nat.le_refl _, by dsimp only; omega_using [words]⟩
  have Fa : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem a.mem :=
    (workspaceGlobalFrame (Outs.of_outside Oa (List.mem_singleton_self _)) fun r mem => by
      obtain rfl := List.mem_singleton.mp mem; exact fit6).mono fun r mem => List.mem_append_left _ mem
  refine WP.seq (WP.mono (doubles_ok v A odd top Va) fun b ⟨B, Vb, Wb, Fb, Kb⟩ => ?_)
  refine WP.mono (PreparedR2.squares_ready verified noSp stack v length B odd Vb) fun d ⟨D, Vd⟩ => ?_
  have K : Keeps VG.Proof.Mont.X86.Dynamic.powerClob s d :=
    (((Ka.mono (by decide)).trans Kb).widen D.keeps)
  have W : WorkspaceFrame g (coreRanges g) s.mem d.mem :=
    ((Wa.trans Wb).mono fun r mem => List.mem_append_left _ mem).trans
      (D.workspace.mono fun r mem => List.mem_append_right _ mem)
  have F : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) s.mem d.mem := (Fa.trans Fb).trans D.memory
  have A := D.ready
  refine WP.mono (copy_ok v A.context 4 6 (by decide) (by decide)) fun t ⟨copy, O, Kt, C⟩ => ?_
  have Ot := WorkspaceFrame.of_outs A.scratch.nowrap (Outs.of_outside O (List.mem_singleton_self _))
  have Mt := A.modulus.keep v Ot
    (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact Or.inl (by have := v.arrayHeader 4; omega))
    (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact Or.inl (g.arrayBefore (by decide)))
  have fit : g.array 4 + 4 * g.words ≤ g.L := v.arrayFit (by decide)
  have caller := A.caller.keepOuts Kt (by decide) (Outs.of_outside O (List.mem_singleton_self _))
    (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact fit)
  have Ft : Frame ([⟨g.W, g.L⟩] ++ [below p 80]) d.mem t.mem :=
    (workspaceGlobalFrame (Outs.of_outside O (List.mem_singleton_self _))
      (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact fit)).mono
      (fun r mem => List.mem_append_left _ mem)
  exact ⟨⟨C, Mt, caller, A.scratch.of_keeps Kt (by decide)⟩,
    copy.trans Vd, F.trans Ft, K.widen Kt,
    (W.mono (fun r mem => List.mem_append_left _ mem)).trans
      (Ot.mono (fun r mem => List.mem_append_right _ mem))⟩

end VG.Proof.RsaKeyGen.X86.PrepareRt
