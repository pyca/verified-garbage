module

public import VerifiedGarbage.Impl.Gcm.X86_64.Prepare16
public import VerifiedGarbage.Impl.Gcm.X86_64.PrepareZ
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
public import VerifiedGarbage.Proof.Gcm.PreparedPowers
public import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Exec
public import VerifiedGarbage.Proof.Gcm.X86_64.PrepareAvx.Step
public import VerifiedGarbage.Proof.Gcm.X86_64.PrepareCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Bcast
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.ZFrame
import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Ghash
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Base
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Ok
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Setup
import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Pow


/-!
# Preparing a key context's powers on 512-bit registers

`prepare_ok`: `PrepareZ.prepare` writes the 48 prepared powers. `setupG` and
the stores of pairs 0–7 are `Prepare.prepare`'s (`Prepare.stored`); each
table (`StitchZ.table_ok`, with `r11` at pair 0) multiplies pairs 0–7, lane
by lane, by the power it broadcasts (`H'¹⁶`, then `H'³²`, which the first
table stored), and a reduced product of two prepared powers is the prepared
power of their sum (`prod_prepared`). `prepareFlagged_verified`: `prepare`
after setting the count to 48, by `Spec.Gcm.prepareContract`, with the
constant time of `PrepareCT.lean`.
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.PrepareZ

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Impl.Gcm.X86_64.Pclmul (at_ poly)
open VG.Impl.Gcm.X86_64.Stitch (setupG storesK pregs)
open VG.Impl.Gcm.X86_64.PrepareZ (table prepare)
open VG.Proof.Gcm.X86_64.Pclmul (Prod reduceB eq_prepared x_φ_prepared φ_reduceB)
open VG.Proof.Gcm.X86_64.Stitch (setupG_ok' storesK_ok in_sub_int)
open VG.Proof.Gcm.X86_64.Prepare (PrepOk stored vzu_ok pregs_rev_length verified_of)
open VG.Spec.Gcm (Block hpow)

/-- A reduced product of two prepared powers is the prepared power of their
sum. -/
theorem prod_prepared {H a b : Block} {m n : Nat} (ha : a = Spec.Gcm.preparedPower (hpow H m))
    (hb : b = Spec.Gcm.preparedPower (hpow H n)) :
    reduceB (Prod.zero.acc a b) = Spec.Gcm.preparedPower (hpow H (m + n)) := by
  apply eq_prepared
  rw [φ_reduceB, Prod.val_acc, Prod.val_zero, zero_add, pow_add, ← x_φ_prepared H m, ← x_φ_prepared H n, ha, hb]
  grind

/-- `mov r11, rdi; add r11, 256`. -/
theorem r11_ok (s : State) :
    WP isa (.block [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm 256)]) s fun s' =>
      s'.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 256 ∧ (∀ q, q ≠ .r11 → s'.gpr q = s.gpr q) ∧
      (∀ x l, s'.zlane x l = s.zlane x l) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain e : BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 := by decide
  apply WP.of_runBlock
  simp only [↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags,
    State.setFlags, isa, State.setReg, e, Option.map_some, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  exact ⟨trivial, fun q hq => by simp only [hq, ↓reduceIte], fun _ _ => rfl, trivial, trivial, trivial⟩

/-- `PrepareZ.prepare`: the 48 prepared powers of the hash subkey at `C + 240`
into pairs 0–23 of the context at `C`, nothing else written. -/
theorem prepare_ok {s₀ : State} (hw : InRegions s₀.wr (s₀.gpr .rdi) 1024)
    (hwrap : (s₀.gpr .rdi).toNat + 1024 ≤ 2 ^ 64) :
    WP isa prepare s₀ (PrepOk s₀) := by
  set C := s₀.gpr .rdi with hC
  set H := Spec.Gcm.ctxH s₀.mem C with hH
  obtain hk : InRegions (s₀.rd ++ s₀.wr) C 256 := by
    obtain ⟨r, hr, hc⟩ := hw
    exact ⟨r, List.mem_append_right _ hr, by simp only [Region.Contains] at hc ⊢; omega_arith⟩
  simp only [prepare, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (setupG_ok' hk) fun s₁ ⟨_, l1, pw, g₁, m₁, rd₁, wr₁⟩ => ?_
  obtain r₁ : s₁.gpr .rdi = C := g₁ _ (by decide)
  -- Pairs 0–7.
  rw [WP.block_append_iff]
  refine WP.mono (storesK_ok .rdi pregs.reverse 8 s₁
    (fun k hk' => by rw [wr₁, r₁]; exact in_sub_int hw (by rw [pregs_rev_length] at hk'; omega_arith))
    (by rw [r₁, pregs_rev_length]; exact Nat.le_trans (by omega_arith) hwrap))
    fun s₂ ⟨sv₂, fr₂, g₂, rd₂, wr₂, ln₂⟩ => ?_
  rw [r₁] at sv₂ fr₂
  obtain P0 := stored (H := H) (j := 8) (d := 0) rfl (by decide) sv₂ (fun k hk l hl => by
    rw [pw k hk l hl, Nat.add_zero]; rfl)
  obtain P0' : ∀ i < 8, ∀ l < 2, s₂.mem.readW (C + BitVec.ofNat 64 (256 + 32 * i + 16 * l)) 128 =
      Spec.Gcm.preparedPower (hpow H (2 * i + 2 - l)) := fun i hi l hl => by
    have := P0 i hi l hl
    rwa [show 8 - 8 + i = i by omega_arith] at this
  -- The reduction constant in every lane of `zmm1`.
  rw [WP.block_append_iff]
  refine WP.mono (Proof.AesGcm.X86_64.Short.bcast_ok .xmm1 s₂) fun s₃ ⟨b₃, f₃⟩ => ?_
  obtain h1₃ : ∀ l < 4, s₃.zlane .xmm1 l = poly := fun l hl => by
    rw [b₃ l hl]
    have := l1 0 (by decide)
    rw [← ln₂ .xmm1 0] at this
    simpa [State.lane] using this
  -- `r11` at pair 0.
  rw [WP.block_append_iff]
  refine WP.mono (r11_ok s₃) fun s₄ ⟨e₄, g₄, z₄, m₄, rd₄, wr₄⟩ => ?_
  obtain c₄ : s₄.gpr .rdi = C := by rw [g₄ _ (by decide), f₃.gpr, g₂, r₁]
  obtain q₄ : s₄.gpr .r11 = C + BitVec.ofNat 64 256 := by rw [e₄, f₃.gpr, g₂, r₁]
  obtain wr₄' : s₄.wr = s₀.wr := by rw [wr₄, f₃.wr, wr₂, wr₁]
  obtain mem₄ : s₄.mem = s₂.mem := by rw [m₄, f₃.mem]
  obtain hin₄ : InRegions s₄.wr (s₄.gpr .r11) 768 := by
    rw [wr₄', q₄]; exact Stitch.in_sub hw (by decide)
  obtain h1₄ : ∀ l < 4, s₄.zlane .xmm1 l = poly := fun l hl => by rw [z₄]; exact h1₃ l hl
  -- The address of pair `i`, lane `l`, from `r11`.
  obtain addr : ∀ o i l : Nat, C + BitVec.ofNat 64 256 + BitVec.ofNat 64 (o + (32 * i + 16 * l)) =
      C + BitVec.ofNat 64 (256 + o + 32 * i + 16 * l) := fun o i l => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega_arith
  -- The powers at `r11`, as `table_ok` reads them.
  obtain src₄ : ∀ k < 4, ∀ l < 4, StitchZ.pw16 s₄ k l =
      Spec.Gcm.preparedPower (hpow H (2 * (2 * k + l / 2) + 2 - l % 2)) := fun k hk l hl => by
    have := P0' (2 * k + l / 2) (by omega_arith) (l % 2) (by omega_arith)
    rw [StitchZ.pw16, q₄, mem₄, show 64 * k + 16 * l = 0 + (32 * (2 * k + l / 2) + 16 * (l % 2)) by omega_arith, addr]
    rw [show 256 + 0 + 32 * (2 * k + l / 2) + 16 * (l % 2) = 256 + 32 * (2 * k + l / 2) + 16 * (l % 2) by omega_arith]
    exact this
  -- Pairs 8–15.
  rw [WP.block_append_iff]
  refine WP.mono (StitchZ.table_ok 256 224 (L := 768) (by decide) (by decide) (by decide) (by decide) s₄ hin₄ h1₄)
    fun s₅ ⟨g₅, rd₅, wr₅, f₅, e₅, x₅⟩ => ?_
  obtain v16 : s₄.mem.readW (C + BitVec.ofNat 64 256 + BitVec.ofNat 64 224) 128 =
      Spec.Gcm.preparedPower (hpow H 16) := by
    have := P0' 7 (by decide) 0 (by decide)
    rw [mem₄, show (224 : Nat) = 0 + (32 * 7 + 16 * 0) by rfl, addr]
    exact this
  obtain T1 : ∀ k < 4, ∀ l < 4, s₅.mem.readW (C + BitVec.ofNat 64 (256 + 256 + 64 * k + 16 * l)) 128 =
      Spec.Gcm.preparedPower (hpow H (2 * (2 * k + l / 2) + 2 - l % 2 + 16)) := fun k hk l hl => by
    have := e₅ k hk l hl
    rw [q₄, show 256 + 64 * k + 16 * l = 256 + (32 * (2 * k + l / 2) + 16 * (l % 2)) by omega_arith, addr,
      src₄ k hk l hl, v16, prod_prepared rfl rfl] at this
    rw [show 256 + 256 + 64 * k + 16 * l = 256 + 256 + 32 * (2 * k + l / 2) + 16 * (l % 2) by omega_arith]
    exact this
  -- Pairs 16–23.
  obtain q₅ : s₅.gpr .r11 = C + BitVec.ofNat 64 256 := by rw [g₅, q₄]
  obtain h1₅ : ∀ l < 4, s₅.zlane .xmm1 l = poly := fun l hl => by
    rw [x₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) l hl]; exact h1₄ l hl
  rw [WP.block_append_iff]
  refine WP.mono (StitchZ.table_ok 512 480 (L := 768) (by decide) (by decide) (by decide) (by decide) s₅
    (by rw [g₅, wr₅]; exact hin₄) h1₅) fun s₆ ⟨g₆, rd₆, wr₆, f₆, e₆, x₆⟩ => ?_
  -- The first table kept the powers at `r11`.
  obtain src₅ : ∀ k < 4, ∀ l < 4, StitchZ.pw16 s₅ k l = StitchZ.pw16 s₄ k l := fun k hk l hl => by
    simp only [StitchZ.pw16, g₅]
    exact StitchZ.keep256 f₅ (by omega_arith) (by decide) (by omega_arith)
  obtain v32 : s₅.mem.readW (C + BitVec.ofNat 64 256 + BitVec.ofNat 64 480) 128 =
      Spec.Gcm.preparedPower (hpow H 32) := by
    have := T1 3 (by decide) 2 (by decide)
    rw [ show (480 : Nat) = 256 + (32 * 7 + 16 * 0) by rfl, addr]
    exact this
  obtain T2 : ∀ k < 4, ∀ l < 4, s₆.mem.readW (C + BitVec.ofNat 64 (256 + 512 + 64 * k + 16 * l)) 128 =
      Spec.Gcm.preparedPower (hpow H (2 * (2 * k + l / 2) + 2 - l % 2 + 32)) := fun k hk l hl => by
    have := e₆ k hk l hl
    rw [q₅, show 512 + 64 * k + 16 * l = 512 + (32 * (2 * k + l / 2) + 16 * (l % 2)) by omega_arith, addr,
      src₅ k hk l hl, src₄ k hk l hl, v32, prod_prepared rfl rfl] at this
    rw [show 256 + 512 + 64 * k + 16 * l = 256 + 512 + 32 * (2 * k + l / 2) + 16 * (l % 2) by omega_arith]
    exact this
  refine WP.mono (vzu_ok s₆) fun s ⟨g, m, rd, wr⟩ => ⟨fun k hk l hl => ?_, ?_, fun r hr h11 => ?_, ?_, ?_⟩
  · -- Each pair from its table, kept by the later one.
    rw [m]
    obtain keep : ∀ {t t' : State} {o : Nat}, Frame [⟨C + BitVec.ofNat 64 256 + BitVec.ofNat 64 o, 256⟩] t.mem t'.mem →
        256 + 32 * k + 16 * l + 16 ≤ 256 + o ∨ 256 + o + 256 ≤ 256 + 32 * k + 16 * l → o + 256 ≤ 768 →
        t'.mem.readW (C + BitVec.ofNat 64 (256 + 32 * k + 16 * l)) 128 =
          t.mem.readW (C + BitVec.ofNat 64 (256 + 32 * k + 16 * l)) 128 := fun {t t' o} f h ho => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at f
      exact StitchZ.keep256 f (by omega_arith) (by omega_arith) (by omega_arith)
    rw [q₅] at f₆
    rw [q₄] at f₅
    rcases (by omega_arith : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ 16 ≤ k) with h | ⟨h, h'⟩ | h
    · rw [keep f₆ (by omega_arith) (by decide), keep f₅ (by omega_arith) (by decide), mem₄]
      exact P0' k h l hl
    · rw [keep f₆ (by omega_arith) (by decide)]
      have := T1 ((k - 8) / 2) (by omega_arith) (2 * ((k - 8) % 2) + l) (by omega_arith)
      rw [show 256 + 256 + 64 * ((k - 8) / 2) + 16 * (2 * ((k - 8) % 2) + l) = 256 + 32 * k + 16 * l by omega_arith,
        show 2 * (2 * ((k - 8) / 2) + (2 * ((k - 8) % 2) + l) / 2) + 2 - (2 * ((k - 8) % 2) + l) % 2 + 16 =
          2 * k + 2 - l by omega_arith] at this
      exact this
    · have := T2 ((k - 16) / 2) (by omega_arith) (2 * ((k - 16) % 2) + l) (by omega_arith)
      rw [show 256 + 512 + 64 * ((k - 16) / 2) + 16 * (2 * ((k - 16) % 2) + l) = 256 + 32 * k + 16 * l by omega_arith,
        show 2 * (2 * ((k - 16) / 2) + (2 * ((k - 16) % 2) + l) / 2) + 2 - (2 * ((k - 16) % 2) + l) % 2 + 32 =
          2 * k + 2 - l by omega_arith] at this
      exact this
  · rw [m]
    obtain sub : ∀ {a : Nat}, a + 256 ≤ 1024 → 256 ≤ a → ∀ r ∈ [(⟨C + BitVec.ofNat 64 a, 256⟩ : Region)],
        ∃ r' ∈ [(⟨C + BitVec.ofNat 64 256, 768⟩ : Region)], Region.Sub r r' := fun h h' r hr =>
      ⟨_, List.mem_singleton_self _, by obtain rfl := List.mem_singleton.mp hr; exact Offset.sub C h' (by omega_arith)⟩
    obtain e5 : C + BitVec.ofNat 64 256 + BitVec.ofNat 64 256 = C + BitVec.ofNat 64 512 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain e6 : C + BitVec.ofNat 64 256 + BitVec.ofNat 64 512 = C + BitVec.ofNat 64 768 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [q₄, e5] at f₅
    rw [q₅, e6] at f₆
    rw [← m₁]
    exact ((fr₂.sub (sub (by decide) (by decide))).trans (by rw [← mem₄]; exact f₅.sub (sub (by decide) (by decide)))).trans
      (f₆.sub (sub (by decide) (by decide)))
  · rw [g, g₆, g₅, g₄ r h11, f₃.gpr, g₂, g₁ r hr]
  · rw [rd, rd₆, rd₅, rd₄, f₃.rd, rd₂, rd₁]
  · rw [wr, wr₆, wr₅, wr₄']

/-- `prepare` after setting the count to 48, on the prepared key context. -/
theorem prepareFlagged_verified :
    Verified X86_64.target (Impl.Gcm.X86_64.Flag.prepareFlagged 48 prepare) (Spec.Gcm.prepareContract X86_64.abi) :=
  Prepare.flagged_verified (Or.inr rfl) prepare
    (fun _ hw hwrap => WP.mono (prepare_ok hw hwrap) fun _ h => ⟨h, h.2.1⟩) (by decide +kernel)
    Prepare.flaggedZ_ct

end VG.Proof.Gcm.X86_64.PrepareZ

end

/-!
# `vg_aes_gcm_prepare16_vpclmul`

`Prepare16.prepare16`: the setup leaves `H'` in `xmm3`, and each step of
`plan` computes a pair from two the registers hold, in each lane (on the
SSE code of `PrepareAvx`, `WP.lanes`), or puts two lower lanes together, or
stores a pair. `Inv` says which power each lane of each register holds, and
which pairs are stored; `valid`, decided on the plan, checks each step
against it (`op_ok`).
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.Prepare16

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Impl.Gcm.X86_64.Prepare16 (Op plan setup mulD fold prepare16)
open VG.Impl.Gcm.X86_64.Stitch (storesK)
open VG.Impl.Gcm.X86_64.PrepareAvx (sqS mulDS)
open VG.Proof.Gcm.X86_64.PrepareAvx (sqS_ok mulDS_ok scratch not_scratch)
open VG.Proof.Gcm.X86_64.Pclmul (Only eq_prepared const_ok ldrev_ok hInv_ok rev_eq)
open VG.Proof.Gcm.X86_64.Stitch (in_sub_int storesK_ok)
open VG.Proof.Gcm.X86_64.Prepare (bytesAt_frame satState)
open VG.Spec.Gcm (Block hpow)

/-- What `vg_aes_gcm_prepare16` does from `s₀`: the 16 prepared powers of the
hash subkey at `C + 240` into pairs 0–7 of the context at `C`, nothing else
written, and the registers but `rax` kept. -/
def PrepOk16 (s₀ s : State) : Prop :=
  (∀ k < 8, ∀ l < 2, s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (256 + 32 * k + 16 * l)) 128 =
    Spec.Gcm.preparedPower (Spec.Gcm.hpow (Spec.Gcm.ctxH s₀.mem (s₀.gpr .rdi)) (2 * k + 2 - l))) ∧
  Frame [⟨s₀.gpr .rdi + BitVec.ofNat 64 256, 256⟩] s₀.mem s.mem ∧
  (∀ r, r ≠ .rax → s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr

/-! ## The steps, lane by lane -/

theorem lane_sq {d a : XReg} (ha8 : a ≠ .xmm8) (ha10 : a ≠ .xmm10) (hd8 : d ≠ .xmm8) (hd10 : d ≠ .xmm10) :
    laneSseBlock (Impl.Gcm.X86_64.Prepare16.sq d a) = some (sqS d a) := by
  simp [Impl.Gcm.X86_64.Prepare16.sq, fold, sqS, Impl.Gcm.X86_64.Pclmul.fold, laneSseBlock, laneSse, laneSseV, VBinOp.sse,
    ha8, ha10, Ne.symm hd8, Ne.symm hd10]

theorem lane_mulD {d a b : XReg} (ha8 : a ≠ .xmm8) (ha9 : a ≠ .xmm9) (ha10 : a ≠ .xmm10) (ha11 : a ≠ .xmm11)
    (hb8 : b ≠ .xmm8) (hb9 : b ≠ .xmm9) (hb10 : b ≠ .xmm10) (hb11 : b ≠ .xmm11)
    (hd9 : d ≠ .xmm9) (hd10 : d ≠ .xmm10) :
    laneSseBlock (mulD d a b) = some (mulDS d a b) := by
  simp [mulD, fold, mulDS, Impl.Gcm.X86_64.Pclmul.fold, laneSseBlock, laneSse, laneSseV, VBinOp.sse, ha8,
    ha9, ha10, ha11, hb8, hb9, hb10, hb11, Ne.symm hd9, Ne.symm hd10]

/-- What a lane-wise step keeps. -/
structure Keep (rs : List XReg) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  lane : ∀ r, r ∉ rs → ∀ l < 2, s'.lane r l = s.lane r l

theorem keep_of {rs : List XReg} {s s' : State} (k : VKeep s s')
    (o : ∀ l < 2, Only rs (s.proj l) (s'.proj l)) : Keep rs s s' :=
  ⟨k.gpr, k.mem, k.rd, k.wr, fun r hr l hl => by simpa using (o l hl).xmm r hr⟩

theorem sqY_ok {d a : XReg} (s : State) (ha8 : a ≠ .xmm8) (ha10 : a ≠ .xmm10)
    (hd8 : d ≠ .xmm8) (hd10 : d ≠ .xmm10) (hd11 : d ≠ .xmm11) (h1 : ∀ l < 2, s.lane .xmm1 l = poly) :
    WP isa (.block (Impl.Gcm.X86_64.Prepare16.sq d a)) s fun s' =>
      (∀ l < 2, φ (s'.lane d l) = x * φ (s.lane a l) * φ (s.lane a l)) ∧
      Keep [.xmm8, .xmm10, .xmm11, d] s s' :=
  WP.mono (WP.lanes (lane_sq ha8 ha10 hd8 hd10) fun l hl =>
      sqS_ok d a (s.proj l) ha8 ha10 hd8 hd10 hd11 (by simpa using h1 l hl))
    fun s' ⟨k, q⟩ => ⟨fun l hl => by simpa using (q l hl).1, keep_of k fun l hl => (q l hl).2⟩

theorem mulY_ok {d a b : XReg} (s : State) (ha8 : a ≠ .xmm8) (ha9 : a ≠ .xmm9) (ha10 : a ≠ .xmm10)
    (ha11 : a ≠ .xmm11) (hb8 : b ≠ .xmm8) (hb9 : b ≠ .xmm9) (hb10 : b ≠ .xmm10) (hb11 : b ≠ .xmm11)
    (hd8 : d ≠ .xmm8) (hd9 : d ≠ .xmm9) (hd10 : d ≠ .xmm10) (hd11 : d ≠ .xmm11)
    (h1 : ∀ l < 2, s.lane .xmm1 l = poly) :
    WP isa (.block (mulD d a b)) s fun s' =>
      (∀ l < 2, φ (s'.lane d l) = x * φ (s.lane a l) * φ (s.lane b l)) ∧
      Keep [.xmm8, .xmm9, .xmm10, .xmm11, d] s s' :=
  WP.mono (WP.lanes (lane_mulD ha8 ha9 ha10 ha11 hb8 hb9 hb10 hb11 hd9 hd10) fun l hl =>
      mulDS_ok d a b (s.proj l) ha8 ha9 ha10 hb8 hb9 hb10 hb11 hd8 hd9 hd10 hd11 (by simpa using h1 l hl))
    fun s' ⟨k, q⟩ => ⟨fun l hl => by simpa using (q l hl).1, keep_of k fun l hl => (q l hl).2⟩

theorem ins_ok (d a b : XReg) (s : State) :
    WP isa (.block [.vop (.vinserti128 d a b 1)]) s fun s' =>
      s'.lane d 0 = s.lane a 0 ∧ s'.lane d 1 = s.lane b 0 ∧ Keep [d] s s' := by
  rw [WP.block_cons_iff]
  refine ⟨_, rfl, WP.block_nil ⟨?_, ?_, rfl, rfl, rfl, rfl, fun r hr l hl => ?_⟩⟩
  · simp [VOp.exec, State.setV, State.lane]
  · simp [VOp.exec, State.setV, State.lane]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> simp [hr, VOp.exec, State.setV, State.lane]

/-! ## The plan -/

/-- The power `H'ᵉ` lane `l` of `r` holds, if `e` is known. -/
def Holds (H : Block) (t : State) (r : XReg) (l : Nat) (e : Option Nat) : Prop :=
  ∀ n, e = some n → x * φ (t.lane r l) = φ H ^ n

/-- The powers of the registers: of each lane, if known. -/
abbrev Env := List (XReg × Option Nat × Option Nat)

/-- The power of a product, if both are known. -/
def addE (a b : Option Nat) : Option Nat := a.bind fun m => b.map (m + ·)

/-- No step reads or writes a scratch register; each step's operands hold
powers; each pair stored is the pair of its place, one of the first `N`. -/
def valid (N : Nat) : Env → List Op → Bool
  | _, [] => true
  | env, .sq d a :: ops =>
    !scratch.contains d && !scratch.contains a &&
    (match env.lookup a with
     | some (a0, a1) => valid N ((d, a0.map (2 * ·), a1.map (2 * ·)) :: env) ops
     | none => false)
  | env, .mul d a b :: ops =>
    !scratch.contains d && !scratch.contains a && !scratch.contains b &&
    (match env.lookup a, env.lookup b with
     | some (a0, a1), some (b0, b1) => valid N ((d, addE a0 b0, addE a1 b1) :: env) ops
     | _, _ => false)
  | env, .ins d a b :: ops =>
    !scratch.contains d &&
    (match env.lookup a, env.lookup b with
     | some (a0, _), some (b0, _) => valid N ((d, a0, b0) :: env) ops
     | _, _ => false)
  | env, .st r k :: ops =>
    decide (k < N) && env.lookup r == some (some (2 * k + 2), some (2 * k + 1)) && valid N env ops

/-- The pairs stored by the steps, and before them. -/
def storedAfter : List Nat → List Op → List Nat
  | S, [] => S
  | S, .st _ k :: ops => storedAfter (k :: S) ops
  | S, _ :: ops => storedAfter S ops

/-- What holds between steps, storing pairs 0 to `N - 1`. -/
structure Inv (N : Nat) (H : Block) (C : Addr) (m₀ : Mem) (env : Env) (S : List Nat) (t : State) : Prop where
  h1 : ∀ l < 2, t.lane .xmm1 l = poly
  pw : ∀ r e0 e1, env.lookup r = some (e0, e1) → r ∉ scratch ∧ Holds H t r 0 e0 ∧ Holds H t r 1 e1
  st : ∀ k ∈ S, k < N ∧ ∀ l < 2, t.mem.readW (C + BitVec.ofNat 64 (256 + 32 * k + 16 * l)) 128 =
    Spec.Gcm.preparedPower (hpow H (2 * k + 2 - l))
  fr : Frame [⟨C + BitVec.ofNat 64 256, 32 * N⟩] m₀ t.mem
  rdi : t.gpr .rdi = C
  wr : InRegions t.wr C 1024
  wrap : C.toNat + 1024 ≤ 2 ^ 64
  n24 : N ≤ 24

theorem lookup_cons {env : Env} {d r : XReg} {v : Option Nat × Option Nat} :
    ((d, v) :: env).lookup r = if r = d then some v else env.lookup r := by
  rw [List.lookup_cons]
  by_cases h : r = d
  · subst h; simp
  · rw [beq_false_of_ne h]; simp [h]

/-- A register step: `d` gets `v`, and the registers `rs` (scratch, and `d`)
are all it writes. -/
theorem Inv.set {N : Nat} {H : Block} {C : Addr} {m₀ : Mem} {env : Env} {S : List Nat} {t t' : State} {d : XReg}
    {v : Option Nat × Option Nat} (hi : Inv N H C m₀ env S t) (hd : d ∉ scratch)
    (k : Keep [.xmm8, .xmm9, .xmm10, .xmm11, d] t t')
    (h0 : Holds H t' d 0 v.1) (h1 : Holds H t' d 1 v.2) :
    Inv N H C m₀ ((d, v) :: env) S t' := by
  obtain ⟨d1, d8, d9, d10, d11⟩ := not_scratch hd
  refine ⟨fun l hl => ?_, fun r e0 e1 hr => ?_, fun j hj => ?_, by rw [k.mem]; exact hi.fr,
    by rw [k.gpr]; exact hi.rdi, by rw [k.wr]; exact hi.wr, hi.wrap, hi.n24⟩
  · rw [k.lane _ (by simp [Ne.symm d1]) l hl]; exact hi.h1 l hl
  · rw [lookup_cons] at hr
    split at hr
    · next hrd => subst hrd; cases hr; exact ⟨hd, h0, h1⟩
    · next hrd =>
      obtain ⟨hs, p0, p1⟩ := hi.pw r e0 e1 hr
      obtain ⟨-, r8, r9, r10, r11⟩ := not_scratch hs
      have kr : ∀ l < 2, t'.lane r l = t.lane r l := k.lane r (by simp [r8, r9, r10, r11, hrd])
      exact ⟨hs, fun n hn => by rw [kr 0 (by decide)]; exact p0 n hn,
        fun n hn => by rw [kr 1 (by decide)]; exact p1 n hn⟩
  · rw [k.mem]; exact hi.st j hj

theorem keep_weaken {rs rs' : List XReg} {s s' : State} (k : Keep rs s s') (h : ∀ r ∈ rs, r ∈ rs') :
    Keep rs' s s' := ⟨k.gpr, k.mem, k.rd, k.wr, fun r hr => k.lane r fun h' => hr (h r h')⟩

theorem pow_mul {H : Block} {a b d : Q} {m n : Nat} (hd : d = x * a * b) (ha : x * a = φ H ^ m)
    (hb : x * b = φ H ^ n) : x * d = φ H ^ (m + n) := by
  rw [hd, show x * (x * a * b) = (x * a) * (x * b) by ring, ha, hb, pow_add]

theorem holds_mul {H : Block} {t t' : State} {d a b : XReg} {l : Nat} {ea eb : Option Nat}
    (he : φ (t'.lane d l) = x * φ (t.lane a l) * φ (t.lane b l)) (ha : Holds H t a l ea)
    (hb : Holds H t b l eb) : Holds H t' d l (addE ea eb) := fun n hn => by
  simp only [addE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
  obtain ⟨m, hm, n', hn', rfl⟩ := hn
  exact pow_mul he (ha m hm) (hb n' hn')

theorem holds_sq {H : Block} {t t' : State} {d a : XReg} {l : Nat} {ea : Option Nat}
    (he : φ (t'.lane d l) = x * φ (t.lane a l) * φ (t.lane a l)) (ha : Holds H t a l ea) :
    Holds H t' d l (ea.map (2 * ·)) := fun n hn => by
  simp only [Option.map_eq_some_iff] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  rw [two_mul]; exact pow_mul he (ha m hm) (ha m hm)

/-- One step. -/
theorem op_ok {N : Nat} {H : Block} {C : Addr} {m₀ : Mem} {env : Env} {S : List Nat} {op : Op}
    {ops : List Op} (hv : valid N env (op :: ops) = true) (t : State) (hi : Inv N H C m₀ env S t) :
    WP isa (.block op.code) t fun t' =>
      ∃ env', valid N env' ops = true ∧ Inv N H C m₀ env' (storedAfter S [op]) t' ∧
        (∀ q, q ≠ .rax → t'.gpr q = t.gpr q) ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  cases op with
  | sq d a =>
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hv
    obtain ⟨⟨hd, ha⟩, hm⟩ := hv
    obtain ⟨-, a8, -, a10, -⟩ := not_scratch ha
    obtain ⟨-, d8, -, d10, d11⟩ := not_scratch hd
    revert hm
    cases hl : env.lookup a with
    | none => simp
    | some p =>
      obtain ⟨a0, a1⟩ := p
      intro hm
      obtain ⟨-, pa0, pa1⟩ := hi.pw a a0 a1 hl
      refine WP.mono (sqY_ok t a8 a10 d8 d10 d11 hi.h1) fun t' ⟨e, k⟩ =>
        ⟨_, hm, hi.set hd (keep_weaken k fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h <;> simp [h])
          (holds_sq (e 0 (by decide)) pa0) (holds_sq (e 1 (by decide)) pa1),
          fun q _ => by rw [k.gpr], k.rd, k.wr⟩
  | mul d a b =>
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hv
    obtain ⟨⟨⟨hd, ha⟩, hb⟩, hm⟩ := hv
    obtain ⟨-, a8, a9, a10, a11⟩ := not_scratch ha
    obtain ⟨-, b8, b9, b10, b11⟩ := not_scratch hb
    obtain ⟨-, d8, d9, d10, d11⟩ := not_scratch hd
    revert hm
    cases hla : env.lookup a with
    | none => simp
    | some p =>
      cases hlb : env.lookup b with
      | none => simp
      | some q =>
        obtain ⟨a0, a1⟩ := p
        obtain ⟨b0, b1⟩ := q
        intro hm
        obtain ⟨-, pa0, pa1⟩ := hi.pw a a0 a1 hla
        obtain ⟨-, pb0, pb1⟩ := hi.pw b b0 b1 hlb
        exact WP.mono (mulY_ok t a8 a9 a10 a11 b8 b9 b10 b11 d8 d9 d10 d11 hi.h1) fun t' ⟨e, k⟩ =>
          ⟨_, hm, hi.set hd k (holds_mul (e 0 (by decide)) pa0 pb0) (holds_mul (e 1 (by decide)) pa1 pb1),
            fun q _ => by rw [k.gpr], k.rd, k.wr⟩
  | ins d a b =>
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hv
    obtain ⟨hd, hm⟩ := hv
    revert hm
    cases hla : env.lookup a with
    | none => simp
    | some p =>
      cases hlb : env.lookup b with
      | none => simp
      | some q =>
        obtain ⟨a0, a1⟩ := p
        obtain ⟨b0, b1⟩ := q
        intro hm
        obtain ⟨-, pa0, -⟩ := hi.pw a a0 a1 hla
        obtain ⟨-, pb0, -⟩ := hi.pw b b0 b1 hlb
        exact WP.mono (ins_ok d a b t) fun t' ⟨e0, e1, k⟩ =>
          ⟨_, hm, hi.set hd (keep_weaken k fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr])
            (fun n hn => by rw [e0]; exact pa0 n hn) (fun n hn => by rw [e1]; exact pb0 n hn),
            fun q _ => by rw [k.gpr], k.rd, k.wr⟩
  | st r j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨hj, hl⟩, hm⟩ := hv
    obtain ⟨-, p0, p1⟩ := hi.pw r _ _ hl
    have hin : ∀ k < [r].length, InRegions t.wr (t.gpr .rdi + BitVec.ofInt 64 ((32 * (8 + j + k) : Nat) : Int)) 32 :=
      fun k hk => by
        simp only [List.length_singleton] at hk
        rw [hi.rdi]; exact in_sub_int hi.wr (by have := hi.n24; omega_using [hj, hk, this])
    refine WP.mono (storesK_ok .rdi [r] (8 + j) t hin (by rw [hi.rdi]; simp only [List.length_singleton]; have := hi.wrap; have := hi.n24; omega_arith))
      fun t' ⟨sv, sf, g, rd, wr, ln⟩ => ⟨env, hm, ⟨fun l hl => by rw [ln]; exact hi.h1 l hl,
        fun q e0 e1 hq => ?_, fun k hk => ?_, ?_, by rw [g]; exact hi.rdi, by rw [wr]; exact hi.wr, hi.wrap,
        hi.n24⟩,
        fun q _ => by rw [g], rd, wr⟩
    · obtain ⟨hs, q0, q1⟩ := hi.pw q e0 e1 hq
      exact ⟨hs, fun n hn => by rw [ln]; exact q0 n hn, fun n hn => by rw [ln]; exact q1 n hn⟩
    · rw [hi.rdi] at sv sf
      simp only [List.length_singleton, Nat.mul_one] at sf
      simp only [storedAfter, List.mem_cons] at hk
      by_cases hkj : k = j
      · subst hkj
        refine ⟨hj, fun l hl => ?_⟩
        have e := sv 0 (by simp) l hl
        rw [show 32 * (8 + k + 0) + 16 * l = 256 + 32 * k + 16 * l by omega_using []] at e
        rw [e]
        simp only [List.getElem_cons_zero]
        rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
        · exact eq_prepared (p0 _ rfl)
        · exact eq_prepared (p1 _ rfl)
      · obtain ⟨hk8, hs⟩ := hi.st k (hk.resolve_left hkj)
        refine ⟨hk8, fun l hl => ?_⟩
        rw [← hs l hl]
        exact sf.readW (Region.contains_self _ _) (fun r' hr' => by
          simp only [List.mem_singleton] at hr'; subst hr'
          exact Offset.disjoint C (by have := hi.n24; omega_using [hkj, hl]) (by have := hi.n24; omega_using [hk8, hl, this])
            (by have := hi.wrap; have := hi.n24; omega_using [hj, this])) (by decide)
    · rw [hi.rdi] at sf
      simp only [List.length_singleton, Nat.mul_one] at sf
      exact hi.fr.trans (sf.sub fun r' hr' => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact Offset.sub C (by omega_using []) (by have := hi.n24; omega_using [hj])⟩)

/-- The steps, one after the other. -/
theorem plan_ok {N : Nat} {H : Block} {C : Addr} {m₀ : Mem} :
    ∀ (ops : List Op) (env : Env) (S : List Nat) (t : State), valid N env ops = true →
      Inv N H C m₀ env S t →
      WP isa (.block (ops.flatMap Op.code)) t fun t' =>
        (∃ env', Inv N H C m₀ env' (storedAfter S ops) t') ∧ (∀ q, q ≠ .rax → t'.gpr q = t.gpr q) ∧
          t'.rd = t.rd ∧ t'.wr = t.wr
  | [], env, _, _, _, hi => WP.block_nil ⟨⟨env, hi⟩, fun _ _ => rfl, rfl, rfl⟩
  | op :: ops, env, S, t, hv, hi => by
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (op_ok hv t hi) fun t₁ ⟨env₁, hv₁, hi₁, g₁, rd₁, wr₁⟩ => ?_
    have e : storedAfter S (op :: ops) = storedAfter (storedAfter S [op]) ops := by
      cases op <;> rfl
    rw [e]
    refine WP.mono (plan_ok ops env₁ _ t₁ hv₁ hi₁) fun t' ⟨hi', g', rd', wr'⟩ =>
      ⟨hi', fun q hq => by rw [g' q hq, g₁ q hq], rd'.trans rd₁, wr'.trans wr₁⟩

theorem plan_valid : valid 8 [(.xmm3, some 1, none)] plan = true := by decide

theorem plan_stored : ∀ k < 8, k ∈ storedAfter [] plan := by decide

/-- The setup: `H'` in `xmm3`, and the reduction constant in both lanes. -/
theorem setup_ok {N : Nat} (hN : N ≤ 24) (t : State) (hw : InRegions t.wr (t.gpr .rdi) 1024)
    (hwrap : (t.gpr .rdi).toNat + 1024 ≤ 2 ^ 64) :
    WP isa (.block setup) t fun t' =>
      Inv N (Spec.Gcm.ctxH t.mem (t.gpr .rdi)) (t.gpr .rdi) t.mem [(.xmm3, some 1, none)] [] t' ∧
        (∀ q, q ≠ .rax → t'.gpr q = t.gpr q) ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  have hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((240 : Nat) : Int)) 16 := by
    obtain ⟨r, hr, hc⟩ := in_sub_int (off := 240) (n := 16) hw (by decide)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  simp only [setup, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm0 _ t (by decide)) fun t₁ ⟨c₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm1 _ t₁ (by decide)) fun t₂ ⟨c₂, o₂⟩ => ?_
  have o₁₂ := o₁.trans o₂
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok .xmm7 .rdi 240 t₂ (by decide) (by rw [o₂.xmm _ (by decide), c₁, rev_eq])
    (by rw [o₁₂.rd, o₁₂.wr, o₁₂.gpr _ (by decide)]; exact hin)) fun t₃ ⟨l₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (hInv_ok t₃) fun t₄ ⟨h₄, o₄⟩ => ?_
  have o₁₄ := (o₁₂.trans o₃).trans o₄
  rw [o₁₂.mem, o₁₂.gpr _ (by decide)] at l₃
  have p₁ : t₄.xmm .xmm1 = poly := by rw [o₄.xmm _ (by decide), o₃.xmm _ (by decide), c₂]
  refine WP.mono (ins_ok .xmm1 .xmm1 .xmm1 t₄) fun t' ⟨e0, e1, k⟩ =>
    ⟨⟨fun l hl => ?_, fun r e0 e1 hr => ?_, fun j hj => absurd hj (by simp),
      by rw [k.mem, o₁₄.mem]; exact Frame.refl _ _, by rw [k.gpr, o₁₄.gpr _ (by decide)],
      by rw [k.wr, o₁₄.wr]; exact hw, hwrap, hN⟩,
      fun q hq => by rw [k.gpr, o₁₄.gpr q hq], by rw [k.rd, o₁₄.rd], by rw [k.wr, o₁₄.wr]⟩
  · rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
    · rw [e0]; exact p₁
    · rw [e1]; exact p₁
  · rw [lookup_cons] at hr
    split at hr
    · next h =>
      subst h; cases hr
      refine ⟨by decide, fun n hn => ?_, fun n hn => by cases hn⟩
      cases hn
      rw [k.lane _ (by decide) 0 (by decide), pow_one]
      show x * φ (t₄.xmm .xmm3) = _
      rw [h₄, l₃, BitVec.ofInt_natCast]
      rfl
    · cases hr

/-- `prepare16`: the 16 prepared powers of the hash subkey at `C + 240` into
pairs 0–7 of the context at `C`, nothing else written. -/
theorem prepare16_ok {s₀ : State} (hw : InRegions s₀.wr (s₀.gpr .rdi) 1024)
    (hwrap : (s₀.gpr .rdi).toNat + 1024 ≤ 2 ^ 64) :
    WP isa prepare16 s₀ (PrepOk16 s₀) := by
  simp only [prepare16]
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (setup_ok (N := 8) (by decide) s₀ hw hwrap) fun t₁ ⟨hi₁, g₁, rd₁, wr₁⟩ => ?_
  refine WP.mono (plan_ok plan _ _ t₁ plan_valid hi₁) fun t₂ ⟨⟨_, hi₂⟩, g₂, rd₂, wr₂⟩ => ?_
  refine WP.mono (Prepare.vzu_ok t₂) fun s ⟨g, m, rd, wr⟩ =>
    ⟨fun k hk l hl => ?_, by rw [m]; exact hi₂.fr, fun r hr => by rw [g, g₂ r hr, g₁ r hr],
      by rw [rd, rd₂, rd₁], by rw [wr, wr₂, wr₁]⟩
  rw [m]; exact (hi₂.st k (plan_stored k hk)).2 l hl

/-- `prepare16` after setting the count to 16, on the prepared key context. -/
theorem prepareFlagged_verified :
    Verified X86_64.target (Impl.Gcm.X86_64.Flag.prepareFlagged 16 prepare16) (Spec.Gcm.prepareContract X86_64.abi) :=
  Prepare.flagged_verified (Or.inl rfl) prepare16
    (fun _ hw hwrap => WP.mono (prepare16_ok hw hwrap) fun _ h => ⟨⟨h.1, Frame.sub h.2.1 fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩,
      fun r h₁ _ => h.2.2.1 r h₁, h.2.2.2⟩, h.2.1⟩)
    (by decide +kernel) Prepare.flagged16_ct

end VG.Proof.Gcm.X86_64.Prepare16
