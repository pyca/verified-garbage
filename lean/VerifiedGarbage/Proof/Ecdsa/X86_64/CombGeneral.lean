module

-- separate module: generic over the curve, for the signed combs (the brainpool curves' signatures and verifications, and P-224's `vg_p224_mul_base`), and not imported by the ECDH proofs
public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddP
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectPass
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Ecdsa.X86_64.Inv
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# ECDSA's signature on x86-64 with a comb for any `a`

## The comb

`TCombCfg.combH` (`Impl/Weierstrass/X86_64/TCombGeneral.lean`) is Hamburg's
signed comb, whose sums `Proof/Weierstrass/Hamburg.lean` gives. A digit
(`hdigit_ok`) is read from the table of bits by Horner's rule over the
teeth `s` bits apart (`hornerStride_ok`), its top tooth the sign
(`hsignMask_ok`); the entry is selected as the unsigned comb's is
(`selectL_ok`) and negated when the top tooth is clear (`hentry_ok`), and the
comb's addition adds it (`stepH_ok`): any code that computes `D = A + E` at
every state the comb reaches (`HAddAt`, an entry's `Z` one). A round runs
every comb (`roundLoop_ok`), each after a doubling, the comb's doubling of
`A` and a copy of it (`dblH_ok`, `roundsH_ok`); `combH_ok` gives
`A = [hHi 0]P` (`HInv` is the loop's invariant, `HCombFixed` what it reads).
The additions are the complete one for any `a` (`rcb_ok`, `Law.add`), with
`a R mod p` in `S.a` and `3 b R mod p` in the slot of `-y` (`generalS_apart`,
`genAdd_ok`, `genAdd_at`), or for `a = -3`, with `b R mod p` in `S.b3`, the
mixed one (`rcb3m`, `m3Add_at`) and Algorithm 4 for the doubling (`rcb3`,
`m3Dbl_at`), which read no `a`.

## The signature

`Cfg.signGW` (`Impl/Ecdsa/X86_64/CombGeneral.lean`) with `[k]G` by the bits
of `k + c₀` (`Cfg.hPrep`) and `Cfg.gMulG d s` is `Cfg.sign` with that `[k]G`,
which makes the table of bits itself. Its proof is `sign_ok`'s
(`Proof/Ecdsa/X86_64/Main.lean`) with the comb's: the comb's slots are
numbered slots, apart as `combH_ok` needs (`tcombLayH`), its constants
`hValsG`'s, and its tables, checked for the curve (`HCombOk`), give
`[k]G` from `[hHi 0]P` (`hHi_zero`, `hamb_final`): `gMulGW_ok`, from the bits
of `k + c₀`, then `gMulH_ok'`, which verification uses too, and
`gMulH_gMul`, `signG_ok`.

## `vg_<curve>_mul_base`

`Cfg.mulBaseBody` for Hamburg's comb (`Cfg.hmb`, P-224's) is the bits of
`k + c₀`, put at `T0` (`Cfg.hPrepB`), and the comb with the additions for
`a = -3` (`Cfg.gMulM3`): `mulBaseH_ok`, what `MulBodyOk`
(`Proof/Ecdsa/X86_64/MulFn.lean`) asks of the body.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- The complete addition of `generalStep` writes apart from what it reads:
`neg`, its `b3`, is one of the comb's slots that the addition does not write. -/
theorem generalS_apart {K : TCombCfg} {size : Nat} (hL : TCombLay K size) :
    RcbApart K.generalS K.A K.E K.D := by
  have h := hL.comb.add
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb, combWs] at hnd h
  refine ⟨h.nodup, fun x hx => ?_⟩
  simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.apart _ (by simp [rcbR])
  · show K.neg ∉ rcbW K.S K.D
    exact fun hm => (List.nodup_append.mp hnd).2.2 _ (by simp) _ hm rfl
  all_goals exact h.apart _ (by simp [rcbR])

/-- The entry survives `3 b R mod p` stored to `-y`'s slot, which only `rax`
and that slot's bytes change. -/
theorem TEntryPost.setNeg {K : TCombCfg} {C : Curve} {base : Addr} {size k i : Nat} {s s₂ s₃ : State}
    (hL : TCombLay K size) (E : TEntryPost K C base size k i s s₂) (k₃ : KeepRegs [.rax] s₂ s₃)
    (O₃ : Outside base K.neg (8 * K.M.n) s₂.mem s₃.mem) : TEntryPost K C base size k i s s₃ := by
  have hn := E.scr.nowrap
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hw : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combWs K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
    obtain hne : x ≠ K.neg := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd
    refine O₃.unch.wordsVal (fun w hw => ?_) (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this])
    simp only [List.mem_singleton] at hw; subst hw
    exact hL.comb.apart₂ hxs (by tcomb_mem) hne
  obtain ht : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s₂ x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hw x hx]
  refine ⟨E.scr.of_keepRegs k₃ (by decide), E.keep.trans (k₃.mono fun r hr => ?_),
    (E.unch.trans O₃.unch).mono fun w hw => ?_, fun x hx => by rw [hw x hx]; exact E.lt x hx, ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [clob, acc]
  · rcases List.mem_append.mp hw with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; simp
  · rw [ht _ (by simp), ht _ (by simp), ht _ (by simp)]; exact E.rep
  · rw [ht _ (by simp)]; exact E.z

/-! ## The selection by a loop -/

theorem simm32_eq {v : Nat} (hv : v < 2 ^ 31) : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega_arith), BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_sub_one {j : Nat} (h : 1 ≤ j) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_beq_zero {j : Nat} (hj : j < 2 ^ 64) : (BitVec.ofNat 64 j == 0) = decide (j = 0) := by
  by_cases h : j = 0
  · subst h; rfl
  · rw [decide_eq_false h]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
    exact h this

/-- What `selInitL` sets up. -/
theorem selInitL_ok (K : TCombCfg) (s : State) {a : Nat} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hH : K.H < 2 ^ 31) :
    WP isa (.block K.selInitL) s fun t =>
      t.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a) ∧ t.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1) ∧
      t.xmm .xmm11 = bcast32 (BitVec.ofNat 32 1) ∧ (∀ c < K.M.n, t.xmm (selAcc c) = 0) ∧
      t.gpr .rcx = BitVec.ofNat 64 K.H ∧ XKeep [.rcx] (fun _ => True) s t := by
  rw [TCombCfg.selInitL, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selSetX_ok s ha h8) fun s₁ ⟨x13, x12, x11, k₁⟩ => ?_
  refine WP.mono (clearAcc_ok K.M.n (by omega_arith) s₁) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ∃ c < K.M.n, r = selAcc c := by
    rintro r hr ⟨c, hc, rfl⟩
    obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
    rcases hr with h | h | h
    exacts [n11 h, n12 h, n13 h]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, Option.some.injEq,
    exists_eq_left', State.setReg32, RegUpd.gpr_setReg, ite_true]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x13]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x12]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x11]
  · rw [RegUpd.xmm_setReg, a₂ c hc]
  · exact imm32_eq hH
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
    rw [k₂.gpr r List.not_mem_nil, k₁.gpr r (by simpa using hr)]
  · show s₂.mem = s.mem; rw [k₂.mem, k₁.mem]
  · show s₂.rd = s.rd; rw [k₂.rd, k₁.rd]
  · show s₂.wr = s.wr; rw [k₂.wr, k₁.wr]

/-- What holds with `j` entries of the table at `X` left. -/
structure SelInvL (K : TCombCfg) (X : Addr) (a : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ K.H
  rdx : s.gpr .rdx = X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))
  rcx : s.gpr .rcx = BitVec.ofNat 64 j
  x13 : s.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a)
  x12 : s.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1)
  x11 : s.xmm .xmm11 = bcast32 (BitVec.ofNat 32 (K.H - j + 1))
  acc : ∀ c < K.M.n, s.xmm (selAcc c) = accVal s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j) c
  keep : XKeep [.rcx, .rdx] (fun _ => True) s₀ s

theorem selBodyL_ok (K : TCombCfg) {X : Addr} {a : Nat} {s₀ : State} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (hH : K.H < 2 ^ 31) (hnb : 16 * K.M.n < 2 ^ 31)
    (hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₀.rd ++ s₀.wr) (X + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16)
    (j : Nat) (s : State) (h1 : 1 ≤ j) (I : SelInvL K X a s₀ j s) :
    WP isa (.block K.selBodyL) s fun s' => SelInvL K X a s₀ (j - 1) s' ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hle := I.le
  rw [TCombCfg.selBodyL, selEntryX, List.append_assoc, WP.block_append_iff]
  refine WP.mono (selMaskX_ok s ha (show K.H - j + 1 < 2 ^ 31 by omega_arith) I.x13 I.x12 I.x11)
    fun s₁ ⟨x₁, c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  have eA : ∀ c, X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j)) + BitVec.ofNat 64 (16 * K.M.n * (1 - 1) + 16 * c) =
      X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j) + 16 * c) := fun c => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  refine WP.mono (selSteps_ok (X := X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))) (po := (16 * ·)) (st := 16 * K.M.n)
    (m := 1) (by omega_arith) K.M.n (Nat.le_refl _) s₁ (by rw [k₁.gpr _ List.not_mem_nil, I.rdx]) (fun c hc => by
      rw [k₁.rd, k₁.wr, I.keep.rd, I.keep.wr, eA]; exact hr _ (by omega_arith) c hc)) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ((∃ c < K.M.n, r = selAcc c) ∨ r = .xmm14) := by
    rintro r hr (⟨c, hc, rfl⟩ | h)
    · obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
      rcases hr with h | h | h
      exacts [n11 h, n12 h, n13 h]
    · subst h; revert hr; decide
  have hj : K.H - (j - 1) = K.H - j + 1 := by omega_arith
  have hjn : j < 2 ^ 64 := by omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨⟨by omega_arith, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rdx, BitVec.add_assoc, hj,
      simm32_eq hnb, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx]
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    exact ofNat_sub_one h1 hjn
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x13]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x12]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), c₁, hj]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    obtain ⟨n11, -, -, -, n15⟩ := selAcc_neX c (by omega_arith)
    rw [a₂ c (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true hc), x₁, k₁.mem, I.keep.mem,
      k₁.xmm _ (by rintro (h | h); exacts [n11 h, n15 h]), I.acc c hc, eA, hj]
    have := accVal_step s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j + 1) c (by omega_arith)
    rw [Nat.add_sub_cancel] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.keep.gpr r (by simp [hr.1, hr.2])]
  · show s₂.mem = s₀.mem; rw [k₂.mem, k₁.mem, I.keep.mem]
  · show s₂.rd = s₀.rd; rw [k₂.rd, k₁.rd, I.keep.rd]
  · show s₂.wr = s₀.wr; rw [k₂.wr, k₁.wr, I.keep.wr]
  · simp only [RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq,
      ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide,
      ofNat_sub_one h1 hjn, ofNat_beq_zero (by omega_arith)]

/-- `selectL` does what `select` does. -/
theorem selectL_ok (K : TCombCfg) (h10 : K.M.n ≤ 10) : SelectOk K K.selectL := by
  intro s base size hs hn hH htb hexy hy hz hxz hone j a T hb h8 ha hT hreg
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  rw [TCombCfg.selectL]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (selSetup_ok K s hb hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selInitL_ok K s₁ h10 (by omega_arith) h8₁ hH) fun s₂ ⟨x13, x12, x11, ac, rc, k₂⟩ => ?_
  refine WP.seq (countLoop_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (j * K.tblBytes)) a s₁) (n := K.H)
    (Q := fun s₃ => WP isa _ s₃ _)
    (fun i s' h1 h2 I => selBodyL_ok K h10 (by omega_arith) hH (by omega_arith) hr i s' h1 I)
    (fun s₃ I => ?_) hH1 ⟨Nat.le_refl _, ?_, rc, x13, x12, ?_, fun c hc => ?_, k₂.mono (by simp) (fun _ h => h)⟩)
  · have hs₁ := hs.of_keeps k₁ (by decide)
    have K₃ : KeepRegs [.rcx, .rdx] s₁ s₃ := ⟨I.keep.gpr, I.keep.rd, I.keep.wr⟩
    have hs₃ := hs₁.of_keepRegs K₃ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (storeAcc_ok (o := K.E.x) K.M.n s₃ hs₃ (by omega_arith)) fun s₄ ⟨a₄, O₄, g₄, r₄, w₄, _⟩ => ?_
    have K₄ : KeepRegs [.rcx, .rdx] s₁ s₄ :=
      ⟨fun r hr => by rw [g₄, I.keep.gpr r hr], by rw [r₄, I.keep.rd], by rw [w₄, I.keep.wr]⟩
    have hs₄ := hs₁.of_keepRegs K₄ (by decide)
    have h8₄ : s₄.gpr .r8 = BitVec.ofNat 64 a := by rw [K₄.gpr _ (by decide), h8₁]
    have a₄' : ∀ c < K.M.n, s₄.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n) (16 * ·) a K.H c := fun c hc => by
      rw [a₄ c hc, I.acc c hc, k₁.2.1, Nat.sub_zero]
    rw [I.keep.mem, k₁.2.1] at O₄
    refine WP.mono (selFinish_ok K hs₄ hexy hy hz hxz hone h8₄ ha hH a₄') fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
    · exact ((Keeps.regs k₁).trans (K₄.mono (by decide))).trans P.keep
    · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₄.mem :=
        Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₄.unch)
      rw [← hexy] at U₂
      exact (U₂.trans P.unch).mono fun w hw => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h | h | h <;> simp [h]
  · rw [k₂.gpr _ (by decide), x₁, Nat.sub_self, Nat.mul_zero]; simp
  · rw [x11, Nat.sub_self]
  · rw [ac c hc, Nat.sub_self, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]

/-! ## The digits -/

/-- `rax = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `rdi + rcx + d + j st`. -/
theorem hornerStride_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) :
    ∀ (k d : Nat) {s : State}, k < 64 →
      (∀ j < k, InRegions (s.rd ++ s.wr) (s.ea (winByte (d + j * st))) 1 ∧
        s.mem (s.ea (winByte (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
      WP isa (.block (TCombCfg.hornerStride st d k)) s fun t =>
        t.gpr .rax = BitVec.ofNat 64 (hornerS v st d k) ∧ Keeps [.rax, .rdx] s t
  | 0, d, s, _, _ => by
    apply WP.of_runBlock
    simp only [TCombCfg.hornerStride, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self,
      RegUpd.gpr_setReg_self, Option.some.injEq, exists_eq_left']
    refine ⟨by rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr.1, RegUpd.gpr_arithFlags]
  | k + 1, d, s, hk, hb => by
    rw [TCombCfg.hornerStride, WP.block_append_iff]
    refine WP.mono (hornerStride_ok hv st k (d + st) (by omega_arith) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith]
      exact hb (j + 1) (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
    obtain ⟨hr, hm⟩ := hb 0 (by omega_arith)
    rw [Nat.zero_mul, Nat.add_zero] at hr hm
    have hdi : s₁.gpr .rdi = s.gpr .rdi := k₁.1 .rdi (by decide)
    have hcx : s₁.gpr .rcx = s.gpr .rcx := k₁.1 .rcx (by decide)
    simp only [State.ea, winByte] at hr hm
    have hlt := hornerS_lt hv st (d + st) k
    have hk2 : 2 ^ k < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega_arith)
    crun [hdi, hcx, k₁.2.1, k₁.2.2.1, k₁.2.2.2, hr, hm, e₁]
    refine ⟨?_, ⟨fun r hr' => ?_, k₁.2.1, k₁.2.2.1, k₁.2.2.2⟩⟩
    · apply BitVec.eq_of_toNat_eq
      have := hv d
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
      rw [Nat.mod_eq_of_lt (by omega_arith : v d % 2 ^ 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega_arith : v d < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega_arith : hornerS v st (d + st) k < 2 ^ 64)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2, ite_false]
      exact k₁.1 r (by simpa using hr')

private theorem hidx_fact : ∀ w < 8, ∀ l < 2 ^ w, ∀ b < 2,
    (BitVec.ofNat 64 l ^^^ ((BitVec.ofNat 64 b - (1 : BitVec 32).signExtend 64) &&&
        (BitVec.ofNat 32 (2 ^ w - 1)).signExtend 64)) + (1 : BitVec 32).signExtend 64 =
      BitVec.ofNat 64 ((if b = 1 then l else 2 ^ w - 1 - l) + 1) := by
  decide +kernel

/-- The entry, from 1, of comb `c = rbx` in round `i`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st i)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hdigit, List.append_assoc, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  rw [WP.block_append_iff]
  have hea : ∀ d, a.ea (winByte d) = off base (d + K.w * st * c) := fun d =>
    ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1 d
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st + 1 + K.w * st * c ≤ N := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hw1]
    rw [Nat.add_one_mul] at this; omega_arith
  refine WP.mono (hornerStride_ok hv st (K.w - 1) (K.bits + i) (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · obtain hj' := hjb j hj
    rw [hea]
    refine ⟨⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩, ?_⟩
    rw [ka.2.1, show K.bits + i + j * st + K.w * st * c = K.bits + (i + j * st + K.w * st * c) by omega_arith,
      hbits _ (by omega_arith), show K.bits + i + j * st - K.bits + K.w * st * c = i + j * st + K.w * st * c by
        omega_arith, hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + K.w * st * c)) st (K.bits + i) (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      congr 1
      rw [mul3 c K.w st]
      omega_arith
    rw [hlow] at b2
    have hdi : b.gpr .rdi = base := (kb.1 .rdi (by decide)).trans ((ka.1 .rdi (by decide)).trans hs.rdi)
    have hcx : b.gpr .rcx = BitVec.ofNat 64 (K.w * st * c) := (kb.1 .rcx (by decide)).trans a1
    obtain htop := hjb (K.w - 1 - 1)
    have htq : i + (K.w - 1) * st + K.w * st * c < N := by
      have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
      rw [Nat.add_one_mul] at this; omega_arith
    have heb : b.ea (winByte (K.bits + i + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
      rw [ea_winByte hdi hcx]; exact congrArg (off base) (by omega_arith)
    have hrb : InRegions (b.rd ++ b.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.2.2.2 ▸ ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    have hmb : b.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [kb.2.1, ka.2.1, hbits _ htq]
      have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
        rw [mul3 c K.w st]
        omega_arith
      rw [e, hTop]; cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    have hH : K.H - 1 = 2 ^ (K.w - 1) - 1 := rfl
    have hl := hLow_lt B K.w st c i
    apply WP.of_runBlock
    set_option linter.unusedSimpArgs false in
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, heb, hrb,
      hmb, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left', b2, hH]
    have hf := hidx_fact (K.w - 1) (by omega_arith) (hLow B K.w st c i) hl
      (if hTop B K.w st c i then 1 else 0) (by split <;> decide)
    have hz : BitVec.setWidth 64 (BitVec.ofNat 8 (if hTop B K.w st c i = true then 1 else 0)) =
        BitVec.ofNat 64 (if hTop B K.w st c i = true then 1 else 0) := by split <;> rfl
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hz, hf, hidx]
    refine ⟨rfl, rfl, fun r hr' => ?_, kb.2.1.trans ka.2.1, kb.2.2.1.trans ka.2.2.1, kb.2.2.2.trans ka.2.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, ite_false]
    rw [kb.1 r (by simp [hr'.1, hr'.2.2.1]), ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2.1])]

/-- `rcx` all ones if the top tooth of comb `c = rbx` in round `i` is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask st i)) s fun t =>
      t.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hsignMask, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  have htq : i + (K.w - 1) * st + K.w * st * c < N := by
    have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
    rw [Nat.add_one_mul] at this; omega_arith
  have hea : a.ea (winByte (K.bits + i + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
    rw [ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1]
    exact congrArg (off base) (by omega_arith)
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
  have hm : a.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
      if hTop B K.w st c i then 1 else 0 := by
    rw [ka.2.1, hbits _ htq]
    have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
      rw [mul3 c K.w st]
      omega_arith
    rw [e]; rfl
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, hea, hr,
    hm, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr' => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
  · cases hTop B K.w st c i <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, ite_false]
    exact ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2])


/-! ## The entry -/

/-- What the signed comb needs of its tables `tbl` (affine points, whose
Montgomery forms `tcombWords` are in memory) and constants: `nc` tables of
`H` entries, those of Hamburg's comb of `w` teeth `st` apart from the point
`P` (`HambOk`), and `R mod p` one. -/
structure HVals (K : TCombCfg) (C : Curve) (P : Point C) (nc st : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  hamb : HambOk C P nc K.w st tbl
  unit : UnitMod C.p (2 ^ (64 * K.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.M.n)) K.one = 1

/-- After the selection and negation: `E` represents `Q`, affine, and only
`E`, `-y` and the temporary area changed. -/
structure HEntryPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (Q : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z) Q
  z : tmv C K.M.n base s' K.E.z = 1

/-- The entry of comb `c` (`rbx = c`) in round `i`, selected and negated for
a clear top tooth: `E` represents `[hDig B w st c i]P`. -/
theorem hentry_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (h10 : K.M.n ≤ 10) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa K.selectL s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) := by
  have hn := hs.nowrap
  have hw := hL.w
  have hnn := hL.n
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  obtain hEx := hle K.E.x (by tcomb_mem)
  obtain hEy := hle K.E.y (by tcomb_mem)
  obtain hEz := hle K.E.z (by tcomb_mem)
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  have hst : 1 ≤ st := by omega_using [hi]
  refine WP.mono_syms (hdigit_ok K hs (B := B) (c := c) (N := K.w * K.J) hw.1 hw.2 hws hi hwi
    (by omega_using [hzw, hbits']) hx hbits) fun s₁ ⟨a₁, m₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain hx₁ : s₁.gpr .rbx = BitVec.ofNat 64 c := by rw [k₁.1 _ (by decide), hx]
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.hamb.len hV.hamb.lenH
  obtain hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) K.tblBytes := by
    obtain ⟨r, hr, hcn⟩ := hTM.rd
    refine ⟨r, by rw [k₁.2.2.1, k₁.2.2.2]; exact hr, Region.contains_off hcn ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc from hc)
    rw [Nat.succ_mul] at h2
    obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
      rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [← hHd, Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  refine WP.mono (selectL_ok K h10 hs₁ hnn (by omega_using [hHle]) hL.tbl hexy hEy hEz (by
      have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith)
    (Nat.lt_trans hV.one_lt hpn) hx₁ m₁ hmag (by rw [sy₁]; exact hT) hreg) fun s₂ S₂ => ?_
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ := S₂
  rw [k₁.2.1] at ex₂ ey₂ U₂
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at ex₂ ey₂ ez₂
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  -- The selected coordinates.
  obtain ⟨hentx, henty⟩ := tbl_entry hTM hV.hamb.len hV.hamb.lenH hc (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hpn) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  rw [← hHd, ← TCombCfg.tblBytes] at hentx henty
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain hmoE : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := hmo K.E.x (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
  obtain hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE hn
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    obtain hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])) (by omega_using [hn, hzl]), hz]
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂, henty]; exact Nat.mod_lt _ hp0
  rw [TCombCfg.hnegY, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs₂ hM₂ (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl hEy
    (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (hmo _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_
  obtain hs₃ : Scr s₃ base size := k₃.scr hs₂
  have U₃ := k₃.unch
  obtain hx₃ : s₃.gpr .rbx = BitVec.ofNat 64 c := by
    rw [k₃.gpr _ (rbx_not_clob _), k₂.gpr _ (by decide), hx₁]
  obtain hbits₃ : ∀ q < K.w * K.J, s₃.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 := by
    intro t ht
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht]),
      U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · have := hbw (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht])]
    exact hbits t ht
  rw [WP.block_append_iff]
  refine WP.mono (hsignMask_ok K hs₃ (B := B) (c := c) (N := K.w * K.J) hw.1 hws hi hwi
    (by omega_using [hzw, hbits']) hx₃ hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  refine WP.mono (sel_ok (!hTop B K.w st c i) K.M.n hs₄ x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _))
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [hexy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEx])]
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEz])]
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEy])
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  obtain hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, hentx, henty, toM_mont hV.unit, toM_mont hV.unit, hV.one]
    exact rep_affine' hC _ _
  obtain hcl : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ clob K.M.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · exact r8_mem_clob _
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((Keeps.regs k₁).mono hcl).trans (k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      ⟨k₃.gpr, k₃.rd, k₃.wr⟩).trans ((Keeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂, hentx]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hV.one_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hDig_pt hV.hamb hw.1 hc]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [vz, ez₂]
    exact hV.one


/-! ## The addition -/

/-- `D = A + E` by `genAdd b3`, the complete addition for any `a`, with `a R mod p`
in `S.a` and `b3 = 3 b R mod p` put in `neg`: only the comb's slots but `A`
and `E` (and `rax` and `clob`) change. -/
theorem genAdd_ok {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hu : UnitMod C.p (2 ^ (64 * K.M.n)))
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n < C.p)
    (haS : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p)
    {PA PE : Point C} (hPA : onCurve C PA = true) (hPE : onCurve C PE = true)
    (hRA : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) PA)
    (hRE : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) PE)
    {fn : String} (hf : K.M.fn = none) (hnc : Mont.callOf K.M = none) :
    WP isa (K.genAdd b3 (some fn)).inline s fun s' => Scr s' base size ∧ KeepRegs (clob K.M.n) s s' ∧
      Unch base (combW K.toComb) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
        wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n) ∧
      (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.D.x) (tmv C K.M.n base s' K.D.y) (tmv C K.M.n base s' K.D.z)
        (Spec.Weierstrass.add PA PE) := by
  have hn := hs.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.genAdd
  simp only [Code.inline]
  rw [← Code.inline_of_noCalls (VG.Proof.Weierstrass.X86_64.fprogB_noCalls hf hnc (rcb K.generalS K.A K.E K.D))]
  refine WP.seq (WP.mono (setConst_ok hs (n := K.M.n) (o := K.neg) (x := b3) (hle K.neg (by tcomb_mem))
    (Nat.lt_trans hb hpn)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_)
  obtain hs₃ := hs.of_keepRegs k₃ (by decide)
  obtain hnW : ∀ w ∈ [(K.neg, 8 * K.M.n)], w ∈ combW K.toComb := fun w hw => by
    rw [List.mem_singleton.mp hw]; simp [combW, combWs, TCombCfg.toComb]
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := O₃.unch.mono hnW
  obtain hmoW := tcombW_mo hL hM
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hM.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hkeep : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z, K.S.a, K.S.b3, K.zero],
      wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combSlots K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
    have hne : x + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ap : ∀ {y : Nat}, y ∈ combWs K.toComb → y ≠ K.neg → y + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ y :=
        fun hy h => hL.comb.apart₂ hy (by tcomb_mem) h
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact ap (by tcomb_mem) (by nd_ne hnd)
      · exact combW_ro hL.comb (x := K.S.a) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
      · exact combW_ro hL.comb (x := K.S.b3) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
      · exact combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.neg, 8 * K.M.n)
          (by simp [combW, combWs, TCombCfg.toComb])
    exact O₃.wordsVal hne (by have := hle x hxs; omega_using [hn, this])
  obtain hSl : ∀ x ∈ rcbR K.generalS K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain hlt₃ : ∀ x ∈ rcbR K.generalS K.A K.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.generalS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hkeep _ (by simp)]; exact hro _ (by simp [combRo, TCombCfg.toComb])
    · rw [e₃]; exact hb
    all_goals rw [hkeep _ (by simp)]; exact hlt _ (by simp)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.generalS K.A K.E) (tmv C K.M.n base s₃) s₃ :=
    ⟨hs₃, hM₃, hSl, hlt₃, fun _ _ => rfl⟩
  obtain hSl' : ∀ x ∈ rcbW K.generalS K.D ++ rcbR K.generalS K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
    · exact hSl x hx
  refine WP.mono (rcb_ok hL.comb.lay hu (generalS_apart hL) hSl' I₃ (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄, _⟩ => ?_
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain tv : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z, K.S.a, K.S.b3, K.zero],
      tmv C K.M.n base s₃ x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [hkeep x hx]
  obtain tb : tmv C K.M.n base s₃ K.neg = Fin.ofNat C.p (3 * C.b) := by
    show toM _ _ _ = _; rw [e₃]; exact hbm
  rw [show K.generalS.a = K.S.a from rfl, show K.generalS.b3 = K.neg from rfl] at t₄
  rw [tv _ (by simp), haS, tb, tv K.A.x (by simp), tv K.A.y (by simp), tv K.A.z (by simp), tv K.E.x (by simp),
    tv K.E.y (by simp), tv K.E.z (by simp)] at t₄
  obtain hR := hC.add hPA hPE hRA hRE t₄.symm
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := P₄.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · exact Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩
    · exact Or.inr (by rw [h]; rfl)
  obtain hAE₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
      wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := hL.comb.wordsVal_add hsz P₄.unch
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ rcbW K.generalS K.D ++ rcbR K.generalS K.A K.E :=
    fun _ hx => List.mem_append_left _ (by
      simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h])
  refine ⟨I₄.scr, (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [clob]).trans
      (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄),
    (U₁₃.trans U₄).mono (fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h), I₄.mod, fun x hx => by rw [hAE₄ x hx, hkeep x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h | h | h | h <;> simp [h])],
    fun x hx => I₄.lt x (hDv x hx), ?_⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
    exact hR


/-- What `D = A + E` gives: only the comb's slots changed, `D` reduced and
representing `R`. -/
structure HAddPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (R : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base (combW K.toComb) s.mem s'.mem
  mod : ModOkW K.M size C.p s'.mem base
  lt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.D.x) (tmv C K.M.n base s' K.D.y) (tmv C K.M.n base s' K.D.z) R

/-- `add` computes `D = A + E` at the state `s`, for an `E` whose `Z` is one if
`aff` (a mixed addition may then be `add`). -/
def HAddAt (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (aff : Bool) (add : Prog isa)
    (s : State) : Prop :=
  ∀ {P Q : Point C}, Scr s base size → ModOkW K.M size C.p s.mem base →
    (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p) →
    onCurve C P = true → onCurve C Q = true →
    Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) P →
    Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q →
    (aff = true → tmv C K.M.n base s K.E.z = 1) →
    WP isa add.inline s (HAddPost K C base size (Spec.Weierstrass.add P Q) s)

/-- `genAdd b3` adds at every state whose comb's tables and read-only slots
are those of `s₀`, with `a R mod p` in `S.a` there. -/
theorem genAdd_at {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hu : UnitMod C.p (2 ^ (64 * K.M.n)))
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hro₀ : ∀ x ∈ combRo K.toComb, wordsVal s₀.mem base x K.M.n < C.p)
    (haS : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a) {fn : String} (hf : K.M.fn = none)
    (hnc : Mont.callOf K.M = none) (aff : Bool) :
    ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size aff (K.genAdd b3 (some fn)) t := by
  intro t U P Q hs hM hlt hP hQ hRA hRE _
  have hn := hs.nowrap
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal t.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U.wordsVal (tcombW_ro hL hx) (by
      obtain h : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (combRo_slots x hx); omega_using [hn, h])
  exact WP.mono (genAdd_ok hL hC hu b3 hb hbm hpn hs hM (fun x hx => by rw [hro x hx]; exact hro₀ x hx)
    (by show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact haS) hlt hP hQ hRA hRE hf hnc)
    fun _ ⟨a, b, c, d, _, f, g⟩ => ⟨a, b, c, d, f, g⟩

/-- `rcb3m` does not read `S.a`. -/
theorem rcb3m_a (S : RcbSlots) (a : Nat) (p q o : Pt) : rcb3m { S with a := a } p q o = rcb3m S p q o := rfl

/-- `rcb3` does not read `S.a`. -/
theorem rcb3_a (S : RcbSlots) (a : Nat) (p q o : Pt) : rcb3 { S with a := a } p q o = rcb3 S p q o := rfl

/-- The slots `rcb3m` and `rcb3` read, with `b`'s for `a`'s, which they do not
read: apart from what they write. -/
theorem rcbApart_b3 {K : TCombCfg} {size : Nat} (hL : TCombLay K size) :
    RcbApart { K.S with a := K.S.b3 } K.A K.E K.D := by
  have h := hL.comb.add
  dsimp only [TCombCfg.toComb] at h
  refine ⟨h.nodup, fun x hx => h.apart x ?_⟩
  simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with h | h | h | h | h | h | h | h <;> simp [h]

/-- `rcb3`'s and `rcb3m`'s slots, `a`'s `b`'s, are the comb's, and hold
numbers below `p`. -/
theorem m3Inv {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {t : State}
    (hs : Scr t base size) (hM : ModOkW K.M size C.p t.mem base)
    (hblt : wordsVal t.mem base K.S.b3 K.M.n < C.p)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n < C.p) :
    (∀ x ∈ rcbW { K.S with a := K.S.b3 } K.D ++ rcbR { K.S with a := K.S.b3 } K.A K.E, x ∈ combSlots K.toComb) ∧
    Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR { K.S with a := K.S.b3 } K.A K.E)
      (tmv C K.M.n base t) t := by
  obtain hSl : ∀ x ∈ rcbR { K.S with a := K.S.b3 } K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  refine ⟨fun x hx => ?_, hs, hM, hSl, fun x hx => ?_, fun _ _ => rfl⟩
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
    · exact hSl x hx
  · simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hblt
    · exact hblt
    all_goals exact hlt _ (by simp)

/-- What `rcb3m`'s or `rcb3`'s run gives: the comb's slots but `D`'s kept,
`D` below `p` and representing `R`. -/
theorem m3Post {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {ops : List FOp} {R : Point C}
    {t t' : State} (P : ProgKeep K.M base (rcbW K.S K.D) t t')
    (I : Inv K.M base size C.p (· ∈ combSlots K.toComb) ([K.D.x, K.D.y, K.D.z] ++
      rcbR { K.S with a := K.S.b3 } K.A K.E) (runOps ops (tmv C K.M.n base t)) t')
    (hR : Rep C (runOps ops (tmv C K.M.n base t) K.D.x) (runOps ops (tmv C K.M.n base t) K.D.y)
      (runOps ops (tmv C K.M.n base t) K.D.z) R) :
    HAddPost K C base size R t t' := by
  obtain U : Unch base (combW K.toComb) t.mem t'.mem := P.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · exact Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩
    · exact Or.inr (by rw [h]; rfl)
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with a := K.S.b3 } K.A K.E :=
    fun _ hx => List.mem_append_left _ hx
  refine ⟨I.scr, ⟨P.gpr, P.rd, P.wr⟩, U, I.mod, fun x hx => I.lt x (hDv x hx), ?_⟩
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [I.val _ (hDv _ (by simp)), I.val _ (hDv _ (by simp)), I.val _ (hDv _ (by simp))]
  exact hR

/-- `D = A + E` by Algorithm 5 (`rcb3m`, `a = -3`, `E` affine), with `b R mod
p` in `S.b3`, at every state whose comb's read-only slots are those of
`s₀`. -/
theorem m3Add_at {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hM3 : AM3 C) (hu : UnitMod C.p (2 ^ (64 * K.M.n))) {s₀ : State}
    (hb : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p C.b) (hblt : wordsVal s₀.mem base K.S.b3 K.M.n < C.p) :
    ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true (fprogB K.M (rcb3m K.S K.A K.E K.D)) t := by
  intro t U P Q hs hM hlt hP hQ hRA hRE hz
  have hn := hs.nowrap
  obtain hb₀ : wordsVal t.mem base K.S.b3 K.M.n = wordsVal s₀.mem base K.S.b3 K.M.n :=
    U.wordsVal (tcombW_ro hL (x := K.S.b3) (by simp [combRo, TCombCfg.toComb]))
      (by obtain h : K.S.b3 + 8 * K.M.n ≤ size := hL.comb.lay.le K.S.b3 (by tcomb_mem); omega_using [hn, h])
  obtain ⟨hSl', I⟩ := m3Inv hs hM (C := C) (by rw [hb₀]; exact hblt) hlt
  rw [← rcb3m_a K.S K.S.b3]
  refine WP.mono (rcb3m_ok hL.comb.lay hu (rcbApart_b3 hL) hSl' I (fun _ h => h)) fun t' ⟨P₄, I₄, t₄⟩ => ?_
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain tb : tmv C K.M.n base t K.S.b3 = Fin.ofNat C.p C.b := by show toM _ _ _ = _; rw [hb₀]; exact hb
  rw [show ({ K.S with a := K.S.b3 } : RcbSlots).b3 = K.S.b3 from rfl, tb] at t₄
  rw [hz rfl] at hRE
  exact m3Post P₄ I₄ (hC.add3m hM3 hP hQ hRA hRE t₄.symm)

/-- `add`, called. -/
theorem HAddAt.call {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {aff : Bool} {add : Prog isa}
    {t : State} (f : String) (hnc : add.noCalls = true) (h : HAddAt K C base size aff add t) :
    HAddAt K C base size aff (.call f add) t := by
  intro P Q hs hM hlt hP hQ hRA hRE hz
  show WP isa add t _
  rw [← Code.inline_of_noCalls hnc]
  exact h hs hM hlt hP hQ hRA hRE hz

/-- `D = A + E` by Algorithm 4 (`rcb3`, `a = -3`), as `m3Add_at`. -/
theorem m3Dbl_at {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hM3 : AM3 C) (hu : UnitMod C.p (2 ^ (64 * K.M.n))) {s₀ : State}
    (hb : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p C.b) (hblt : wordsVal s₀.mem base K.S.b3 K.M.n < C.p)
    (aff : Bool) :
    ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size aff (fprogB K.M (rcb3 K.S K.A K.E K.D)) t := by
  intro t U P Q hs hM hlt hP hQ hRA hRE _
  have hn := hs.nowrap
  obtain hb₀ : wordsVal t.mem base K.S.b3 K.M.n = wordsVal s₀.mem base K.S.b3 K.M.n :=
    U.wordsVal (tcombW_ro hL (x := K.S.b3) (by simp [combRo, TCombCfg.toComb]))
      (by obtain h : K.S.b3 + 8 * K.M.n ≤ size := hL.comb.lay.le K.S.b3 (by tcomb_mem); omega_using [hn, h])
  obtain ⟨hSl', I⟩ := m3Inv hs hM (C := C) (by rw [hb₀]; exact hblt) hlt
  rw [← rcb3_a K.S K.S.b3]
  refine WP.mono (rcb3_ok hL.comb.lay hu (rcbApart_b3 hL) hSl' I (fun _ h => h)) fun t' ⟨P₄, I₄, t₄⟩ => ?_
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain tb : tmv C K.M.n base t K.S.b3 = Fin.ofNat C.p C.b := by show toM _ _ _ = _; rw [hb₀]; exact hb
  rw [show ({ K.S with a := K.S.b3 } : RcbSlots).b3 = K.S.b3 from rfl, tb] at t₄
  exact m3Post P₄ I₄ (hC.add3 hM3 hP hQ hRA hRE t₄.symm)


/-! ## The loop -/

/-- What the signed comb reads and does not write: zero, the bits of `B`
(`kbytes` of them, at least `w J`) and the tables. -/
structure HCombFixed (K : TCombCfg) (base : Addr) (size : Nat) (s₀ : State) (B : Nat)
    (T : Addr) (ws : List (BitVec 64)) : Prop where
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  bits : ∀ t < K.kbytes, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0
  tsym : s₀.syms K.tsym = T
  tbl : TblMem s₀ T ws
  out : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- The signed comb's invariant: `A` represents `[z]P`, `rbx = j`, and the
table of bits (all `w J` bytes) and the tables are where the digits and the
selection read them. -/
structure HInv (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ s : State) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 j
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul z P)
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  tsym : s.syms K.tsym = T

/-- The entry survives `3 b R mod p` stored to `-y`'s slot. -/
theorem HEntryPost.setNeg {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} {Q : Point C} {s s₂ s₃ : State}
    (hL : TCombLay K size) (E : HEntryPost K C base size Q s s₂) (k₃ : KeepRegs [.rax] s₂ s₃)
    (O₃ : Outside base K.neg (8 * K.M.n) s₂.mem s₃.mem) : HEntryPost K C base size Q s s₃ := by
  have hn := E.scr.nowrap
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hw : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    obtain hxs : x ∈ combWs K.toComb := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
    obtain hne : x ≠ K.neg := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd
    refine O₃.unch.wordsVal (fun w hw => ?_) (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this])
    simp only [List.mem_singleton] at hw; subst hw
    exact hL.comb.apart₂ hxs (by tcomb_mem) hne
  obtain ht : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s₂ x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hw x hx]
  refine ⟨E.scr.of_keepRegs k₃ (by decide), E.keep.trans (k₃.mono fun r hr => ?_),
    (E.unch.trans O₃.unch).mono fun w hw => ?_, fun x hx => by rw [hw x hx]; exact E.lt x hx, ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [clob, acc]
  · rcases List.mem_append.mp hw with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; simp
  · rw [ht _ (by simp), ht _ (by simp), ht _ (by simp)]; exact E.rep
  · rw [ht _ (by simp)]; exact E.z

/-- Comb `j - 1` of round `i`: its digit added to `A`. -/
theorem stepH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : HCombFixed K base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {add : Prog isa} (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.stepH st i add).inline s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hP := hV.hamb.onP
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  refine WP.of_syms ?_
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit st i)) (.seq K.selectL (.seq (.block (K.hnegY st i))
    (.seq add.inline (.block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])))))) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁]; exact hI.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono (hentry_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10)
    fun s₂' h₂' => WP.seq (WP.mono h₂' fun s₂ h₂ => WP.seq (WP.mono h₂ fun s₃ E₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  refine WP.seq (WP.mono (hadd s₃ U₃ E₃.scr hM₃
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        all_goals exact E₃.lt _ (by simp))
      (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP _)
      (by rw [tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep) E₃.rep fun _ => E₃.z)
    fun s₄ ⟨hs₄, K₄, U₄, _, hD₄, hR₄⟩ => ?_)
  rw [hC.add_zmul hP] at hR₄
  -- `A = D`, and the counter tested.
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [K₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain hb₅ : s₅.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₅.gpr _ (by decide), hb₄]
  refine WP.mono_syms (testRbx_ok s₅ (by omega_using [hjn, hnc64]) hb₅) fun s₆ ⟨z₆, k₆⟩ sy₆ => ?_
  have m₆ : s₆.mem = s₅.mem := k₆.2.1
  obtain U₆ : Unch base (combW K.toComb) s₄.mem s₆.mem := by
    rw [m₆]
    exact O₅.mono (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₆.mem := (U₁₃.trans (U₄.trans U₆)).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  intro hsy
  refine ⟨⟨hs₅.of_keeps k₆ (by decide), by rw [k₆.1 _ (by decide), hb₅], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hsy]; exact hI.tsym⟩, z₆⟩
  · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
    obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
    obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ := K₄.mono clob_powClob
    obtain c₅ : KeepRegs (powClob K.M.n) s₄ s₅ := k₅.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    obtain c₆ : KeepRegs (powClob K.M.n) s₅ s₆ := (Keeps.regs k₆).mono fun r hr => absurd hr List.not_mem_nil
    exact hI.keep.trans (c₁.trans (c₃.trans (c₄.trans (c₅.trans c₆))))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hI.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [m₆, ex₅]; exact hD₄ _ (by simp)
    · rw [m₆, ey₅]; exact hD₄ _ (by simp)
    · rw [m₆, ez₅]; exact hD₄ _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₆.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₆ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e (by rw [m₆, ex₅]), e (by rw [m₆, ey₅]), e (by rw [m₆, ez₅])]
    exact hR₄
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [k₆.2.2.1, k₆.2.2.2, k₅.rd, k₅.wr, K₄.rd, K₄.wr, E₃.keep.rd, E₃.keep.wr,
      k₁.2.2.1, k₁.2.2.2]) U (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out


/-- `rbx = v`. -/
theorem movRbx_ok (s : State) {v : Nat} (hv : v < 2 ^ 31) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 v ∧ Keeps [.rbx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, State.setReg32,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨imm32_eq hv, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

/-- The invariant with `rbx = v`. -/
theorem HInv.movRbx {K : TCombCfg} {C : Curve} {base : Addr} {size B : Nat} {T : Addr}
    {ws : List (BitVec 64)} {P : Point C} {s₀ s : State} {z : Int} {j v : Nat} (hv : v < 2 ^ 31)
    (hI : HInv K C base size B T ws P s₀ s z j) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t => HInv K C base size B T ws P s₀ t z v := by
  refine WP.mono_syms (movRbx_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  refine ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.tsym⟩

/-- `A = 2 A`. -/
theorem dblH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    {s₀ : State}
    (hF : HCombFixed K base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {dbl : Prog isa} (hdbl : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size false dbl t)
    {j : Nat} {z : Int} {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.dblH dbl).inline s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (2 * z) j := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hP := hV.hamb.onP
  refine WP.of_syms ?_
  show WP isa (.seq (.block (copyPt K.M.n K.E K.A)) (.seq dbl.inline
    (.block (copyPt K.M.n K.A K.D)))) s _
  refine WP.seq (WP.mono (copyPt_ok hI.scr (n := K.M.n) (o := K.E) (a := K.A) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₁ ⟨ex₁, ey₁, ez₁, k₁, O₁⟩ => ?_)
  obtain hs₁ := hI.scr.of_keepRegs k₁ (by decide)
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)], w ∈ combW K.toComb :=
    fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp [combW, combWs, TCombCfg.toComb]
  obtain U₁ : Unch base (combW K.toComb) s.mem s₁.mem := O₁.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base :=
    hI.mod.unch U₁ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine O₁.wordsVal (fun w hw => ?_) (by
      have := hle x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
    rcases hw with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
  obtain U₁' : Unch base (tcombW K) s₀.mem s₁.mem :=
    (hI.unch.trans U₁).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₁ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain hRA : Rep C (tmv C K.M.n base s₁ K.A.x) (tmv C K.M.n base s₁ K.A.y) (tmv C K.M.n base s₁ K.A.z)
      (zmul z P) := by rw [tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep
  obtain hRE : Rep C (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
      (zmul z P) := by
    have e : ∀ {x y : Nat}, wordsVal s₁.mem base x K.M.n = wordsVal s.mem base y K.M.n →
        tmv C K.M.n base s₁ x = tmv C K.M.n base s y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₁, e ey₁, e ez₁]; exact hI.rep
  refine WP.seq (WP.mono (hdbl s₁ U₁' hs₁ hM₁
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
        · rw [ex₁]; exact hI.lt _ (by simp)
        · rw [ey₁]; exact hI.lt _ (by simp)
        · rw [ez₁]; exact hI.lt _ (by simp))
      (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z) hRA hRE (fun h => absurd h (by decide)))
    fun s₄ ⟨hs₄, K₄, U₄, _, hD₄, hR₄⟩ => ?_)
  rw [hC.add_zmul hP, ← Int.two_mul] at hR₄
  refine WP.mono_syms (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_
  intro hsy
  obtain U₅ : Unch base (combW K.toComb) s₄.mem s₅.mem := O₅.mono (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₅.mem := (U₁.trans (U₄.trans U₅)).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  refine ⟨hs₄.of_keepRegs k₅ (by decide), by rw [k₅.gpr _ (by decide), K₄.gpr _ (rbx_not_clob _),
      k₁.gpr _ (by decide), hI.rbx], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hsy]; exact hI.tsym⟩
  · have c₁ : KeepRegs (powClob K.M.n) s s₁ := k₁.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    obtain c₄ : KeepRegs (powClob K.M.n) s₁ s₄ := K₄.mono clob_powClob
    obtain c₅ : KeepRegs (powClob K.M.n) s₄ s₅ := k₅.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob])
    exact hI.keep.trans (c₁.trans (c₄.trans c₅))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hI.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₅]; exact hD₄ _ (by simp)
    · rw [ey₅]; exact hD₄ _ (by simp)
    · rw [ez₅]; exact hD₄ _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₅, e ey₅, e ez₅]
    exact hR₄
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [k₅.rd, k₅.wr, K₄.rd, K₄.wr, k₁.rd, k₁.wr]) U
      (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out


/-- A round's combs from `n` down: their digits added to `A`. -/
theorem roundLoop_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : HCombFixed K base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {add : Prog isa} (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc) {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepH st i add).inline .ne) s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z₀ + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepH_ok hL hC hV hpn hF hJ hws hi h10 hadd h1
      (Nat.le_trans h2 hnn) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHi i]P`,
`A = [hHi 0]P`. -/
theorem roundsH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : HCombFixed K base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    {add dbl : Prog isa} (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    (hdbl : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size false dbl t) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s (hHi B K.w st nc i) j →
      WP isa (K.roundsH st add dbl i).inline s fun s' => ∃ j',
        HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq (K.dblH dbl).inline (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepH st i add).inline .ne) (K.roundsH st add dbl i).inline))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblH_ok hL hC hV hF hdbl hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.movRbx hnc31) fun s₂ I₂ => ?_)
    obtain I₂' : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoop_ok hL hC hV hpn hF hJ hws (by omega_using [hi]) h10 hadd
      hnc1 (Nat.le_refl _) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsH_ok hL hC hV hpn hF hJ hws h10 hnc1 hnc31 hadd hdbl i (by omega_using [hi]) I₃

/-- `[hHi 0]P` into `A` by the signed comb (`combH`), from the bits of `B`
at `K.bits` (`w J` of them), with `a R mod p` in `S.a` and
`b3 = 3 b R mod p`; only `powClob` and `tcombW` change. -/
theorem combH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HVals K C P nc st tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : HCombFixed K base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hnc31 : nc < 2 ^ 31)
    {add dbl : Prog isa} (hadd : ∀ t, Unch base (tcombW K) s.mem t.mem → HAddAt K C base size true add t)
    (hdbl : ∀ t, Unch base (tcombW K) s.mem t.mem → HAddAt K C base size false dbl t) :
    WP isa (K.combH st add dbl).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  refine WP.of_syms ?_
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st - 1)))] ++ K.hdigit st (st - 1)))
    (.seq K.selectL (.seq (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E))
    (.seq (.loop (K.stepH st (st - 1) add).inline .ne) (K.roundsH st add dbl (st - 1)).inline)))) s _
  rw [hJd]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := nc - 1) (by omega_using [hnc31])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ (by rw [hm₁]; exact hM) hJ hws (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym)
      hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄ ⟨ex₄, ey₄, ez₄, k₄, O₄⟩ sy₄ => ?_
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact (E₃.unch.mono hEW).trans (O₄.mono (combSelW_A_sub (K := K.toComb))) |>.mono fun w hw => by
      rcases List.mem_append.mp hw with h | h <;> exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := E₃.scr.of_keepRegs k₄ (by decide)
  obtain I₄ : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄
      (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1) := by
    rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hnc2]) (Nat.le_refl _), hPartT_top, Int.add_zero,
      show nc - 1 = nc - 1 from rfl]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, ?_, fun t ht => ?_, ?_, by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hF.tsym⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex₄]; exact E₃.lt _ (by simp)
      · rw [ey₄]; exact E₃.lt _ (by simp)
      · rw [ez₄]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e ex₄, e ey₄, e ez₄]
      exact E₃.rep
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.seq (WP.mono (roundLoop_ok hL hC hV hpn hF hJ hws (by omega_using [hst]) h10 hadd
    (by omega_using [hnc2]) (by omega_using []) I₄) fun s₅ I₅ => ?_)
  rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  exact WP.mono (roundsH_ok hL hC hV hpn hF hJ hws h10 (by omega_using [hnc2]) hnc31 hadd hdbl
    (st - 1) (by omega_using [hst]) I₅) fun s' ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.mod, I'.lt, I'.rep⟩

end VG.Proof.Weierstrass.X86_64

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- The signed comb of `d` (its `w` teeth and its tables, over `P`, with
`2 P = G`), of `s` rounds: the numbers of its configuration, checked for the
curve. -/
structure HCombOk (c : Cfg) (d : CombData) (s : Nat) (P : Point c.C) : Prop where
  hamb : HambOk c.C P (c.hcombNc d s) d.w s d.tbl
  w : 1 ≤ d.w ∧ d.w < 9
  st : 1 ≤ s
  nc : 2 ≤ c.hcombNc d s ∧ c.hcombNc d s < 2 ^ 31
  ws : d.w * s < 2 ^ 31
  /-- The bits fit the `n + 1` words of `k + c₀`. -/
  N : c.hcombN d s ≤ 64 * c.n + 64
  /-- The comb's last digit reads below the temporary area. -/
  J : 4 * (s * c.hcombNc d s) ≤ 64 * c.n + 8
  n_le : c.C.n ≤ 2 ^ c.hcombN d s
  n9 : c.n ≤ 9

theorem hcombN_eq (d : CombData) (s : Nat) : (c.combCfgG d s).kbytes = (c.combCfgG d s).w * (c.combCfgG d s).J := by
  show c.hcombN d s = d.w * (s * c.hcombNc d s)
  rw [Cfg.hcombN, Nat.mul_assoc]

theorem hzw_eq (d : CombData) (s : Nat) : (c.combCfgG d s).zw = 0 := by
  unfold TCombCfg.zw; rw [← hcombN_eq, Nat.sub_self]

theorem combSlotsH_eq (c : Cfg) (d : CombData) (s : Nat) : combSlots (c.combCfgG d s).toComb = [AP, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

/-- The temporary area, for at most nine words, is apart from the table of
`k + c₀`'s bits (`64 (n + 1)` bytes from `bitsAt n 0`): for nine, it is slot 55's. -/
theorem tmp_apart_hbits (c : Cfg) (h9' : c.n ≤ 9) :
    c.sl TMP + 8 * c.n ≤ bitsAt c.n 0 ∨ bitsAt c.n 0 + (64 * c.n + 64) ≤ c.sl TMP := by
  rw [bitsAt_eq, sl_eq']
  by_cases h9 : c.n = 9
  · right
    rw [show ix c TMP = 55 by unfold ix; rw [ite_eq_left h9, ite_eq_left rfl], h9]
    decide
  by_cases h6 : c.n = 6
  · right; rw [ix_tmp6 c h6, h6]; decide
  · left; rw [ix_of_ne c (.inr fun h => h.elim h9 h6)]; unfold TMP; omega_arith

theorem combLayH {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    CombLay (c.combCfgG d s).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain hJ : (c.combCfgG d s).toComb.J = s * c.hcombNc d s := by rw [TCombCfg.toComb_J]; rfl
  have hJ4 := hd.J
  obtain hJ1 : 1 ≤ s * c.hcombNc d s := Nat.mul_pos hd.st (by have := hd.nc.1; omega_arith)
  have h9 := hd.n9
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_arith, by rw [hJ]; omega_arith⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * (s * c.hcombNc d s) ≤ 8192; rw [bitsAt_eq]; omega_arith
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgG d s).toComb = combW (c.combCfg d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ, show (c.combCfgG d s).toComb.bits = bitsAt c.n 0 from rfl]
      rcases tmp_apart_hbits c h9 with h | h
      · exact Or.inr h
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLayH {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    TCombLay (c.combCfgG d s) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hN := hd.N
  have hw := hd.w
  have h9 := hd.n9
  have hk : (c.combCfgG d s).kbytes = c.hcombN d s := rfl
  have hbits : (c.combCfgG d s).bits = bitsAt c.n 0 := rfl
  have hz := hzw_eq (c := c) d s
  refine ⟨combLayH hc hd, hw, Nat.le_of_eq (hcombN_eq d s), ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_arith⟩, ?_, ?_⟩
  · show bitsAt c.n 0 + c.hcombN d s + 8 * (c.combCfgG d s).zw ≤ 8192
    rw [hz, bitsAt_eq]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgG d s).toComb = combW (c.combCfg d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk, hz]
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_hbits c h9 with h | h
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlotsH_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_arith) this
    omega_arith

/-- The comb's constants. -/
theorem hValsG {d : CombData} {s : Nat} {P : Point c.C} (hc : BaseCfgOk c) (hd : HCombOk c d s P) :
    HVals (c.combCfgG d s) c.C P (c.hcombNc d s) s d.tbl where
  hamb := hd.hamb
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl

/-- The comb's tables, from the arguments' facts, for the configuration's
`gtab`. -/
theorem tbl_of_gtab {d : CombData} (hcd : c.gtab = some d) {s₀ s : State} (hp : Pre c s₀)
    (hrd : s.rd = s₀.rd) (hu : Unch (s₀.gpr .r8) [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms d.tsym) (c.combWords d) ∧ ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs (s₀.gpr .r8) (s₀.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  tbl_of_held_mem (gtab_mem_consts hcd) hp.tbls (by rw [hp.wr]; simp)
    (fun r hr => by rw [hrd, hp.rd]; simp [hr]) hu

/-- What `[k]G` by the signed comb writes: the comb's slots, `EM`, `k + c₀`
(`n + 1` words at `WK`) and the table of its bits. -/
abbrev hW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
    [(bitsAt c.n 0, 64 * c.n + 64), (c.sl WK, 8 * (c.n + 1))]

theorem fixedOk_hW : FixedOk c (hW c) := by
  refine FixedOk.append (fixedOk_slW (by decide)) fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (j := WK) (by decide)))

theorem apart_hW4 : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ hW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro i hi w hw
  obtain hi45 : i < 45 ∧ i ≠ TMP ∧ i < WK := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rcases List.mem_append.mp hw with hw | hw
  · refine apart_slW (fun h => ?_) w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (sl_below_bits c hi45.1 0 0 (.inl hi45.2.1))
    · exact Or.inl (sl_lt c hi45.2.2 (.inl hi45.2.1))

theorem tcombWH_eq (c : Cfg) (d : CombData) (s : Nat) : tcombW (c.combCfgG d s) = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + c.hcombN d s, 8 * (c.combCfgG d s).zw)] := rfl

/-- `R = [k]G` by the signed comb of `combCfgG d st`, its additions `add` and
its doublings `dbl`, from the bits of `k + c₀` at the table of `k`'s bits
(the `N` the comb reads): `b R mod p` in `EM`, then the comb (`gMulGW`).
`add` and `dbl` add at every state the comb reaches from one whose only
change is `b R mod p` in `EM`. -/
theorem gMulGW_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p) (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0) {k : Nat}
    (hb : ∀ t < c.hcombN d st, s.mem (off base (bitsAt c.n 0 + t)) =
      if (k + c.hcombC0 d st).testBit t then 1 else 0)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {add dbl : Prog isa}
    (hadd : ∀ s₃ : State, Unch base [(c.sl EM, 8 * c.n)] s.mem s₃.mem →
      wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b → ∀ t, Unch base (tcombW (c.combCfgG d st)) s₃.mem t.mem →
      HAddAt (c.combCfgG d st) c.C base size true add t)
    (hdbl : ∀ s₃ : State, Unch base [(c.sl EM, 8 * c.n)] s.mem s₃.mem →
      wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b → ∀ t, Unch base (tcombW (c.combCfgG d st)) s₃.mem t.mem →
      HAddAt (c.combCfgG d st) c.C base size false dbl t) :
    WP isa (c.gMulGW d st add dbl).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧
      Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
        [(bitsAt c.n 0, c.hcombN d st)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (k < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have h8 := hd.n9
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hEM : c.sl EM = 64 + 8 * c.n * 40 := sl_eq c EM
  have hb0 := bitsAt_eq c 0
  have hc0d : c.hcombC0 d st = (2 ^ c.hcombN d st - 1 - c.C.n) / 2 := rfl
  show WP isa (.seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b))) ((c.combCfgG d st).combH st add dbl).inline) s _
  -- `b R mod p` in `EM`.
  refine WP.seq (WP.mono_syms (setConst_ok hs (n := c.n) (o := c.sl EM) (x := c.mont c.C.b)
    (sl_le c h7 (by decide)) (by have := hc.p_lt; have := hmont c.C.b; omega_arith))
    fun s₃ ⟨e₃, k₃, O₃⟩ sy₃ => ?_)
  obtain hs₃ := hs.of_keepRegs k₃ (by decide)
  obtain hmp₃ : wordsVal s₃.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch O₃.unch h7 hn (i := MP) (by decide) (apart_slW (l := [EM]) (by decide))).trans hmp
  obtain hz₃ : wordsVal s₃.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch O₃.unch h7 hn (i := ZERO) (by decide) (apart_slW (l := [EM]) (by decide))).trans hz
  obtain hTM₃ : TblMem s₃ (s.syms d.tsym) (c.combWords d) :=
    hTM.of_unch (by rw [k₃.rd, k₃.wr]) O₃.unch (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact sl_le c h7 (by decide)) hout
  -- The comb, from the bits of `B = (k + c₀) mod 2^N`.
  obtain hF : HCombFixed (c.combCfgG d st) base size s₃ ((k + c.hcombC0 d st) % 2 ^ c.hcombN d st) (s.syms d.tsym)
      (tcombWords (c.combCfgG d st).M.n (2 ^ (64 * (c.combCfgG d st).M.n)) c.C.p d.tbl) := by
    refine ⟨hz₃, fun t ht => ?_, by rw [sy₃]; rfl, hTM₃, hout⟩
    change t < c.hcombN d st at ht
    change s₃.mem (off base (bitsAt c.n 0 + t)) = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and,
      O₃.unch.byte (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_arith) (by omega_arith)]
    exact hb t ht
  refine WP.mono (combH_ok (tcombLayH hc hd) hC (hValsG hc hd) hc.p_lt hs₃ (modP_of hc hmp₃) hF rfl
      (hcombN_eq d st) hd.ws (show c.n ≤ 10 by omega_arith) hd.st hd.nc.1 hd.nc.2
      (hadd s₃ O₃.unch e₃) (hdbl s₃ O₃.unch e₃))
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', fun hlt => ?_⟩
  · exact (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [powClob, clob]).trans K'
  · rw [tcombWH_eq, hzw_eq] at U'
    refine Unch.cover (O₃.unch.trans U') fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
        (show EM ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] by decide)),
        Nat.le_refl _, Nat.le_refl _⟩
    · have sub : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
          i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] := by decide
      exact ⟨w, List.mem_append_left _ (List.map_subset _ sub hw), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by dsimp only; omega_arith,
        by dsimp only; omega_arith⟩
  · obtain hN1 : 1 ≤ c.hcombN d st := by
      have := hd.nc.1; have := hd.w.1; have := hd.st
      unfold Cfg.hcombN; exact Nat.mul_pos (Nat.mul_pos (by omega_arith) (by omega_arith)) (by omega_arith)
    obtain eN : c.hcombNc d st * (c.combCfgG d st).w * st = c.hcombN d st :=
      mul3 (c.hcombNc d st) d.w st
    rw [hHi_zero, eN, Nat.mod_mod, hc0d,
      hamb_final hC hd.hamb.onP hd.hamb.dbl hd.hamb.ord hlt hd.n_le hN1 hc.n_odd] at R'
    exact R'

/-- `R = [k]G` by the signed comb, for `k` in slot `src`: `k + c₀` and its
bits (`hPrep`), then `b R mod p` in `EM` and the comb (`gMulG d s`), with its
tables where it reads them. -/
theorem gMulH_ok' (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) {base : Addr} {g : Reg → BitVec 64}
    {s : State} (hs : Scr s base size) (F : Fixed c base g s.mem) {src : Nat} (hsrc : src < 45)
    (hsT : src ≠ TMP) (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hnc : Mont.callOf c.MP' = none) :
    WP isa ((.seq (c.hPrep d st (c.sl src)) (c.gMulG d st) : Prog isa)).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (hW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (sv c base s src < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s src) (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have h8 := hd.n9
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hWK : c.sl WK = 64 + 8 * c.n * 71 := sl_eq c WK
  obtain hsrcle := sl_le c h7 hsrc
  obtain hsrcWK := sl_lt c (show src < WK by unfold WK; omega_arith) (.inl hsT)
  have hb0 := bitsAt_eq c 0
  obtain hk := wordsVal_lt s.mem base (c.sl src) c.n
  obtain hXle : 2 ^ c.hcombN d st ≤ 2 ^ (64 * c.n) * 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0 d st = (2 ^ c.hcombN d st - 1 - c.C.n) / 2 := rfl
  obtain hsum : wordsVal s.mem base (c.sl src) c.n + c.hcombC0 d st < 2 ^ (64 * (c.n + 1)) := by
    rw [hP1, hc0d]; omega_arith
  show WP isa (.seq (.seq (.block (WinCfg.addConst c.n (c.sl src) c.winK (c.hcombC0 d st)))
    (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))) (c.gMulG d st).inline) s _
  -- `k + c₀` at `WK`.
  refine WP.seq (WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl WK)
    (c := c.hcombC0 d st) h0 hsrcle (by omega_arith) (Or.inl hsrcWK) (by omega_arith) hsum)
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- Its bits at `bitsAt n 0`.
  refine WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl WK) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (Or.inr (by omega_arith))) fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁] at b₂
  obtain U₂ : Unch base [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))] s.mem s₂.mem :=
    O₁.unch.trans O₂.unch
  obtain F₂ := F.unch h7 hn (W := [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))]) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (j := WK) (by decide)))
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))) U₂
  obtain hTM₂ : TblMem s₂ (s.syms d.tsym) (c.combWords d) :=
    hTM.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) hout
  -- The additions, calls of the complete addition for any `a`.
  have hadd : ∀ (aff : Bool) (s₃ : State), Unch base [(c.sl EM, 8 * c.n)] s₂.mem s₃.mem →
      wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b →
      ∀ t, Unch base (tcombW (c.combCfgG d st)) s₃.mem t.mem → HAddAt (c.combCfgG d st) c.C base size aff
        ((c.combCfgG d st).genAdd (c.mont (3 * c.C.b)) (some c.addCompleteFn)) t := by
    intro aff s₃ U₃ e₃
    obtain hap₃ : wordsVal s₃.mem base (c.sl AP) c.n = c.mont c.C.a :=
      (sv_unch U₃ h7 hn (i := AP) (by decide) (apart_slW (l := [EM]) (by decide))).trans F₂.ap
    obtain hz₃ : wordsVal s₃.mem base (c.sl ZERO) c.n = 0 :=
      (sv_unch U₃ h7 hn (i := ZERO) (by decide) (apart_slW (l := [EM]) (by decide))).trans F₂.zero
    exact genAdd_at (tcombLayH hc hd) hC (hValsG hc hd).unit (c.mont (3 * c.C.b)) (hmont _) (toM_cmont hc _)
      hc.p_lt (fun x hx => by
        simp only [combRo, TCombCfg.toComb, Cfg.combCfgG, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact lt_of_eq_of_lt hap₃ (hmont _)
        · exact lt_of_eq_of_lt e₃ (hmont _)
        · exact lt_of_eq_of_lt hz₃ (by omega_arith))
      (by show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem _ (c.sl AP) c.n) = _
          rw [hap₃]; exact toM_cmont hc _) hc.mp_fn hnc aff
  refine WP.mono (gMulGW_ok hc hC hd hs₂ F₂.mp F₂.zero (k := wordsVal s.mem base (c.sl src) c.n)
      (fun t ht => b₂ t (by omega_arith)) (by rw [sy₂, sy₁]; exact hTM₂) (by rw [sy₂, sy₁]; exact hout)
      (hadd true) (hadd false))
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', R'⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact ((k₁.mono c₁).trans (k₂.mono c₂)).trans K'
  · refine Unch.cover (U₂.trans U') fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | hw | rfl
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _, by dsimp only; omega_arith⟩

/-- `vg_<curve>_mul_base`'s body for Hamburg's comb (`Cfg.hmb`): `k + c₀`
from `K` to `T0` and the bits of its `n` low words (`hPrepB`), then the
signed comb with the additions for `a = -3` (`gMulM3`), from `p`, zero and the
comb's tables: only what `[k]G` may write (`gW`) changes. -/
theorem mulBaseH_ok (hc : BaseCfgOk c) (hC : Law c.C) (hM3 : AM3 c.C) {d : CombData} {st : Nat}
    {P : Point c.C} (hd : HCombOk c d st P) (hN : c.hcombN d st ≤ 64 * c.n) (hnc : Mont.callOf c.MP' = none)
    {base : Addr} {s : State}
    (hs : Scr s base size) (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p)
    (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0) (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa ((.seq (c.hPrepB d st (c.sl K)) (c.gMulM3 d st) : Prog isa)).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (gW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (wordsVal s.mem base (c.sl K) c.n < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX))
        (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
        (mul (wordsVal s.mem base (c.sl K) c.n) (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have h8 := hd.n9
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hT0 : c.sl T0 = 64 + 8 * c.n * 23 := sl_eq c T0
  obtain hT1 : c.sl T1 = 64 + 8 * c.n * 24 := sl_eq c T1
  obtain hKs : c.sl K = 64 + 8 * c.n * 31 := sl_eq c K
  obtain hMP : c.sl MP = 64 := by rw [sl_eq c MP]; unfold MP; omega_arith
  obtain hZ : c.sl ZERO = 64 + 8 * c.n * 3 := sl_eq c ZERO
  have hb0 := bitsAt_eq c 0
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0 d st = (2 ^ c.hcombN d st - 1 - c.C.n) / 2 := rfl
  obtain hk := wordsVal_lt s.mem base (c.sl K) c.n
  obtain hXle : 2 ^ c.hcombN d st ≤ 2 ^ (64 * c.n) := Nat.pow_le_pow_right (by decide) hN
  obtain hsum : wordsVal s.mem base (c.sl K) c.n + c.hcombC0 d st < 2 ^ (64 * (c.n + 1)) := by
    rw [hP1, hc0d]; omega_arith
  show WP isa (.seq (.seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl T0) (c.hcombC0 d st)))
    (bits (c.sl T0) (bitsAt c.n 0) (8 * c.n))) (c.gMulM3 d st).inline) s _
  -- `k + c₀` at `T0`, into `T1`.
  refine WP.seq (WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl T0)
    (c := c.hcombC0 d st) h0 (sl_le c h7 (by decide)) (by omega_arith) (Or.inr (by omega_arith))
    (by rw [hP1, hc0d]; omega_arith) hsum)
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain U₁ : Unch base [(c.sl T0, 8 * c.n), (c.sl T1, 8 * c.n)] s.mem s₁.mem := fun x hx => O₁ x (by
    have h1 := hx _ (List.mem_cons_self ..)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    dsimp only at h1 h2; omega_arith)
  -- The bits of its `n` low words, those of `k + c₀` below `2^N`.
  obtain hlow : wordsVal s₁.mem base (c.sl T0) c.n =
      (wordsVal s.mem base (c.sl K) c.n + c.hcombC0 d st) % 2 ^ (64 * c.n) := by
    rw [← e₁, wordsVal_succ_top, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _)]
  refine WP.mono_syms (bits_ok hs₁ (n := c.n) (src := c.sl T0) (dst := bitsAt c.n 0) h0
    (by omega_arith) (by omega_arith) (bitsAt_le c h7 (j := 0) (by decide)) (Or.inl (by omega_arith)))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [hlow] at b₂
  obtain U₂ : Unch base [(c.sl T0, 8 * c.n), (c.sl T1, 8 * c.n), (bitsAt c.n 0, 64 * c.n)] s.mem s₂.mem :=
    U₁.trans O₂.unch
  obtain hap : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ c.sl T0 →
      ∀ w ∈ [(c.sl T0, 8 * c.n), (c.sl T1, 8 * c.n), (bitsAt c.n 0, 64 * c.n)],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun {i} hi hle w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have := sl_le c h7 hi
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega_arith)
  obtain hmp₂ : wordsVal s₂.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₂ h7 hn (i := MP) (by decide) (hap (by decide) (by omega_arith))).trans hmp
  obtain hz₂ : wordsVal s₂.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch U₂ h7 hn (i := ZERO) (by decide) (hap (by decide) (by omega_arith))).trans hz
  obtain hTM₂ : TblMem s₂ (s.syms d.tsym) (c.combWords d) :=
    hTM.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_arith) hout
  -- The comb, its additions those for `a = -3`, with `b R mod p` in `EM`.
  obtain hb3 : ∀ s₃ : State, wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b →
      tmv c.C (c.combCfgG d st).M.n base s₃ (c.combCfgG d st).S.b3 = Fin.ofNat c.C.p c.C.b := fun s₃ e₃ => by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem _ (c.sl EM) c.n) = _
    rw [e₃]; exact toM_cmont hc _
  refine WP.mono (gMulGW_ok hc hC hd hs₂ hmp₂ hz₂ (k := wordsVal s.mem base (c.sl K) c.n)
      (add := c.hm3Add d st) (dbl := c.hm3Dbl d st)
      (fun t ht => by
        rw [b₂ t (by omega_arith), Nat.testBit_mod_two_pow, decide_eq_true (by omega_arith), Bool.true_and])
      (by rw [sy₂, sy₁]; exact hTM₂) (by rw [sy₂, sy₁]; exact hout)
      (fun s₃ _ e₃ t U => HAddAt.call _ (fprogB_noCalls hc.mp_fn hnc _)
        (m3Add_at (tcombLayH hc hd) hC hM3 (hValsG hc hd).unit (hb3 s₃ e₃) (lt_of_eq_of_lt e₃ (hmont _)) t U))
      (fun s₃ _ e₃ t U => HAddAt.call _ (fprogB_noCalls hc.mp_fn hnc _)
        (m3Dbl_at (tcombLayH hc hd) hC hM3 (hValsG hc hd).unit (hb3 s₃ e₃) (lt_of_eq_of_lt e₃ (hmont _)) false t U)))
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', R'⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact ((k₁.mono c₁).trans (k₂.mono c₂)).trans K'
  · refine Unch.cover (U₂.trans U') fun w hw => ?_
    obtain hsl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM],
        (c.sl i, 8 * c.n) ∈ gW c := fun i hi => List.mem_append_left _ (List.mem_map_of_mem hi)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | hw | rfl
    · exact ⟨_, hsl T0 (by decide), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, hsl T1 (by decide), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _,
        by dsimp only; omega_arith⟩

/-- `[k]G` by the signed comb, for the signature: a `GMul` that makes the
table of bits itself. -/
theorem gMulH_gMul (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) (hcd : c.gtab = some d) (hnc : Mont.callOf c.MP' = none) :
    GMul c true ((.seq (c.hPrep d st (c.sl K)) (c.gMulG d st) : Prog isa)).inline (hW c) :=
  ⟨fixedOk_hW, apart_hW4, fun hp s hS => by
    obtain ⟨hTM, hout⟩ := tbl_of_gtab hcd hp hS.rd hS.unch
    rw [← hS.syms] at hTM hout
    exact WP.mono (gMulH_ok' hc hC hd hS.scr hS.fixed (src := K) (by decide) (by decide) hTM hout hnc)
      fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun _ h => by
        rw [← hS.k]; exact R' (by rw [hS.k]; exact h)⟩⟩

theorem signG_inline (c : Cfg) (gm : Prog isa) : (c.signGW gm).inline = .seq (.block c.setup) (.seq (c.kBitsIf true)
    (.seq gm.inline (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))))) := by
  show Code.seq _ (Code.seq (c.kBitsIf true).inline (Code.seq _
    (Code.seq c.pPow.inline (Code.seq c.middle.inline (Code.seq c.nPow.inline c.scalar.inline))))) = _
  rw [kBitsIf_inline]
  rfl

/-- `sign_ok` for `signGW` with `[k]G` by the signed comb of `d`. -/
theorem signG_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat} {P : Point c.C}
    (hd : HCombOk c d st P) (hcd : c.gtab = some d) {s₀ : State} (hp : Pre c s₀)
    (hnc : Mont.callOf c.MP' = none) :
    WP isa (c.signGW (.seq (c.hPrep d st (c.sl K)) (c.gMulG d st))).inline s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ SignPost c s₀ s' := by
  rw [signG_inline]
  exact stage₁ hc (Or.inr (Or.inr rfl)) hp.setup fun _ S₁ => stage₂ hc (gMulH_gMul hc hC hd hcd hnc) hp rfl S₁ fun _ S₂ =>
    stage₃ hc S₂ fun _ S₃ => stage₄ hc hC hp rfl S₃

end VG.Proof.Ecdsa.X86_64
