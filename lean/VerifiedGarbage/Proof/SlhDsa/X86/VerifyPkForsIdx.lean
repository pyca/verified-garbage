module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkFors
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: the indices

`Fors.index t` reads the four bytes of the digest from byte `⌊t·a / 8⌋`
big-endian, shifts them right by `32 - (t·a mod 8) - a` and keeps `a` bits:
index `t` of `base_2b(md, a, k)` (`idx_val`), whatever the bytes past `md`
(`index_ok`, `indices_ok`).
-/

-- separate module: one stage of the proof of `forsPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (pre pre_succ need digitAt_three base2b_eq div_shift8)

theorem or_shift8 (x y : Nat) (hy : y < 2 ^ 8) : x * 2 ^ 8 ||| y = 256 * x + y := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hy]

/-- Four bytes, big-endian. -/
theorem bytes4_val (x₀ x₁ x₂ x₃ : Byte) :
    (x₀ ++ x₁ ++ x₂ ++ x₃ : BitVec 32).toNat = 256 * (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) + x₃.toNat := by
  have h₁ := x₁.isLt; have h₂ := x₂.isLt; have h₃ := x₃.isLt
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  rw [or_shift8 _ _ h₁, or_shift8 _ _ h₂, or_shift8 _ _ h₃]
  omega

theorem at_succ (S : Addr) (o : Nat) : at' S o + 1 = at' S (o + 1) := by
  rw [at', at', BitVec.add_assoc, show (1 : Addr) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

/-- `pre` reads only the bytes below `i`. -/
theorem pre_congr {X Y : List Byte} : ∀ i, (∀ j < i, X.getD j 0 = Y.getD j 0) → pre X i = pre Y i
  | 0, _ => rfl
  | i + 1, h => by rw [pre_succ, pre_succ, pre_congr i fun j hj => h j (by omega), h i (by omega)]

/-- What `Fors.index t` computes from the digest's bytes in `m`, as `m₀` has them. -/
theorem idx_val {p : Params} (hp : FP p) {m m₀ : Mem} {S : Addr}
    (hm : bytesAt m (at' S Layout.oDigest) 64 = bytesAt m₀ (at' S Layout.oDigest) 64) {t : Nat} (ht : t < p.k) :
    (bswap (m.readW (at' S (Layout.oDigest + t * p.a / 8)) 32) >>> (32 - t * p.a % 8 - p.a)) &&&
      BitVec.ofNat 32 (2 ^ p.a - 1) = BitVec.ofNat 32 ((base2b (mdAt p m₀ S) p.a p.k).getD t 0) := by
  have ha1 := hp.a1; have ha := hp.a; have hmd := hp.md
  have hta : t * p.a + p.a ≤ p.k * p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  have hmd' : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  have hneed : need p.a t ≤ p.mdLen := by simp only [need, hmd']; rw [Nat.succ_mul]; omega
  have hn1 : t * p.a / 8 + 1 ≤ need p.a t := by simp only [need]; rw [Nat.succ_mul]; omega
  have ho : t * p.a / 8 + 3 < 64 := by omega
  have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
  obtain ⟨X, hX⟩ : ∃ X, X = bytesAt m₀ (at' S Layout.oDigest) 64 := ⟨_, rfl⟩
  have hb : ∀ j < 64, m (at' S (Layout.oDigest + j)) = X.getD j 0 := fun j hj => by
    rw [hX, bytesAt_getD _ _ hj, ← Base.byte_of_bytesAt hm hj, at', ofNat_add']
  have e : Proof.SlhDsa.digitAt (mdAt p m₀ S) p.a t = Proof.SlhDsa.digitAt X p.a t := by
    simp only [Proof.SlhDsa.digitAt]
    rw [pre_congr (Y := X) _ fun j hj => by
      rw [hX, mdAt, bytesAt_getD _ _ (by omega), bytesAt_getD _ _ (by omega)]]
  rw [base2b_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.getD_some, e, digitAt_three X ha t]
  apply BitVec.eq_of_toNat_eq
  rw [Proof.MlKem.X86.toNat_and_mask _ _ (by omega), Proof.MlKem.X86.toNat_shr, bswap_readW, at_succ, at_succ, at_succ,
    bytes4_val, toNat_ofNat_lt (by
      have := Nat.mod_lt (((X.getD (t * p.a / 8) 0).toNat * 65536 + (X.getD (t * p.a / 8 + 1) 0).toNat * 256 +
        (X.getD (t * p.a / 8 + 2) 0).toNat) / 2 ^ (24 - t * p.a % 8 - p.a)) (Nat.two_pow_pos p.a)
      have : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
      omega),
    show Layout.oDigest + t * p.a / 8 + 1 + 1 + 1 = Layout.oDigest + (t * p.a / 8 + 3) by omega,
    show Layout.oDigest + t * p.a / 8 + 1 + 1 = Layout.oDigest + (t * p.a / 8 + 2) by omega,
    show Layout.oDigest + t * p.a / 8 + 1 = Layout.oDigest + (t * p.a / 8 + 1) by omega,
    hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega),
    show 32 - t * p.a % 8 - p.a = (24 - t * p.a % 8 - p.a) + 8 by omega, div_shift8 _ _ _ (BitVec.isLt _)]


/-- The digest is kept in the body. -/
theorem keepDigest {p : Params} {stk4 SL : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) :
    bytesAt s.mem (at' (scrA s₀) Layout.oDigest) 64 = bytesAt s₀.mem (at' (scrA s₀) Layout.oDigest) 64 :=
  h.keepS hb (by lo) (changes_disj hp.n32 _ (by lo) (by lo) (by lo) (fun k _ => by lo) (fun k _ => by lo) (by lo)
    (by lo) (by lo))

/-- `Fors.index t`: index `t` to `oFidx + 8t`. -/
theorem index_ok {p : Params} {stk4 : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 p.forsSigLen s₀)
    (hb : Body p stk4 s₀ s) {t : Nat} (ht : t < p.k) :
    WP isa (.block (Impl.SlhDsa.X86.Fors.index p.a t)) s (fun s' => Body p stk4 s₀ s' ∧
      s'.mem.readW (at' (scrA s₀) (Layout.oFidx + 8 * t)) 32 = BitVec.ofNat 32 (Ix p s₀ t) ∧
      Frame [⟨at' (scrA s₀) (Layout.oFidx + 8 * t), 4⟩] s.mem s'.mem) := by
  have ha1 := hp.a1; have ha := hp.a; have hmd := hp.md; have hk := hp.k
  have hta : t * p.a + p.a ≤ p.k * p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  have hmd' : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
  simp only [Impl.SlhDsa.X86.Fors.index]
  refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_shr (by omega) fun s₃ u₃ _ => wp_andi fun s₄ u₄ => wp_stm rfl ?_ fun s₅ u₅ => WP.block_nil ?_
  · rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), addr_ebx h hb (by lo)]
    exact inS h hb (by lo)
  have b₄ : Body p stk4 s₀ s₄ := hb.regs (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  have e₄ : s₄.gpr .eax = BitVec.ofNat 32 (Ix p s₀ t) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr, addr_ebx h hb (by lo)]
    exact idx_val hp (keepDigest hp h hb) ht
  rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
    addr_ebx h hb (by lo), e₄] at u₅
  have fr : Frame [⟨at' (scrA s₀) (Layout.oFidx + 8 * t), 4⟩] s.mem s₅.mem := by
    rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _
  exact ⟨b₄.write u₅.rd u₅.wr (by rw [u₅.gpr]) (by rw [u₅.gpr]) (by rw [u₅.mem]; exact frame_writeW (w := 32) _ _ _)
      fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact sub_fidx _ (by lo) (by lo),
    by rw [u₅.mem, Mem.readW_writeW_self32], fr⟩

/-- The indices below `w`. -/
theorem indices_ok {p : Params} {stk4 : Nat} (hp : FP p) {s₀ : State} (h : Base p stk4 p.forsSigLen s₀) :
    ∀ w ≤ p.k, ∀ s, Body p stk4 s₀ s → WP isa (.block ((List.range w).flatMap (Impl.SlhDsa.X86.Fors.index p.a))) s
      (fun s' => Body p stk4 s₀ s' ∧
        (∀ t < w, s'.mem.readW (at' (scrA s₀) (Layout.oFidx + 8 * t)) 32 = BitVec.ofNat 32 (Ix p s₀ t)) ∧
        SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧ (x + 1 ≤ Layout.oFidx ∨ Layout.oFidx + 8 * w ≤ x))) := by
  have hk := hp.k
  intro w
  induction w with
  | zero => intro _ s hb; exact WP.block_nil ⟨hb, fun t ht => absurd ht (Nat.not_lt_zero _), SAgree.refl _ _ _⟩
  | succ w ih =>
    intro hw s hb
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega) s hb) fun s₁ ⟨b₁, f₁, a₁⟩ => ?_)
    refine (index_ok hp h b₁ (t := w) (by omega)).mono fun s' ⟨b', e', fr⟩ => ⟨b', fun t ht => ?_, ?_⟩
    · by_cases e : t = w
      · subst e; exact e'
      · rw [(agree_frame1 fr (by lo)).word fun i hi => ⟨by lo, by lo⟩]; exact f₁ t (by omega)
    · exact (a₁.trans (agree_frame1 fr (by lo))).mono fun x ⟨hx, h'⟩ => ⟨⟨hx, by omega⟩, hx, by omega⟩

theorem index_fix (a t : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx]) (Impl.SlhDsa.X86.Fors.index a t) = some (τr [.ebx]) := by
  kernel_rfl

theorem fproTail_taint :
    (VG.X86.sseTaint.checkBlock (τr [.ebx]) (([.mov .esi (.imm 0)] : List Instr) ++ ([.mov .eax (.imm 0),
      .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr))).isSome = true := by
  kernel_rfl

theorem fpro_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr))) (.block [] 1)).isSome = true := by
  rw [check_block, Impl.SlhDsa.X86.Fors.indices, List.append_assoc]
  exact (congrArg Option.isSome (checkBlock_flatMap (A := VG.X86.sseTaint) (index_fix p.a) _ _)).trans fproTail_taint

/-- `forsPk`'s prologue: the indices, and group 0. -/
theorem fpro_piece {p : Params} {stk4 : Nat} (hp : FP p) :
    Piece (FPre p stk4) (FPub p stk4) (fun s₀ s => s = P0 s₀) (fun s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem 0)
      (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr))) := by
  refine pieceSse [.ebx] (fun s₀ s h₀ e => ?_) (fun s₀ s₀' s s' _ _ hpb e e' r hr => by
    rw [List.mem_singleton] at hr; subst hr; subst e e'
    rw [pushed_gpr _ _ (by decide), pushed_gpr _ _ (by decide)]; exact hpb.1) (fpro_taint p)
  have h := h₀.base
  have hk := hp.k
  subst e
  rw [Impl.SlhDsa.X86.Fors.indices, List.append_assoc]
  refine WP.block_append (WP.mono (indices_ok hp h p.k (Nat.le_refl _) _ (Base.P0_body)) fun s₁ ⟨b₁, f₁, _⟩ => ?_)
  refine wp_movi fun s₂ u₂ => wp_movi fun s₃ u₃ => wp_stm rfl ?_ fun s₄ u₄ => WP.block_nil ?_
  · rw [u₃.wr, u₂.wr, u₃.other _ (by decide), u₂.other _ (by decide), addr_ebx h b₁ (by lo)]; exact inS h b₁ (by lo)
  have b₃ : Body p stk4 s₀ s₃ := b₁.regs (by rw [u₃.rd, u₂.rd]) (by rw [u₃.wr, u₂.wr]) (by rw [u₃.mem, u₂.mem])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide)]) (by rw [u₃.other _ (by decide), u₂.other _ (by decide)])
  rw [u₃.other _ (by decide), u₂.other _ (by decide), addr_ebx h b₁ (by lo), u₃.gpr, u₃.mem, u₂.mem] at u₄
  have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 2 0), 4⟩] s₁.mem s₄.mem := by
    rw [u₄.mem]; exact frame_writeW (w := 32) _ _ _
  refine ⟨b₃.write u₄.rd u₄.wr (by rw [u₄.gpr]) (by rw [u₄.gpr]) (by rw [u₃.mem, u₂.mem]; exact fr)
      fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
    by rw [V2, u₄.mem, Mem.readW_writeW_self32]; rfl, fun t ht => ?_, fun t ht => absurd ht (by omega)⟩
  rw [(agree_frame1 fr (by lo)).word fun i hi => ⟨by lo, by lo⟩]; exact f₁ t ht

end VG.Proof.SlhDsa.X86.VerifyPk
