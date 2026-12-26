module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Absorb
public import VerifiedGarbage.Proof.SlhDsa.Shake
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the SHAKE `thash4`'s proof is split in a chain of modules, so that a change rebuilds only the modules after it

/-!
# SLH-DSA on x86 (32-bit), `thash4`: a lane's padding and output

After the absorbing loop the state represents the message, `edx` the bytes
of its last block (`len mod 136`). SHAKE's suffix `0x1f` is XORed into the
row after them (`padRows_wp`), and `0x80` into the block's last byte
(`pad_wp`); the permutation then gives `finalState`, whose first `n` bytes
are the lane's output (`Proof/SlhDsa/Shake.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr Piece)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Proof.Sha3 (byteOf Rep xorAt xorByte)
open VG.Impl.SlhDsa.X86.Thash4 (padRow padRows pad)

/-- `xor d, v` -/
theorem wp_xori {s : State} {is : List Instr} {Q : State → Prop} {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d ^^^ v) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .xor d (.imm v) :: is)) s Q :=
  cons rfl (k _ (Upd.flags _ _ _ _ _ _))

/-- A doubleword XORed with the immediate `c`, byte by byte. -/
theorem xorImm_at (m : Mem) (W : Addr) (c : BitVec 32) {o j : Nat} (ho : o < 2 ^ 32) (hj : j < 2 ^ 32) :
    m.writeW (W + BitVec.ofNat 64 o) (m.readW (W + BitVec.ofNat 64 o) 32 ^^^ c) (W + BitVec.ofNat 64 j) =
      if o ≤ j ∧ j < o + 4 then m (W + BitVec.ofNat 64 j) ^^^ c.extractLsb' (8 * (j - o)) 8
      else m (W + BitVec.ofNat 64 j) := by
  by_cases h : o ≤ j ∧ j < o + 4
  · rw [ite_eq_left h]
    have e : W + BitVec.ofNat 64 j = (W + BitVec.ofNat 64 o) + BitVec.ofNat 64 (j - o) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega_using [h]]
    rw [e, writeW_byte _ _ _ (by omega_using [h]), extractLsb'_xor, ← Mem.readW_byte m _ (by omega_using [h])]
  · rw [ite_eq_right h, writeW_out _ _ _ ?_]
    rw [Offset.sub_toNat' W (by omega_using [ho]) (by omega_using [hj])]
    split <;> rename_i h' <;> omega_using [h, h', ho, hj]

/-- The final state's bytes before the permutation, after `r` rows of the
suffix: the suffix XORed in if the message ended before row `r`. -/
def padSt (q r : Nat) (A : Spec.Sha3.State) : Spec.Sha3.State := if q < 8 * r then xorByte A q 0x1f else A

/-- After the absorbing loop, in lane `k`, and the suffix's rows before `r`. -/
structure PS (n : Nat) (s₀ : State) (k r : Nat) (s : State) : Prop where
  lc : LC n s₀ k s
  edx : s.gpr .edx = BitVec.ofNat 32 (msgLen s₀ % 136)
  st : SB s.mem (WA s₀) (padSt (msgLen s₀ % 136) r (Rep 136 (msg s₀ k)))

/-- The loop's end gives the padding's start. -/
theorem AS.pad {n : Nat} {s₀ : State} {k : Nat} {s : State} (h : AS n s₀ k (nIt s₀) s) : PS n s₀ k 0 s := by
  have e : off s₀ (nIt s₀) = 136 * (msgLen s₀ / 136) := by simp only [off, nIt]; rw [Nat.min_eq_right (by omega_using [])]
  refine ⟨h.lc, by rw [h.edx, e]; congr 1; omega_using [], ?_⟩
  have ht : (msg s₀ k).take (136 * nIt s₀) = msg s₀ k :=
    List.take_of_length_le (by rw [Pre.msg_length]; simp only [nIt]; omega_using [])
  simp only [padSt, Nat.mul_zero, Nat.not_lt_zero, ite_false]
  rw [← ht]; exact h.st

/-- A comparison keeps the padding's state. -/
theorem PS.flags {n : Nat} {s₀ : State} {k r : Nat} {s s' : State} (h : PS n s₀ k r s) (u : Fupd s s') :
    PS n s₀ k r s' :=
  ⟨⟨h.lc.ctx.regs u.rd u.wr u.mem (by rw [u.gpr]) (by rw [u.gpr]), by rw [u.gpr]; exact h.lc.esi,
    by rw [u.mem]; exact h.lc.frame, fun j hj => by rw [u.mem]; exact h.lc.done j hj,
    fun x hx => by rw [u.mem]; exact h.lc.msgOk x hx⟩, by rw [u.gpr]; exact h.edx, by rw [u.mem]; exact h.st⟩

/-- The suffix's rows before `r ≤ 17`. -/
theorem padRows_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) :
    ∀ r ≤ 17, ∀ s, PS n s₀ k 0 s → WP isa (padRows r) s (PS n s₀ k r)
  | 0, _, s, h => WP.block_nil h
  | r + 1, hr, s, h => by
    have hm := hp.len_mod
    refine WP.seq (WP.mono (padRows_wp hp hk r (by omega_using [hr]) s h) fun s₁ h₁ => ?_)
    refine WP.seq (wp_cmpi fun s₂ u₂ _ z₂ => WP.block_nil ?_)
    have h₂ := h₁.flags u₂
    have ev : isa.eval .e s₂ = some (decide (msgLen s₀ % 136 = 8 * r)) := by
      rw [show isa.eval .e s₂ = s₂.zf from rfl, z₂, h₁.edx, Proof.MlKem.X86.sub_beq_zero,
        Proof.MlKem.X86.toNat_ofNat32 (by omega_using []), Proof.MlKem.X86.toNat_ofNat32 (by omega_using [hr])]
    refine WP.ite _ ev (fun e => ?_) (fun e => WP.block_nil ⟨h₂.lc, h₂.edx, ?_⟩)
    · have eq : msgLen s₀ % 136 = 8 * r := of_decide_eq_true e
      have hw : addr (work s₀) (8 * r) = WA s₀ + BitVec.ofNat 64 (8 * r) :=
        hp.work_addr (by simp [workLen]; omega_using [hr])
      refine wp_ldm h₂.lc.ctx.ebx (by rw [hw]; exact hp.work_inRW h₂.lc.ctx (by simp [workLen]; omega_using [hr]))
        fun s₃ u₃ => wp_xori fun s₄ u₄ => ?_
      refine wp_stm (h₂.lc.ctx.ebx ▸ (u₄.other _ (by decide)).trans (u₃.other _ (by decide)))
        (by rw [hw, u₄.wr, u₃.wr]; exact hp.work_in h₂.lc.ctx (by simp [workLen]; omega_using [hr]))
        fun s₅ u₅ => WP.block_nil ?_
      have m₅ : s₅.mem = s₂.mem.writeW (WA s₀ + BitVec.ofNat 64 (8 * r))
          (s₂.mem.readW (WA s₀ + BitVec.ofNat 64 (8 * r)) 32 ^^^ 0x1f) := by
        rw [u₅.mem, u₄.gpr, u₃.gpr, u₄.mem, u₃.mem, hw]
      have g : ∀ g, g ≠ .eax → s₅.gpr g = s₂.gpr g := fun g hg => by
        rw [congrFun u₅.gpr, u₄.other _ hg, u₃.other _ hg]
      refine ⟨h₂.lc.store hp hk (o := 8 * r) (by omega_using [hr]) (u₅.rd.trans (u₄.rd.trans u₃.rd))
          (u₅.wr.trans (u₄.wr.trans u₃.wr)) (g _ (by decide)) (g _ (by decide)) (g _ (by decide)) m₅,
        by rw [g _ (by decide)]; exact h₂.edx, fun j hj => ?_⟩
      rw [m₅, xorImm_at _ _ _ (by omega_using [hr]) (by omega_using [hj]), h₂.st j hj]
      simp only [padSt]
      rw [ite_eq_right (show ¬ msgLen s₀ % 136 < 8 * r by omega_using [eq]),
        ite_eq_left (show msgLen s₀ % 136 < 8 * (r + 1) by omega_using [eq]),
        Proof.Sha3.byteOf_xorByte _ _ _ hj, eq]
      by_cases h₀ : j = 8 * r
      · subst h₀
        rw [ite_eq_left ⟨Nat.le_refl _, by omega_using []⟩, ite_eq_left rfl, Nat.sub_self, Nat.mul_zero]
        rfl
      · rw [ite_eq_right h₀]
        by_cases h₁ : 8 * r ≤ j ∧ j < 8 * r + 4
        · rw [ite_eq_left h₁]
          have : (0x1f : BitVec 32).extractLsb' (8 * (j - 8 * r)) 8 = 0 := by
            have : j - 8 * r = 1 ∨ j - 8 * r = 2 ∨ j - 8 * r = 3 := by omega_using [h₀, h₁]
            rcases this with e | e | e <;> rw [e] <;> rfl
          rw [this]; exact BitVec.xor_zero
        · rw [ite_eq_right h₁]
    · have ne : ¬ msgLen s₀ % 136 = 8 * r := of_decide_eq_false e
      have e' : (msgLen s₀ % 136 < 8 * (r + 1)) ↔ (msgLen s₀ % 136 < 8 * r) := by omega_using [ne, hm]
      simp only [padSt]
      rw [show (if msgLen s₀ % 136 < 8 * (r + 1) then xorByte (Rep 136 (msg s₀ k)) (msgLen s₀ % 136) 0x1f
          else Rep 136 (msg s₀ k)) = (if msgLen s₀ % 136 < 8 * r then xorByte (Rep 136 (msg s₀ k)) (msgLen s₀ % 136) 0x1f
          else Rep 136 (msg s₀ k)) from by simp only [e']]
      exact h₂.st

/-- The state before the last permutation: the message, SHAKE's suffix and
the last byte of padding. -/
abbrev padded (s₀ : State) (k : Nat) : Spec.Sha3.State :=
  xorByte (xorByte (Rep 136 (msg s₀ k)) (msgLen s₀ % 136) 0x1f) 135 0x80

/-- The padding, after the absorbing loop: `0x1f` after the message, `0x80`
in the block's last byte. -/
theorem pad_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {s : State}
    (h : PS n s₀ k 0 s) :
    WP isa pad s fun s' => LC n s₀ k s' ∧ SB s'.mem (WA s₀) (padded s₀ k) := by
  have hm := hp.len_mod
  refine WP.seq (WP.mono (padRows_wp hp hk 17 (Nat.le_refl _) s h) fun s₂ h₂ => ?_)
  have hw : addr (work s₀) 132 = WA s₀ + BitVec.ofNat 64 132 := hp.work_addr (by simp [workLen])
  refine wp_ldm h₂.lc.ctx.ebx (by rw [hw]; exact hp.work_inRW h₂.lc.ctx (by simp [workLen]))
    fun s₃ u₃ => wp_xori fun s₄ u₄ => ?_
  refine wp_stm (h₂.lc.ctx.ebx ▸ (u₄.other _ (by decide)).trans (u₃.other _ (by decide)))
    (by rw [hw, u₄.wr, u₃.wr]; exact hp.work_in h₂.lc.ctx (by simp [workLen]))
    fun s₅ u₅ => WP.block_nil ?_
  have m₅ : s₅.mem = s₂.mem.writeW (WA s₀ + BitVec.ofNat 64 132)
      (s₂.mem.readW (WA s₀ + BitVec.ofNat 64 132) 32 ^^^ 0x80000000) := by
    rw [u₅.mem, u₄.gpr, u₃.gpr, u₄.mem, u₃.mem, hw]
  have g : ∀ g, g ≠ .eax → s₅.gpr g = s₂.gpr g := fun g hg => by
    rw [congrFun u₅.gpr, u₄.other _ hg, u₃.other _ hg]
  refine ⟨h₂.lc.store hp hk (o := 132) (by decide) (u₅.rd.trans (u₄.rd.trans u₃.rd))
      (u₅.wr.trans (u₄.wr.trans u₃.wr)) (g _ (by decide)) (g _ (by decide)) (g _ (by decide)) m₅, fun j hj => ?_⟩
  have hq : msgLen s₀ % 136 < 8 * 17 := by omega_using [hm]
  rw [m₅, xorImm_at _ _ _ (by decide) (by omega_using [hj]), h₂.st j hj]
  simp only [padSt, padded]
  rw [ite_eq_left hq, Proof.Sha3.byteOf_xorByte _ 135 _ hj]
  generalize byteOf (xorByte (Rep 136 (msg s₀ k)) (msgLen s₀ % 136) 0x1f) j = X
  by_cases h₀ : j = 135
  · subst h₀
    rw [ite_eq_left ⟨by decide, by decide⟩, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h₀]
    by_cases h₁ : 132 ≤ j ∧ j < 132 + 4
    · rw [ite_eq_left h₁]
      have : (0x80000000 : BitVec 32).extractLsb' (8 * (j - 132)) 8 = 0 := by
        have : j - 132 = 0 ∨ j - 132 = 1 ∨ j - 132 = 2 := by omega_using [h₀, h₁]
        rcases this with e | e | e <;> rw [e] <;> rfl
      rw [this]; exact BitVec.xor_zero
    · rw [ite_eq_right h₁]

end VG.Proof.SlhDsa.X86.Thash4
