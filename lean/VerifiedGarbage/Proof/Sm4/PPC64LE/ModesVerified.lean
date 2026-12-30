module

public import VerifiedGarbage.Proof.Sm4.CbcScratch
public import VerifiedGarbage.Proof.Sm4.FbScratch
public import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Modes.PPC64LE.Modes
import VerifiedGarbage.Proof.Modes.PPC64LE.Wide
public import VerifiedGarbage.Proof.Modes.PPC64LE.Seq
import VerifiedGarbage.Proof.Modes.Steps
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sm4.PPC64LE.ModesLit
import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.ModesLit
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
public import VerifiedGarbage.Impl.Modes.Ops
public import VerifiedGarbage.Spec.Cfb
public import VerifiedGarbage.Spec.Ofb
public import VerifiedGarbage.Proof.Sm4.PPC64LE.PreparedVerified
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.PreparedVerified
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Modes
import VerifiedGarbage.Proof.Sm4.PPC64LE.CallSum
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Impl.Sm4.PPC64LE.Modes
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.CallSum
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Blocks
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Sm4.Rounds
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Modes.PPC64LE.Core
import VerifiedGarbage.Proof.Sm4.Layout
import VerifiedGarbage.Proof.Sm4.CtrCipher
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Ecb
import VerifiedGarbage.Proof.Aes.Bitsliced
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import all Init.Data.Nat.Bitwise.Basic
public import VerifiedGarbage.Spec.Sm4.Cbc
import VerifiedGarbage.Proof.Sm4.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Sm4.Contract
public import VerifiedGarbage.Proof.Sm4.Prepared
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce

/-! ### `Sm4.PPC64LE.SerialCore`, which this module and modules that import it used -/

section

/-! ### `Sm4.PPC64LE.ModeCore`, which this module and modules that import it used -/

section

/-!
# SM4's core for the modes on PPC64LE

`dirCoreSpec d`: SM4's core for the direction `d`
(`Impl.Sm4.PPC64LE.dirCore d`) meets what the modes need of a core
(`Proof.Modes.PPC64LE.CoreSpec`), with the key a schedule, its cipher
`Spec.Sm4.cipher` for encryption and `Spec.Sm4.invCipher` for decryption,
and the key ready when the working space's table encodes the round keys in
`d`'s order (`Proof.Sm4.Prepared.Holds`).

`prepare` and `crypt` call `vg_sm4_prepare_keys` and
`vg_sm4_crypt_prepared` (`WP.call`, with their contracts on PPC64LE,
`prepPPC64LE` and `cryptPPC64LE`) on the functions' 48 slots, the core's.
Neither function writes `sb` (`r5`) or `r7`, which keeps `r3` across each
call (`prep_keeps`, `crypt_keeps`).
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE
open VG.Impl.Modes.PPC64LE (sb mov)
open VG.Proof.Modes.PPC64LE (ScrIn coreRegion blkRegion blkAddr slotA Layout CoreSpec kept)
open VG.Proof.Sm4 (specDirPPC64LE)
open VG.Spec.Aes (bytesAt)

/-- The schedule at `r3`, outside the regions `rs`. -/
def KeyArgs (s : State) (rs : List Region) (k : Spec.Sm4.Schedule) : Prop :=
  ∃ p : Addr, s.gpr .r3 = p ∧ k = Spec.Sm4.scheduleAt s.mem p ∧ (⟨p, 128⟩ : Region) ∈ s.rd ∧
    p.toNat + 128 ≤ 2 ^ 64 ∧ ∀ r ∈ rs, Region.Disjoint ⟨p, 128⟩ r

/-- The cipher of the direction `d`. -/
def dirCipher : Dir → Spec.Sm4.Schedule → Spec.Cbc.Cipher
  | .encrypt => Spec.Sm4.cipher
  | .decrypt => Spec.Sm4.invCipher

theorem dirCipher_bytes (d : Dir) (k : Spec.Sm4.Schedule) (m : Mem) (p : Addr) :
    dirCipher d k (bytesAt m p 16) = (Proof.Sm4.blockFn k (specDirPPC64LE d) (Spec.Sm4.blockAt m p)).toList := by
  cases d
  · rw [dirCipher, Spec.Sm4.cipher, Proof.Sm4.bytesAt_eq_blockAt, Proof.Sm4.ofFn_toList]; rfl
  · rw [dirCipher, Spec.Sm4.invCipher, Proof.Sm4.bytesAt_eq_blockAt, Proof.Sm4.ofFn_toList]; rfl

theorem core_slots (d : Dir) : (dirCore d).slots = slots := rfl
theorem core_total (d : Dir) : (dirCore d).total = slots + 6 := rfl

/-- A byte outside the regions of a frame keeps its value. -/
theorem byte_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 1⟩ r) : m' a = m a :=
  hf a fun r hr hc => hd r hr a (Region.contains_self _ _) hc

/-- The table survives what a mode writes: outside the core's slots or within its buffer. -/
theorem holds_frame {d : Dir} {m m' : Mem} {B : Addr} {k : Spec.Sm4.Schedule} {sd : Spec.Sm4.Direction}
    {rs : List Region} (h : Proof.Sm4.Prepared.Holds layout m B k sd) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint (coreRegion (dirCore d) B) r ∨ Region.Sub r (blkRegion (dirCore d) B)) :
    Proof.Sm4.Prepared.Holds layout m' B k sd := fun r hr i hi => by
  obtain ⟨h1, h2⟩ := table_off hr hi
  rw [byte_frame hf fun q hq => ?_]
  · exact h r hr i hi
  rcases hd q hq with hq' | hq'
  · exact hq'.sub_left (VG.Offset.sub_base B (by rw [core_slots]; exact h1))
  · refine Region.Disjoint.sub_right ?_ hq'
    show Region.Disjoint ⟨B + BitVec.ofNat 64 (r.1 + i), 1⟩ ⟨B + BitVec.ofNat 64 (8 * tailSlot), 4 * 4 * 16⟩
    exact VG.Offset.disjoint B (by rw [tailSlot_eq] at h2 ⊢; omega_using [h2]) (by rw [slots_eq] at h1; omega_using [h1])
      (by rw [tailSlot_eq]; omega_using [])

theorem keyArgs_congr {s s' : State} {rs : List Region} {k : Spec.Sm4.Schedule} (h : KeyArgs s rs k)
    (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd) (_ : s'.wr = s.wr) (hf : Frame rs s.mem s'.mem) :
    KeyArgs s' rs k := by
  obtain ⟨p, hp, hk, hin, hfit, hdis⟩ := h
  refine ⟨p, by rw [e, hp], ?_, by rw [hrd]; exact hin, hfit, hdis⟩
  rw [hk]
  exact (Proof.Sm4.scheduleAt_congr fun i hi =>
    hf.bytes (R := ⟨p, 128⟩) hdis (by show 128 ≤ 2 ^ 64; omega_using []) hi).symm

/-! ## Around the calls -/

/-- The functions' slots, the core's, as the calls' working space. -/
theorem ws_covers {s : State} {B : Addr} {d : Dir} (hs : ScrIn s B (dirCore d).total) :
    Covers [⟨B, 8 * slots⟩] s.wr := Covers.of_sub fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, hs.wr, 0, by rw [BitVec.add_zero], by
    show 0 + 8 * slots ≤ 8 * (slots + 6)
    omega_using []⟩

/-- What the modes keep, kept through a head that writes `r4`, `r6` and `r7`
(and `r3`, restored), a call that preserves the callee-saved registers, and
`r3` restored. -/
theorem kept_of {s s₁ s₂ s₃ : State} (h₁ : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r6 → r ≠ .r7 → s₁.gpr r = s.gpr r)
    (hp : ∀ r ∈ preserved, s₂.gpr r = s₁.gpr r) (h3 : s₃.gpr .r3 = s.gpr .r3)
    (ho : ∀ r, r ≠ .r3 → s₃.gpr r = s₂.gpr r) :
    ∀ r ∈ kept, s₃.gpr r = s.gpr r := by
  intro r hr
  by_cases e3 : r = .r3
  · subst e3; exact h3
  have hp' : r ∈ preserved := by
    simp only [kept, List.mem_cons] at hr
    rcases hr with rfl | h
    · exact absurd rfl e3
    · exact h
  have hne : ∀ r ∈ preserved, r ≠ .r4 ∧ r ≠ .r6 ∧ r ≠ .r7 := by decide
  rw [ho r e3, hp r hp', h₁ r e3 (hne r hp').1 (hne r hp').2.1 (hne r hp').2.2]

theorem prepare_wp (d : Dir) {s : State} {B : Addr} {rs : List Region} {k : Spec.Sm4.Schedule} (hB : s.gpr sb = B)
    (hs : ScrIn s B (dirCore d).total) (hR : (⟨B, 8 * (dirCore d).total⟩ : Region) ∈ rs) (hk : KeyArgs s rs k) :
    WP isa (dirCore d).prepare s fun s' => Proof.Sm4.Prepared.Holds layout s'.mem B k (specDirPPC64LE d) ∧
      s'.gpr sb = B ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Frame [coreRegion (dirCore d) B] s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨p, hp, rfl, hin, hfit, hdis⟩ := hk
  have hfB : B.toNat + 8 * (dirCore d).total ≤ 2 ^ 64 := hs.fit
  have hsep : Region.Disjoint ⟨p, 128⟩ ⟨B, 8 * slots⟩ :=
    (hdis _ hR).sub_right (Region.sub_prefix (by have := core_total d; omega_using [this]))
  show WP isa (prepareCall d) s _
  refine WP.seq (wp_mr fun s₁ u₁ => wp_li (by cases d <;> decide) fun s₂ u₂ =>
    wp_li slots_lt fun s₃ u₃ => wp_nil ?_)
  have g₃ : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r6 → r ≠ .r7 → s₃.gpr r = s.gpr r := fun r _ h4 h6 h7 => by
    rw [u₃.other r h6, u₂.other r h4, u₁.other r h7]
  have r3₃ : s₃.gpr .r3 = p := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hp]
  have r4₃ : s₃.gpr .r4 = BitVec.ofNat 64 (dirBit d) := by rw [u₃.other _ (by decide), u₂.gpr]
  have r5₃ : s₃.gpr .r5 = B := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]; exact hB
  have r6₃ : s₃.gpr .r6 = BitVec.ofNat 64 slots := u₃.gpr
  have r7₃ : s₃.gpr .r7 = p := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hp]
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have rd₃ : s₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  have wr₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  have c3 : (s₃.callEntry.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).gpr .r3 = p := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r3₃]
  have c4 : (s₃.callEntry.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).gpr .r4 = BitVec.ofNat 64 (dirBit d) := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r4₃]
  have c5 : (s₃.callEntry.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).gpr .r5 = B := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r5₃]
  have c6 : ((s₃.callEntry.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).gpr .r6).toNat = slots := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r6₃, toNat_slots]
  have hm₀ : (s₃.callEntry.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).mem = s.mem := by
    rw [State.withRegions_mem, State.callEntry_mem, m₃]
  have cov : Covers [⟨B, 8 * slots⟩] s₃.wr := by rw [wr₃]; exact ws_covers hs
  refine WP.seq (WP.call (k := prepPPC64LE) prep_correct (rd := [⟨p, 128⟩]) (wr := [⟨B, 8 * slots⟩]) ?_
    (Covers.append_left (Covers.left (Covers.of_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [rd₃]; exact hin)) (Covers.right cov))
    cov (fun s' hrd hwr _ hf hpres hnw hpost => ?_) (by lit_decide))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [State.withRegions_rd, c3]
    · rw [State.withRegions_wr, c5, c6, Nat.mul_comm]
    · rw [c3, c5, c6, Nat.mul_comm]; exact hsep
    · rw [c3]; exact hfit
    · rw [c5, c6]; have := core_total d; omega_using [hfB, this]
    · rw [c4]; cases d <;> decide
    · rw [c6, size_eq]
  · obtain ⟨hH, -⟩ := hpost
    have hm : (s'.withRegions [⟨p, 128⟩] [⟨B, 8 * slots⟩]).mem = s'.mem := rfl
    change Proof.Sm4.Prepared.Holds layout _ _ _ _ at hH
    rw [hm, hm₀, c3, c4, c5, directionOf_dirBit] at hH
    have r5' : s'.gpr .r5 = B := by
      rw [hnw .r5 (by decide) fun i hi => (prep_keeps i hi).1, r5₃]
    have r7' : s'.gpr .r7 = p := by
      rw [hnw .r7 (by decide) fun i hi => (prep_keeps i hi).2, r7₃]
    refine wp_mr fun s₄ u₄ => wp_nil ⟨by rw [u₄.mem]; exact hH, by rw [u₄.other _ (by decide)]; exact r5',
      kept_of g₃ hpres (by rw [u₄.gpr, r7', hp]) fun r h => u₄.other r h,
      by rw [u₄.mem, ← m₃]; exact hf, by rw [u₄.rd, hrd, rd₃], by rw [u₄.wr, hwr, wr₃]⟩

theorem crypt_wp (d : Dir) {s : State} {B : Addr} {k : Spec.Sm4.Schedule} (hB : s.gpr sb = B)
    (hs : ScrIn s B (dirCore d).total) (hr : Proof.Sm4.Prepared.Holds layout s.mem B k (specDirPPC64LE d)) :
    WP isa (dirCore d).crypt s fun s' => s'.gpr sb = B ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Proof.Sm4.Prepared.Holds layout s'.mem B k (specDirPPC64LE d) ∧
      Frame [coreRegion (dirCore d) B] s.mem s'.mem ∧
      (∀ j < (dirCore d).G, bytesAt s'.mem (blkAddr (dirCore d) B j) (4 * (dirCore d).bw) =
        dirCipher d k (bytesAt s.mem (blkAddr (dirCore d) B j) (4 * (dirCore d).bw))) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hfB : B.toNat + 8 * (dirCore d).total ≤ 2 ^ 64 := hs.fit
  show WP isa cryptCall s _
  refine WP.seq (wp_mr fun s₁ u₁ => wp_mr fun s₂ u₂ => wp_li slots_lt fun s₃ u₃ => wp_nil ?_)
  have g₃ : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r6 → r ≠ .r7 → s₃.gpr r = s.gpr r := fun r h3 h4 _ h7 => by
    rw [u₃.other r h4, u₂.other r h3, u₁.other r h7]
  have r3₃ : s₃.gpr .r3 = B := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]; exact hB
  have r4₃ : s₃.gpr .r4 = BitVec.ofNat 64 slots := u₃.gpr
  have r5₃ : s₃.gpr .r5 = B := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]; exact hB
  have r7₃ : s₃.gpr .r7 = s.gpr .r3 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have rd₃ : s₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  have wr₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  have c3 : (s₃.callEntry.withRegions [] [⟨B, 8 * slots⟩]).gpr .r3 = B := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r3₃]
  have c4 : ((s₃.callEntry.withRegions [] [⟨B, 8 * slots⟩]).gpr .r4).toNat = slots := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r4₃, toNat_slots]
  have hm₀ : (s₃.callEntry.withRegions [] [⟨B, 8 * slots⟩]).mem = s.mem := by
    rw [State.withRegions_mem, State.callEntry_mem, m₃]
  have cov : Covers [⟨B, 8 * slots⟩] s₃.wr := by rw [wr₃]; exact ws_covers hs
  refine WP.seq (WP.call (k := cryptPPC64LE) crypt_correct (rd := []) (wr := [⟨B, 8 * slots⟩]) ?_
    (Covers.append_left Covers.nil (Covers.right cov)) cov (fun s' hrd hwr _ hf hpres hnw hpost => ?_)
    (by lit_decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [State.withRegions_wr, c3, c4, Nat.mul_comm]
    · rw [c3, c4]; have := core_total d; omega_using [hfB, this]
    · rw [c4, size_eq]
    · rw [c3, hm₀]; exact ⟨k, specDirPPC64LE d, hr⟩
  · obtain ⟨hE, hK⟩ := hpost
    have hm : (s'.withRegions [] [⟨B, 8 * slots⟩]).mem = s'.mem := rfl
    rw [hm, hm₀, c3] at hE
    rw [hm, hm₀, c3, c4] at hK
    have hE' := hE k (specDirPPC64LE d) hr
    have r5' : s'.gpr .r5 = B := by
      rw [hnw .r5 (by decide) fun i hi => (crypt_keeps i hi).1, r5₃]
    have r7' : s'.gpr .r7 = s.gpr .r3 := by
      rw [hnw .r7 (by decide) fun i hi => (crypt_keeps i hi).2, r7₃]
    refine wp_mr fun s₄ u₄ => wp_nil ⟨by rw [u₄.other _ (by decide)]; exact r5',
      kept_of g₃ hpres (by rw [u₄.gpr, r7']) fun r h => u₄.other r h,
      by rw [u₄.mem]; exact holds_of_keeps hr hK, by rw [u₄.mem, ← m₃]; exact hf, fun j hj => ?_,
      by rw [u₄.rd, hrd, rd₃], by rw [u₄.wr, hwr, wr₃]⟩
    have hj16 : j < 16 := hj
    have ha : blkAddr (dirCore d) B j = B + BitVec.ofNat 64 layout.buf + BitVec.ofNat 64 (16 * j) := rfl
    show bytesAt s₄.mem (blkAddr (dirCore d) B j) 16 = dirCipher d k (bytesAt s.mem (blkAddr (dirCore d) B j) 16)
    rw [dirCipher_bytes, Proof.Sm4.bytesAt_eq_blockAt, u₄.mem, ha, blockAt_of_ecb hE' hj16]

/-- SM4's core for the direction `d` meets what the modes need. -/
def dirCoreSpec (d : Dir) : CoreSpec (dirCore d) where
  Key := Spec.Sm4.Schedule
  cipher := dirCipher d
  KeyArgs := KeyArgs
  Ready s B _ k := Proof.Sm4.Prepared.Holds layout s.mem B k (specDirPPC64LE d)
  cipher_len _ _ := by
    show _ = 16
    cases d <;> simp [dirCipher, Spec.Sm4.cipher, Spec.Sm4.invCipher]
  layout := ⟨by cases d <;> decide, .inr rfl, by cases d <;> decide, by cases d <;> decide,
    by cases d <;> decide⟩
  keyArgs_congr h e hrd hwr _ hf := keyArgs_congr h e.r3 hrd hwr hf
  ready_frame h _ _ _ _ hf _ hd := holds_frame h hf hd
  prepare_wp hB hs hR hk := prepare_wp d hB hs hR hk
  crypt_wp hB hs hR := crypt_wp d hB hs hR

end VG.Proof.Sm4.PPC64LE

end

end

/-!
# The single-block SM4 core on PPC64LE

`coreSpec`: the single-block core (`Impl.Sm4.PPC64LE.Serial.core`) meets
what the modes need of a core (`Proof.Modes.PPC64LE.CoreSpec`), with the
key the schedule at `r3`, read in place (`KeyArgs`, apart from the core's
slots and the mode's regions), and its cipher `Spec.Sm4.cipher`.

* `round_run` and `rounds_run`: a round, its key read at `r3` (`kaddr`), and
  four of them, in every block of group 0 (`Inv`).
* `body_wp`: the tables and the block's words, copied to all four blocks of
  the group, the 32 rounds, and the block back enciphers the block of the
  buffer.
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE.Serial

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.PPC64LE.Bytes
open VG.Impl.Sm4.PPC64LE.Serial
open VG.Impl.Sm4.PPC64LE (Dir)

/-! ## A round -/

open VG.Impl.Modes.PPC64LE (sb mov)
open VG.Impl.Sm4.PPC64LE (tailSlot slots tableSym tableAddr loadTables setRots rounds1)
open VG.Proof.Sm4.PPC64LE
open VG.Proof.Modes.PPC64LE (ScrIn coreRegion blkRegion blkAddr Layout CoreSpec kept KeptBut)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Sm4 (sround quads)

/-- The registers `body` writes. -/
def bodyGs : List Reg := [.r0, .r3, .r10, .r11]
def bodyXs : List VSR := consts ++ bch ++ xs 1

/-- The round key round `i` uses in the direction `dir`. -/
def rkIdx : Dir → Nat → Nat
  | .encrypt, i => i
  | .decrypt, i => 31 - i

theorem keyIdx_lt (dir : Dir) {i : Nat} (hi : i < 32) : rkIdx dir i < 32 := by
  cases dir <;> simp only [rkIdx] <;> omega_using [hi]

/-- The first `n` rounds, in place. -/
def steps (K : Nat → BitVec 32) (n : Nat) (x : Nat → BitVec 32) : Nat → BitVec 32 :=
  (List.range n).foldl (fun z i => sround .enc (K i) (i % 4) z) x

theorem steps_succ (K : Nat → BitVec 32) (n : Nat) (x : Nat → BitVec 32) :
    steps K (n + 1) x = sround .enc (K n) (n % 4) (steps K n x) := by
  simp only [steps, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem steps_quads (K : Nat → BitVec 32) (x : Nat → BitVec 32) (n : Nat) :
    steps K (4 * n) x = quads .enc K n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega_using [], steps_succ, steps_succ, steps_succ, steps_succ, ih,
      show (4 * n) % 4 = 0 by omega_using [], show (4 * n + 1) % 4 = 1 by omega_using [],
      show (4 * n + 1 + 1) % 4 = 2 by omega_using [], show (4 * n + 1 + 1 + 1) % 4 = 3 by omega_using []]
    rfl

/-- The address of round `i`'s key: from `p`, by strides of `q`. -/
def kaddr (p q : Addr) (i : Nat) : Addr := p + BitVec.ofNat 64 i * q

theorem kaddr_zero (p q : Addr) : kaddr p q 0 = p := by
  rw [kaddr, show BitVec.ofNat 64 0 * q = 0 from BitVec.zero_mul]
  exact BitVec.add_zero p

theorem kaddr_succ (p q : Addr) (i : Nat) : kaddr p q (i + 1) = kaddr p q i + q := by
  simp only [kaddr, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  congr 2
  exact BitVec.one_mul q

/-- After `n` rounds from `s`, with keys `K` from `a` by strides of `q`, on
the words `x`; `c` is in the loop's counter. -/
structure Inv (s : State) (a q : Addr) (K x : Nat → BitVec 32) (c : BitVec 64) (n : Nat) (t : State) : Prop where
  same : Same bodyGs bodyXs s t
  mem : t.mem = s.mem
  regs : Regs .enc t.readX
  ctls : Ctls t.readX
  r3 : t.gpr .r3 = kaddr a q n
  r11 : t.gpr .r11 = c
  lanes : ∀ e < 4, ∀ w < 4, lane t.readX 0 e w = steps K n x w

theorem vword_mtvsrd (x : BitVec 32) (u : BitVec 64) : vword (x.setWidth 64 ++ u) 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append,
    show ¬32 * (3 - 1) + i < 64 by omega, ite_false, BitVec.getLsbD_setWidth,
    show 32 * (3 - 1) + i - 64 = i by omega, show i < 64 by omega]

theorem round_run {s : State} {a q : Addr} {K x : Nat → BitVec 32} {c : BitVec 64} {n i : Nat} {t : State}
    (h : Inv s a q K x c n t) (hq : s.gpr .r9 = q) (hi : i % 4 = n % 4) (hr : InRegions (s.rd ++ s.wr) (kaddr a q n) 4)
    (hK : s.mem.readW (kaddr a q n) 32 = K n) :
    ∃ u, runBlock isa (round i) t = some u ∧ Inv s a q K x c (n + 1) u := by
  have z : t.gpr .r3 + BitVec.ofNat 64 0 = kaddr a q n := by rw [h.r3]; exact BitVec.add_zero _
  have e1 := exec_load_w (s := t) (t := .r10) (n := .r3) (off := 0) (by decide) (by decide)
    (by rw [z, h.same.rd, h.same.wr]; exact hr)
  rw [z, h.mem, hK] at e1
  let b := t.write .r10 ((K n).setWidth 64)
  let d := b.write .r3 (b.gpr .r3 + b.gpr .r9)
  let v := d.gpr .r10 ++ d.undef (d.unknowns 0) (d.gpr .r10) (d.vpr .v17)
  let e : State := { d.writeV .v17 v with unknowns := fun i => d.unknowns (i + 1) }
  let f := e.writeX (.v .v17) (splatV (e.readX (.v .v17)) 1)
  have se : Same [.r3, .r10] [.v .v17] t e := by
    refine ⟨fun r hr => ?_, fun y hy => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (gpr_write_of_ne b _ hr.1).trans (gpr_write_of_ne t _ hr.2)
    · have := (Same.writeX d (.v .v17) v).vec y hy
      exact (by cases y <;> rfl : _ = (d.writeX (.v .v17) v).readX y).trans
        (this.trans ((readX_write b _ _ y).trans (readX_write t _ _ y)))
  have sf : Same [.r3, .r10] [.v .v17] t f := se.trans ((Same.writeX e _ _).imp nil_sub fun _ h => h)
  have fx : ∀ y, y ≠ .v .v17 → f.readX y = t.readX y := fun y hy => sf.vec y (by simpa using hy)
  have fk : ∀ l < 4, vword (f.readX (.v .v17)) l = K n := fun l hl => by
    rw [readX_writeX_self]
    refine (vword_ofVWords _ hl).trans ?_
    rw [show e.readX (.v .v17) = v from readX_writeX_self d (.v .v17) v, show v = _ ++ _ from rfl,
      gpr_write_of_ne b (r := .r3) (r' := .r10) _ (by decide), gpr_write_self, vword_mtvsrd]
  have nc : ∀ y ∈ consts, y ≠ .v .v17 := fun y hy h => by subst h; exact absurd hy (by decide)
  obtain ⟨u, eu, su, mu, lu⟩ := (rounds1_run (h.regs.congr fun y hy => fx y (nc y hy)) i 1 (by decide)).same
  have ux : ∀ y ∈ consts, u.readX y = t.readX y := fun y hy =>
    (su.vec y ((show ∀ y ∈ consts, y ∉ xs 1 ++ tmps by decide) y hy)).trans (fx y (nc y hy))
  refine ⟨u, ?_, h.same.trans ((sf.imp (by decide) (by decide)).trans (su.imp nil_sub (by decide))), mu.trans h.mem,
    h.regs.congr ux, h.ctls.congr fun y hy => ux y (ctlRegs_consts y hy), ?_, ?_, fun l hl w hw => ?_⟩
  · refine run_append ?_ eu
    rw [runBlock_cons, e1, runStep_some, runBlock_cons, exec_add, runStep_some, runBlock_cons, exec_mtvsrd, runStep_some,
      runBlock_cons, exec_splat (by decide), runStep_some, runBlock_nil]
  · rw [su.gpr _ List.not_mem_nil, congrFun (OnlyX.writeX e _ _).gpr _]
    show (b.write .r3 (b.gpr .r3 + b.gpr .r9)).gpr .r3 = _
    rw [gpr_write_self, gpr_write_of_ne t (r := .r10) (r' := .r3) _ (by decide),
      gpr_write_of_ne t (r := .r10) (r' := .r9) _ (by decide), h.r3, h.same.gpr _ (by decide), hq,
      kaddr_succ]
  · rw [su.gpr _ List.not_mem_nil, sf.gpr _ (by decide), h.r11]
  · rw [lu 0 (by decide) l hl w hw, fk l hl, steps_succ, hi]
    refine sround_congr _ _ (Nat.mod_lt _ (by decide)) (fun w hw => ?_) w hw
    rw [lane, fx _ (xr_tmps _ (by omega)).2.2.2]
    exact h.lanes l hl w hw

theorem rounds_run {s : State} {a q : Addr} {K x : Nat → BitVec 32} {c : BitVec 64} {m : Nat} {t : State} (hm : m < 8)
    (h : Inv s a q K x c (4 * m) t) (hq : s.gpr .r9 = q) (hr : ∀ i < 32, InRegions (s.rd ++ s.wr) (kaddr a q i) 4)
    (hK : ∀ i < 32, s.mem.readW (kaddr a q i) 32 = K i) :
    ∃ u, runBlock isa rounds t = some u ∧ Inv s a q K x (c - BitVec.ofNat 64 1) (4 * (m + 1)) u := by
  have go : ∀ n ≤ 4, ∃ u, runBlock isa ((List.range n).flatMap round) t = some u ∧ Inv s a q K x c (4 * m + n) u := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨t, rfl, h⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, eu, hu⟩ := ih (by omega)
      obtain ⟨v, ev, hv⟩ := round_run (i := n) hu hq (by omega) (hr _ (by omega)) (hK _ (by omega))
      refine ⟨v, ?_, hv⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append eu ev
  obtain ⟨u, eu, hu⟩ := go 4 (by decide)
  have ux := readX_write u .r11 (u.gpr .r11 - BitVec.ofNat 64 1)
  refine ⟨u.write .r11 (u.gpr .r11 - BitVec.ofNat 64 1), run_append eu ?_,
    hu.same.trans ((Same.write u _ _).imp (by decide) nil_sub), hu.mem, hu.regs.congr fun y _ => ux y,
    hu.ctls.congr fun y _ => ux y, (gpr_write_of_ne u _ (by decide)).trans hu.r3, ?_, fun e he w hw => ?_⟩
  · rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  · rw [gpr_write_self, hu.r11]
  · rw [lane, ux]; exact hu.lanes e he w hw

/-! ## The key, in place -/

/-- The key is ready: the schedule at `r3`, apart from the core's slots and
the regions `ws`. -/
def Ready (s : State) (B : Addr) (ws : List Region) (k : Spec.Sm4.Schedule) : Prop :=
  Proof.Sm4.PPC64LE.KeyArgs s (⟨B, 8 * slots⟩ :: ws) k

/-- The schedule survives a frame within its regions. -/
theorem keyArgs_frame {s s' : State} {rs rs' : List Region} {k : Spec.Sm4.Schedule}
    (h : Proof.Sm4.PPC64LE.KeyArgs s rs k) (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd)
    (hf : Frame rs' s.mem s'.mem) (hs : ∀ r ∈ rs', ∃ r' ∈ rs, Region.Sub r r') :
    Proof.Sm4.PPC64LE.KeyArgs s' rs k := by
  obtain ⟨p, hp, hk, hin, hfit, hdis⟩ := h
  refine ⟨p, by rw [e, hp], ?_, by rw [hrd]; exact hin, hfit, hdis⟩
  rw [hk]
  refine (Proof.Sm4.scheduleAt_congr fun i hi => hf.bytes (R := ⟨p, 128⟩) (fun r hr => ?_)
    (by show 128 ≤ 2 ^ 64; omega_using []) hi).symm
  obtain ⟨r', hr', hsub⟩ := hs r hr
  exact (hdis r' hr').sub_right hsub

theorem kept_ne : ∀ r ∈ kept, r ≠ .r3 → r ∉ bodyGs := by decide

/-! ## The block -/

theorem invCipher_bytes (k : Spec.Sm4.Schedule) (m : Mem) (p : Addr) :
    Spec.Sm4.invCipher k (bytesAt m p 16) =
      (Proof.Sm4.outBlock (Proof.Sm4.quads .enc (fun i => k.getD (31 - i) 0) 8
        (Proof.Sm4.ofBlock (Spec.Sm4.blockAt m p)))).toList := by
  rw [Spec.Sm4.invCipher, Proof.Sm4.bytesAt_eq_blockAt, Proof.Sm4.ofFn_toList, Spec.Sm4.decryptBlock,
    Proof.Sm4.crypt_eq]

theorem dirCipher_bytes (dir : Dir) (k : Spec.Sm4.Schedule) (m : Mem) (p : Addr) :
    Proof.Sm4.PPC64LE.dirCipher dir k (bytesAt m p 16) =
      (Proof.Sm4.outBlock (Proof.Sm4.quads .enc (fun i => k.getD (rkIdx dir i) 0) 8
        (Proof.Sm4.ofBlock (Spec.Sm4.blockAt m p)))).toList := by
  cases dir
  · exact Proof.Sm4.cipher_bytes k m p
  · exact invCipher_bytes k m p

/-! ## The walk over the round keys -/

/-- Where the rounds start reading the schedule at `p` in the direction
`dir`: its first round key to encrypt, its last to decrypt. -/
def keyFirst (p : Addr) : Dir → Addr
  | .encrypt => p
  | .decrypt => p + BitVec.ofNat 64 124

/-- The stride between the round keys in the direction `dir`: 4, or -4 as
`lis` and `ori` make it. -/
def keyStep : Dir → BitVec 64
  | .encrypt => BitVec.ofNat 64 4
  | .decrypt => ((0xffff : BitVec 16) ++ (0 : BitVec 16)).signExtend 64 ||| (0xfffc : BitVec 16).setWidth 64

theorem keyStep_at : ∀ i < 32,
    BitVec.ofNat 64 124 + BitVec.ofNat 64 i * keyStep .decrypt = BitVec.ofNat 64 (4 * (31 - i)) ∧
    BitVec.ofNat 64 i * keyStep .encrypt = BitVec.ofNat 64 (4 * i) := by decide

theorem kaddr_key (dir : Dir) (p : Addr) {i : Nat} (hi : i < 32) :
    kaddr (keyFirst p dir) (keyStep dir) i = p + BitVec.ofNat 64 (4 * rkIdx dir i) := by
  cases dir
  · rw [kaddr, keyFirst, (keyStep_at i hi).2]; rfl
  · rw [kaddr, keyFirst, BitVec.add_assoc, (keyStep_at i hi).1]; rfl

/-- The rewind: 32 strides back. -/
theorem kaddr_rewind (p q : Addr) : kaddr p q 32 - q <<< 5 = p := by
  rw [kaddr, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm q, show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 by decide,
    BitVec.add_sub_cancel]

/-- The schedule at `p` holds the key `k`, readable. -/
def KeyAt (s : State) (p : Addr) (k : Spec.Sm4.Schedule) : Prop :=
  k = Spec.Sm4.scheduleAt s.mem p ∧ (⟨p, 128⟩ : Region) ∈ s.rd ∧ p.toNat + 128 ≤ 2 ^ 64

/-- A call of code that keeps the link register. -/
theorem WP.callOf {name : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun s₂ => s₂.lr = s.callEntry.lr ∧ Q s₂) : WP isa (.call name c) s Q := by
  obtain ⟨t, s₂, he, hlr, hq⟩ := h
  refine ⟨_, _, Exec.call (call_callEntry s) he ?_, hq⟩
  simp only [isa, ret]
  exact ite_eq_left_of_eq_true _ _ (eq_true hlr)

/-- The core's code, from any state. -/
theorem body_wp (dir : Dir) {s : State} {B p : Addr} {k : Spec.Sm4.Schedule} (hB : s.gpr sb = B)
    (hs : ScrIn s B (core dir).total) (hk : KeyAt s p k) (h3 : s.gpr .r3 = keyFirst p dir)
    (h9 : s.gpr .r9 = keyStep dir) :
    WP isa body s fun t => t.lr = s.lr ∧ t.gpr sb = B ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧
      Frame [coreRegion (core dir) B] s.mem t.mem ∧
      (∀ j < (core dir).G, bytesAt t.mem (blkAddr (core dir) B j) (4 * (core dir).bw) =
        Proof.Sm4.PPC64LE.dirCipher dir k (bytesAt s.mem (blkAddr (core dir) B j) (4 * (core dir).bw))) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have hwr : (⟨B, 8 * (slots + 6)⟩ : Region) ∈ s.wr := hs.wr
  obtain ⟨hsched, hin, hfit⟩ := hk
  let A := B + BitVec.ofNat 64 (8 * tailSlot)
  have hA : Region.Contains ⟨B, 8 * (slots + 6)⟩ A 16 := VG.Offset.contains_base B
    (by rw [tailSlot_eq, slots_eq]; decide) (by rw [tailSlot_eq]; decide)
  let K : Nat → BitVec 32 := fun i => k.getD (rkIdx dir i) 0
  let x := Proof.Sm4.ofBlock (Spec.Sm4.blockAt s.mem A)
  have hr : ∀ i < 32, InRegions (s.rd ++ s.wr) (kaddr (keyFirst p dir) (keyStep dir) i) 4 := fun i hi => by
    rw [kaddr_key dir p hi]
    have hki := keyIdx_lt dir hi
    exact ⟨_, List.mem_append_left _ hin, VG.Offset.contains_base p (by omega_using [hki]) (by omega_using [hki])⟩
  have hK : ∀ i < 32, s.mem.readW (kaddr (keyFirst p dir) (keyStep dir) i) 32 = K i := fun i hi => by
    rw [kaddr_key dir p hi]; show _ = k.getD _ 0; rw [hsched, schedule_readW _ _ _ (keyIdx_lt dir hi)]
  obtain ⟨a, ea, sa, ma, a10⟩ := tableAddr_run s
  obtain ⟨b, eb, sb', mb, rb, cb⟩ := setup_run .enc a a10
  have bb : b.gpr sb = B := by rw [sb'.gpr _ (by decide), sa.gpr _ (by decide), hB]
  obtain ⟨c, ec, sc, mc, lc⟩ := loadGroup_run (base := sb) (by decide) (fun _ => 8 * tailSlot) (j := 0) (by decide) b cb
    (fun _ _ => by rw [tailSlot_eq]; decide) (fun _ _ => by
      rw [bb, sb'.rd, sb'.wr, sa.rd, sa.wr]; exact ⟨_, List.mem_append_right _ hwr, hA⟩)
  have sac : Same bodyGs bodyXs s c := (sa.imp (by decide) nil_sub).trans ((sb'.imp (by decide) (by decide)).trans
    (sc.imp (by decide) (by decide)))
  have xc : ∀ y ∈ consts, c.readX y = b.readX y := fun y hy =>
    sc.vec y ((show ∀ y ∈ consts, y ∉ gregs 0 ++ bch by decide) y hy)
  let d := c.write .r11 (BitVec.ofNat 64 8)
  have dx := readX_write c .r11 (BitVec.ofNat 64 8)
  have hd : Inv s (keyFirst p dir) (keyStep dir) K x (BitVec.ofNat 64 (8 - 0)) (4 * 0) d := by
    refine ⟨sac.trans ((Same.write c _ _).imp (by decide) nil_sub), mc.trans (mb.trans ma),
      rb.congr fun y hy => (dx y).trans (xc y hy), cb.congr fun y hy => (dx y).trans (xc y (ctlRegs_consts y hy)), ?_, gpr_write_self c _ _,
      fun e he w hw => ?_⟩
    · rw [gpr_write_of_ne c _ (by decide), sc.gpr _ (by decide), sb'.gpr _ (by decide), sa.gpr _ (by decide), h3]
      exact (kaddr_zero _ _).symm
    · rw [lane, dx]
      refine (lc e he w hw).trans ?_
      rw [bb, mb, ma]; rfl
  refine WP.seq (WP.of_runBlock ⟨a, ea, WP.seq (WP.of_runBlock ⟨d, run_append (run_append eb ec) (by
    rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]), WP.seq ?_⟩)⟩)
  refine WP.mono (Q := Inv s (keyFirst p dir) (keyStep dir) K x (BitVec.ofNat 64 (8 - 8)) (4 * 8)) ?_ fun t h => ?_
  · refine WP.loop (M := isa) (fun n t => ∃ m, n = 8 - m ∧ m < 8 ∧
      Inv s (keyFirst p dir) (keyStep dir) K x (BitVec.ofNat 64 (8 - m)) (4 * m) t) (fun n t hs => ?_) 8 d
      ⟨0, rfl, by decide, hd⟩
    obtain ⟨m, rfl, hm, hi⟩ := hs
    obtain ⟨u, eu, hu⟩ := rounds_run hm hi h9 hr hK
    rw [VG.Offset.ofNat_sub_ofNat (by omega), show 8 - m - 1 = 8 - (m + 1) by omega] at hu
    refine WP.of_runBlock ⟨u, eu, ?_⟩
    have ev : isa.eval (.nonzero .d .r11) u = some !(BitVec.ofNat 64 (8 - (m + 1)) == 0) := by rw [eval_nonzero_beq, hu.r11]
    by_cases h8 : m + 1 = 8
    · rw [h8] at ev hu; exact .inl ⟨ev, hu⟩
    · refine .inr ⟨ev.trans ?_, 8 - (m + 1), by omega, m + 1, rfl, by omega, hu⟩
      have : BitVec.ofNat 64 (8 - (m + 1)) ≠ 0 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this; omega
      rw [beq_eq_false_iff_ne.mpr this]; rfl
  · let u := t.write .r10 (t.gpr .r9 <<< 5)
    let v := u.write .r3 (u.gpr .r3 - u.gpr .r10)
    have vx : ∀ y, v.readX y = t.readX y := fun y => (readX_write u _ _ y).trans (readX_write t _ _ y)
    have cv : Ctls v.readX := h.ctls.congr fun y _ => vx y
    obtain ⟨w, ew, sw, mw, tw⟩ := (turnGroup_run cv (j := 0) (by decide) (w := (3 - ·)) (fun _ _ => by omega)).same
    have cw : Ctls w.readX := cv.congr fun y hy => sw.vec y ((show ∀ y ∈ ctlRegs, y ∉ bch by decide) y hy)
    have wg : ∀ r, r ≠ .r3 → r ∉ bodyGs → w.gpr r = s.gpr r := fun r hr hb => by
      rw [sw.gpr _ List.not_mem_nil, gpr_write_of_ne u _ hr, gpr_write_of_ne t _ fun e => hb (by rw [e]; decide), h.same.gpr r hb]
    have wb : w.gpr sb = B := (wg _ (by decide) (by decide)).trans hB
    obtain ⟨y, ey, sy, fy, by'⟩ := storeBlock_run (base := sb) (by decide) (off := 8 * tailSlot) (k := 0) (by decide) cw tw
      (by rw [tailSlot_eq]; decide) (by
        rw [wb, sw.wr]; show InRegions t.wr _ _; rw [h.same.wr]; exact ⟨_, hwr, hA⟩)
    have w3 : w.gpr .r3 = s.gpr .r3 := by
      rw [sw.gpr _ List.not_mem_nil, gpr_write_self, gpr_write_of_ne t _ (by decide), gpr_write_self, h.r3,
        h.same.gpr _ (by decide), h9, h3]
      exact kaddr_rewind _ _
    have wm : w.mem = s.mem := mw.trans h.mem
    rw [wb, wm] at fy
    refine WP.of_runBlock ⟨y, run_append (run_append (by
        rw [runBlock_cons, exec_lsl (by decide), runStep_some, runBlock_cons, exec_sub, runStep_some, runBlock_nil]) ew) ey,
      sy.lr.trans (sw.lr.trans h.same.lr), (sy.gpr _ (by decide)).trans wb, fun r hr => ?_, fy.sub fun r hr => ?_,
      fun j hj => ?_, sy.rd.trans (sw.rd.trans h.same.rd), sy.wr.trans (sw.wr.trans h.same.wr)⟩
    · have n11 : r ∉ [Reg.r11] := (show ∀ r ∈ kept, r ∉ [Reg.r11] by decide) r hr
      rw [sy.gpr r n11]
      by_cases e3 : r = .r3
      · subst e3; exact w3
      · exact wg r e3 (kept_ne r hr e3)
    · rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_cons_self, VG.Offset.sub_base B (by rw [tailSlot_eq]; show 0 + 16 ≤ 8 * slots; rw [slots_eq]; decide)⟩
    · have hj0 : j = 0 := by have : j < 1 := hj; omega_using [this]
      subst hj0
      have ha : blkAddr (core dir) B 0 = A := by
        show B + BitVec.ofNat 64 (8 * tailSlot) + BitVec.ofNat 64 (4 * 4 * 0) = A
        rw [VG.Offset.add_add, Nat.mul_zero, Nat.add_zero]
      show bytesAt y.mem (blkAddr (core dir) B 0) 16 =
        Proof.Sm4.PPC64LE.dirCipher dir k (bytesAt s.mem (blkAddr (core dir) B 0) 16)
      rw [ha, dirCipher_bytes, Proof.Sm4.bytesAt_eq_blockAt]
      rw [wb] at by'
      refine congrArg Vector.toList (by'.trans (outBlock_congr fun i hi => ?_))
      rw [lane, vx]
      exact (h.lanes 0 (by decide) i hi).trans (by rw [steps_quads])

theorem kept_notLink : ∀ r ∈ kept, r ∉ linkRegs := by decide

/-- The body called from `s'`, set up from `s`, gives what the core
promises from `s` once `r3` is back (`post`). -/
theorem call_wp (dir : Dir) {s s' : State} {B p : Addr} {ws : List Region} {k : Spec.Sm4.Schedule}
    (hB : s.gpr sb = B) (hs : ScrIn s B (core dir).total) (hk : Ready s B ws k) (hp : s.gpr .r3 = p)
    (hkB : KeyAt s p k) (h3 : s'.gpr .r3 = keyFirst p dir) (h9 : s'.gpr .r9 = keyStep dir)
    (hg : ∀ r, r ≠ .r3 → r ≠ .r9 → s'.gpr r = s.gpr r) (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) {post : State → State} (hpost : ∀ t, t.gpr .r3 = keyFirst p dir →
      (post t).gpr .r3 = p ∧ (∀ r, r ≠ .r3 → (post t).gpr r = t.gpr r) ∧ (post t).mem = t.mem ∧
      (post t).rd = t.rd ∧ (post t).wr = t.wr) :
    WP isa (.call "vg_sm4_serial" body) s' fun t => (post t).gpr sb = B ∧
      (∀ r ∈ kept, (post t).gpr r = s.gpr r) ∧ Ready (post t) B ws k ∧
      Frame [coreRegion (core dir) B] s.mem (post t).mem ∧
      (∀ j < (core dir).G, bytesAt (post t).mem (blkAddr (core dir) B j) (4 * (core dir).bw) =
        Proof.Sm4.PPC64LE.dirCipher dir k (bytesAt s.mem (blkAddr (core dir) B j) (4 * (core dir).bw))) ∧
      (post t).rd = s.rd ∧ (post t).wr = s.wr := by
  obtain g : ∀ r, r ∉ linkRegs → s'.callEntry.gpr r = s'.gpr r := fun r h => State.callEntry_gpr s' h
  obtain ⟨hsched, hin, hfit⟩ := hkB
  have hw := body_wp dir (s := s'.callEntry) (p := p) (k := k)
    (by rw [g _ (by decide), hg _ (by decide) (by decide)]; exact hB) ⟨by rw [show s'.callEntry.wr = s'.wr from rfl, hwr]; exact hs.wr, hs.fit⟩
    ⟨by rw [show s'.callEntry.mem = s'.mem from rfl, hm]; exact hsched,
      by rw [show s'.callEntry.rd = s'.rd from rfl, hrd]; exact hin, hfit⟩
    (by rw [g _ (by decide)]; exact h3) (by rw [g _ (by decide)]; exact h9)
  refine WP.callOf (WP.mono hw fun t ⟨tl, tb, tk, tf, to, trd, twr⟩ => ⟨tl, ?_⟩)
  obtain t3 : t.gpr .r3 = keyFirst p dir := by
    rw [tk _ (by decide), g _ (by decide), h3]
  obtain ⟨p3, pg, pm, prd, pwr⟩ := hpost t t3
  obtain keptP : ∀ r ∈ kept, (post t).gpr r = s.gpr r := fun r hr => by
    by_cases e3 : r = .r3
    · subst r; rw [p3, hp]
    · have h9 : r ≠ .r9 := fun e => by subst r; revert hr; decide
      rw [pg r e3, tk r hr, g r (kept_notLink r hr), hg r e3 h9]
  obtain frame : Frame [coreRegion (core dir) B] s.mem (post t).mem := by
    rw [pm, ← hm]; exact tf
  obtain rdE : (post t).rd = s.rd := by rw [prd, trd]; exact hrd
  refine ⟨by rw [pg _ (by decide)]; exact tb, keptP,
    keyArgs_frame hk (keptP .r3 (by decide)) rdE frame
      (fun r hr => ⟨r, by simp only [List.mem_singleton] at hr; subst r; exact List.mem_cons_self, fun _ h => h⟩),
    frame, fun j hj => ?_, rdE, by rw [pwr, twr]; exact hwr⟩
  rw [pm, to j hj, show s'.callEntry.mem = s'.mem from rfl, hm]

theorem crypt_wp (dir : Dir) {s : State} {B : Addr} {ws : List Region} {k : Spec.Sm4.Schedule} (hB : s.gpr sb = B)
    (hs : ScrIn s B (core dir).total) (hk : Ready s B ws k) :
    WP isa (core dir).crypt s fun t => t.gpr sb = B ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Ready t B ws k ∧
      Frame [coreRegion (core dir) B] s.mem t.mem ∧
      (∀ j < (core dir).G, bytesAt t.mem (blkAddr (core dir) B j) (4 * (core dir).bw) =
        Proof.Sm4.PPC64LE.dirCipher dir k (bytesAt s.mem (blkAddr (core dir) B j) (4 * (core dir).bw))) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have hk' := hk
  obtain ⟨p, hp, hsched, hin, hfit, _⟩ := hk'
  obtain hkB : KeyAt s p k := ⟨hsched, hin, hfit⟩
  show WP isa (cryptCall dir) s _
  cases dir
  · let s₁ := s.write .r9 (BitVec.ofNat 64 4)
    refine WP.seq (WP.of_runBlock ⟨s₁, by rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil], ?_⟩)
    exact call_wp .encrypt hB hs hk hp hkB (s' := s₁) (post := id) (by rw [gpr_write_of_ne _ _ (by decide), hp]; rfl)
      (gpr_write_self _ _ _) (fun r _ h9 => gpr_write_of_ne _ _ h9) rfl rfl rfl
      (fun t ht => ⟨ht, fun _ _ => rfl, rfl, rfl, rfl⟩)
  · let s₁ := s.write .r9 (((0xffff : BitVec 16) ++ (0 : BitVec 16)).signExtend 64)
    let s₂ := s₁.write .r9 (s₁.gpr .r9 ||| (0xfffc : BitVec 16).setWidth 64)
    let s₃ := s₂.write .r3 (s₂.gpr .r3 + BitVec.ofNat 64 124)
    refine WP.seq (WP.of_runBlock ⟨s₃, by
      rw [runBlock_cons, exec_lis, runStep_some, runBlock_cons, exec_ori, runStep_some, runBlock_cons,
        exec_addi (by decide) (by decide), runStep_some, runBlock_nil], ?_⟩)
    obtain s₃g : ∀ r, r ≠ .r3 → r ≠ .r9 → s₃.gpr r = s.gpr r := fun r h3 h9 => by
      rw [gpr_write_of_ne _ _ h3, gpr_write_of_ne _ _ h9, gpr_write_of_ne _ _ h9]
    refine WP.seq (WP.mono (call_wp .decrypt hB hs hk hp hkB (s' := s₃)
      (post := fun t => t.write .r3 (t.gpr .r3 - BitVec.ofNat 64 124))
      (by rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), hp]; rfl)
      (by rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_self]; rfl) s₃g rfl rfl rfl
      (fun t ht => ⟨by rw [gpr_write_self, ht, keyFirst, BitVec.add_sub_cancel], fun _ h => gpr_write_of_ne _ _ h,
        rfl, rfl, rfl⟩)) fun t h => WP.of_runBlock ⟨_, by
        rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil], h⟩)

/-! ## The core -/

theorem prepare_wp (dir : Dir) {s : State} {B : Addr} {rs : List Region} {k : Spec.Sm4.Schedule}
    (_hs : ScrIn s B (core dir).total) (hR : (⟨B, 8 * (core dir).total⟩ : Region) ∈ rs)
    (hk : Proof.Sm4.PPC64LE.KeyArgs s rs k) (hB : s.gpr sb = B) :
    WP isa (core dir).prepare s fun s' => Ready s' B rs k ∧ s'.gpr sb = B ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Frame [coreRegion (core dir) B] s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.of_runBlock ⟨s, rfl, ?_, hB, fun _ _ => rfl, Frame.refl _ _, rfl, rfl⟩
  obtain ⟨p, hp, hk', hin, hfit, hdis⟩ := hk
  refine ⟨p, hp, hk', hin, hfit, fun r hr => ?_⟩
  simp only [List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact (hdis _ hR).sub_right (Region.sub_prefix (by show 8 * slots ≤ 8 * (slots + 6); omega_using []))
  · exact hdis r hr

theorem ready_frame (dir : Dir) {s s' : State} {B : Addr} {ws : List Region} {k : Spec.Sm4.Schedule} {rs : List Region}
    (h : Ready s B ws k) (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd) (hf : Frame rs s.mem s'.mem)
    (hsub : ∀ r ∈ rs, ∃ r' ∈ ws, Region.Sub r r')
    (hd : ∀ r ∈ rs, Region.Disjoint (coreRegion (core dir) B) r ∨ Region.Sub r (blkRegion (core dir) B)) :
    Ready s' B ws k := keyArgs_frame h e hrd hf fun r hr => by
  rcases hd r hr with _ | h'
  · obtain ⟨r', hr', hs'⟩ := hsub r hr
    exact ⟨r', List.mem_cons_of_mem _ hr', hs'⟩
  · have hb : Region.Sub (blkRegion (core dir) B) (coreRegion (core dir) B) :=
      VG.Offset.sub_base B (by show 8 * tailSlot + 4 * 4 * 1 ≤ 8 * slots; rw [tailSlot_eq, slots_eq]; omega_using [])
    exact ⟨_, List.mem_cons_self, fun x hx => hb x (h' x hx)⟩

/-- The single-block core meets what the modes need. -/
def coreSpec (dir : Dir) : CoreSpec (core dir) where
  Key := Spec.Sm4.Schedule
  cipher := Proof.Sm4.PPC64LE.dirCipher dir
  KeyArgs := Proof.Sm4.PPC64LE.KeyArgs
  Ready := Ready
  cipher_len _ _ := by
    show _ = 16; cases dir <;> simp [Proof.Sm4.PPC64LE.dirCipher, Spec.Sm4.cipher, Spec.Sm4.invCipher]
  layout := ⟨Nat.one_pos, .inr rfl, by simp only [core]; decide, by simp only [core]; decide,
    by simp only [core]; decide⟩
  keyArgs_congr h e hrd hwr _ hf := Proof.Sm4.PPC64LE.keyArgs_congr h e.r3 hrd hwr hf
  ready_frame h e hrd _ _ hf hsub hd := ready_frame dir h e.r3 hrd hf hsub hd
  prepare_wp hB hs hR hk := prepare_wp dir hs hR hk hB
  crypt_wp hB hs hR := crypt_wp dir hB hs hR

end VG.Proof.Sm4.PPC64LE.Serial

end

end

/-! ### `Sm4.PPC64LE.ModesConstantTime`, which this module and modules that import it used -/

section

/-! # Constant-time SM4 modes on PPC64LE

Only the pointers and the count (`r3`–`r7`) are public. The analysis is
`VG.PPC64LE.slotTaint`: the modes keep their state (the IV's address, the
steps left and the data pointer) in `r29`–`r31`, which the prepared functions
save in their working space (the scratch buffer, the third writable region,
whose base is `r7` on entry) and restore from there, and the analysis knows
that those slots survive the functions' stores, all at known offsets of the
working space. The prepared functions are analysed once, as summaries of
their calls (`CallSum.lean`).

`modeContract st post` is the modes' contract with the working space as the
fifth argument and `st` bytes of data a step: its precondition gives the
writable regions and the registers that point at them (`modes_agree`). -/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE

/-- The modes' public arguments. -/
def modePub (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7], s₁.gpr r = s₂.gpr r

/-- A mode's function on PPC64LE with its working space as the fifth
argument, `st` bytes of data a step, and the postcondition `post`. -/
def modeContract (st : Nat) (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 128⟩
    let iv : Region := ⟨s.gpr .r4, 16⟩
    let data : Region := ⟨s.gpr .r5, st * (s.gpr .r6).toNat⟩
    let scratch : Region := ⟨s.gpr .r7, 8 * (slots + 6)⟩
    s.rd = [key] ∧ s.wr = [iv, data, scratch] ∧
      key.Disjoint iv ∧ key.Disjoint data ∧ key.Disjoint scratch ∧ iv.Disjoint data ∧
      iv.Disjoint scratch ∧ data.Disjoint scratch ∧
      (s.gpr .r3).toNat + 128 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat + 16 ≤ 2 ^ 64 ∧ (s.gpr .r5).toNat + st * (s.gpr .r6).toNat ≤ 2 ^ 64 ∧
      (s.gpr .r7).toNat + 8 * (slots + 6) ≤ 2 ^ 64
  post := post
  pub := modePub

/-- The taint on entry: the arguments public, the IV, the data and the
scratch buffer the writable regions at `r4`, `r5` and `r7`, the scratch
buffer's whole length known. -/
def modeTaint : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5, .r6, .r7] [16, 0, 8 * (slots + 6)]
  [(.r4, 0), (.r5, 1), (.r7, 2)]

theorem modes_agree {st : Nat} {post : State → State → Prop} (s₁ s₂ : State)
    (h₁ : (modeContract st post).pre s₁) (h₂ : (modeContract st post).pre s₂) (hp : modePub s₁ s₂) :
    SlotTaint.Agree modeTaint s₁ s₂ := by
  obtain ⟨-, hw₁, -, -, -, dVD, dVS, dDS, -, fV, fD, fS⟩ := h₁
  obtain ⟨-, hw₂, -⟩ := h₂
  obtain ⟨hsp, hr⟩ := hp
  have r4 := hr .r4 (by simp)
  have r5 := hr .r5 (by simp)
  have r6 := hr .r6 (by simp)
  have r7 := hr .r7 (by simp)
  refine SlotTaint.agree_mk' hsp (fun r h => hr r (by simpa using h)) (by rw [hw₁, hw₂, r4, r5, r6, r7])
    ?_ ?_ ?_ ?_ ?_
  · rw [hw₁]
    exact .cons (Nat.le_refl _) (.cons (Nat.zero_le _) (.cons (Nat.le_refl _) .nil))
  · rw [hw₁]
    refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => absurd hr List.not_mem_nil) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dVD
      · exact dVS
    · simp only [List.mem_singleton] at hr; subst hr; exact dDS
  · rw [hw₁]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [SlotTaint.region, hw₁]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [SlotTaint.region, hw₂]

/-- The public arguments agree: the vector analysis's taint on entry, for
the modes over the single-block core, which call nothing. -/
theorem modes_agreeV {st : Nat} {post : State → State → Prop} (s₁ s₂ : State)
    (_ : (modeContract st post).pre s₁) (_ : (modeContract st post).pre s₂) (hp : modePub s₁ s₂) :
    VG.PPC64LE.Taint.Agree (VG.PPC64LE.Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) s₁ s₂ := by
  obtain ⟨hsp, hr⟩ := hp
  refine ⟨hsp, fun r h => hr r ?_⟩
  simpa only [VG.PPC64LE.Taint.mem_ofRegs] using h

theorem cbcEncryptChained_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 16 post).pre modePub cbcEncryptChained :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cbcDecryptChained_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 16 post).pre modePub cbcDecryptChained :=
  VG.Taint.constantTime_of_exists (A := slotTaint) modeTaint modes_agree
    (by taint_decide_sum [prepSum, cryptSum])

theorem ofb_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 16 post).pre modePub ofb :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbEncrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 16 post).pre modePub cfbEncrypt :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbDecrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 16 post).pre modePub cfbDecrypt :=
  VG.Taint.constantTime_of_exists (A := slotTaint) modeTaint modes_agree
    (by taint_decide_sum [prepSum, cryptSum])

end VG.Proof.Sm4.PPC64LE

end

end

/-!
# SM4's modes on PPC64LE meet their contracts

`cbcEncryptChained_verified`, `ofb_verified`, … : the modes of
`Proof/Modes/PPC64LE/` over SM4's cores (`dirCoreSpec` for CBC and CFB
decryption, the single-block `Serial.coreSpec` for the serial modes), with the working
space as the fifth argument (`modeContract`), meet the contracts with a
scratch buffer of 54 words (`Proof.Sm4.cbcEncChainedScratchContract`,
`fbScratchContract`).
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE.Modes

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE VG.Impl.Modes
open VG.Proof.Modes.PPC64LE (SeqPre ivR scrRegion S)
open VG.Proof.Sm4.PPC64LE (dirCoreSpec KeyArgs modeContract modePub)

/-- SM4 under the schedule at `r3`, and its inverse. -/
abbrev ciph (s : State) : Spec.Cbc.Cipher := Spec.Sm4.cipher (Spec.Sm4.scheduleAt s.mem (s.gpr .r3))
abbrev invCiph (s : State) : Spec.Cbc.Cipher :=
  Spec.Sm4.invCipher (Spec.Sm4.scheduleAt s.mem (s.gpr .r3))
/-- The chaining value. -/
abbrev ivAt (m : Mem) (s : State) : List Byte := Spec.Aes.bytesAt m (s.gpr .r4) 16
/-- The data, in blocks. -/
abbrev dataAt (m : Mem) (s : State) : List (List Byte) := Spec.Cbc.blocksAt m (s.gpr .r5) (s.gpr .r6).toNat

/-- The functions' postconditions. -/
def cbcEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cbcDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.decrypt (invCiph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)
def ofbPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Ofb.crypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Ofb.next (ciph s) (ivAt s.mem s) (s.gpr .r6).toNat
def cfbEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cfbDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.decrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)

/-- `modeContract`'s precondition gives the modes', for a core of SM4's
scratch buffer. -/
theorem seqPre_of {post : State → State → Prop} {M : Mode} (c : Impl.Modes.PPC64LE.Core)
    (hT : c.total = slots + 6) (hb : c.bw = 4) (hL : Proof.Modes.PPC64LE.Layout c)
    (hstep : M.step = 16) {s : State} (h : (modeContract 16 post).pre s) :
    SeqPre c M s := by
  obtain ⟨hrd, hwr, -, -, -, dVD, dVS, dDS, -, fV, fD, fS⟩ := h
  have e16 : 4 * c.bw = 16 := by rw [hb]
  have eS : scrRegion c (S s) = ⟨s.gpr .r7, 8 * (slots + 6)⟩ := by rw [← hT]
  have eV : ivR s c = ⟨s.gpr .r4, 16⟩ := by rw [← e16]
  refine ⟨⟨by rw [hwr, hT]; simp, by rw [hT]; exact fS⟩, by rw [eV, hwr]; simp, fun _ => by rw [eV, hwr]; simp,
    by rw [e16]; exact fV, by rw [hwr, hstep]; simp, by rw [hstep]; exact fD, by rw [hstep, eS]; exact dDS,
    by rw [eV, eS]; exact dVS, fun _ => by rw [eV, hstep]; exact dVD, ⟨by omega_using [hstep], by rw [e16]; omega_using [hstep]⟩, hL⟩

theorem keyArgs_of {post : State → State → Prop} {M : Mode} (c : Impl.Modes.PPC64LE.Core) (hT : c.total = slots + 6)
    (hstep : M.step = 16) {s : State} (h : (modeContract 16 post).pre s) :
    KeyArgs s (Proof.Modes.PPC64LE.wrs0 c M s) (Spec.Sm4.scheduleAt s.mem (s.gpr .r3)) := by
  obtain ⟨hrd, -, -, dKD, dKS, -, -, -, fK, -, -, -⟩ := h
  refine ⟨_, rfl, rfl, by rw [hrd]; exact List.mem_singleton_self _, fK, fun r hr => ?_⟩
  simp only [Proof.Modes.PPC64LE.wrs0, Proof.Modes.PPC64LE.wrs, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · show (Region.mk (s.gpr .r3) 128).Disjoint ⟨s.gpr .r5, M.step * (s.gpr .r6).toNat⟩
    rw [hstep]; exact dKD
  · show (Region.mk (s.gpr .r3) 128).Disjoint ⟨s.gpr .r7, 8 * c.total⟩
    rw [hT]; exact dKS

/-! ## Correctness -/

theorem cipher_enc (k : Spec.Sm4.Schedule) : (dirCoreSpec .encrypt).cipher k = Spec.Sm4.cipher k := by
  simp only [dirCoreSpec, Proof.Sm4.PPC64LE.dirCipher]
theorem cipher_ser (k : Spec.Sm4.Schedule) : (Serial.coreSpec .encrypt).cipher k = Spec.Sm4.cipher k := by
  simp only [Serial.coreSpec, Proof.Sm4.PPC64LE.dirCipher]
theorem cipher_dec (k : Spec.Sm4.Schedule) : (dirCoreSpec .decrypt).cipher k = Spec.Sm4.invCipher k := by
  simp only [dirCoreSpec, Proof.Sm4.PPC64LE.dirCipher]

theorem cbcEncryptChained_correct (s : State) (hs : (modeContract 16 cbcEncPost).pre s) :
    ∃ t s', Exec isa cbcEncryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 16 cbcEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cbcEncChained_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cbcEncChained 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cbcEncChained 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem ofb_correct (s : State) (hs : (modeContract 16 ofbPost).pre s) :
    ∃ t s', Exec isa ofb s t s' ∧ abiPreserved s s' ∧ (modeContract 16 ofbPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.ofb_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.ofb 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.ofb 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cfbEncrypt_correct (s : State) (hs : (modeContract 16 cfbEncPost).pre s) :
    ∃ t s', Exec isa cfbEncrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 16 cfbEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cfbEnc_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cfbEnc 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cfbEnc 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

/-- The key's arguments do not mention `r8`. -/
theorem keyArgs_r8 {c : Impl.Modes.PPC64LE.Core} {M : Mode} {k : Spec.Sm4.Schedule} {s : State} (v : BitVec 64)
    (h : KeyArgs s (Proof.Modes.PPC64LE.wrs0 c M s) k) :
    KeyArgs (s.write .r8 v) (Proof.Modes.PPC64LE.wrs0 c M (s.write .r8 v)) k := by
  obtain ⟨eS, -, eD, eN, -, -, -⟩ := Proof.Modes.PPC64LE.args_write_r8 s v
  have ew : Proof.Modes.PPC64LE.wrs0 c M (s.write .r8 v) = Proof.Modes.PPC64LE.wrs0 c M s := by
    simp only [Proof.Modes.PPC64LE.wrs0, eS, eD, eN]
  rw [ew]
  obtain ⟨p, h3, hk, hin, hfit, hd⟩ := h
  exact ⟨p, by rw [RegUpd.gpr_write_of_ne _ _ (by decide)]; exact h3, hk, hin, hfit, hd⟩

/-- A function of `pick 4 short long`, from both branches. -/
theorem pick_correct {post : State → State → Prop} {s : State} {short long : Prog isa}
    (h : ∀ v : BitVec 64, WP isa (if v = 0 then short else long) (s.write .r8 v) fun s' =>
      abiPreserved s s' ∧ post s s') :
    ∃ t s', Exec isa (Impl.Modes.PPC64LE.pick 4 short long) s t s' ∧ abiPreserved s s' ∧ post s s' :=
  Proof.Modes.PPC64LE.pick_wp (by decide)
    (fun e => by have := h (s.gpr .r6 >>> 4); rwa [ite_eq_left e] at this)
    (fun e => by have := h (s.gpr .r6 >>> 4); rwa [ite_eq_right e] at this)

theorem cfbDecrypt_correct (s : State) (hs : (modeContract 16 cfbDecPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 16 cfbDecPost).post s s' := by
  refine pick_correct fun v => ?_
  obtain ⟨-, eP, eD, eN, eM, -, -⟩ := Proof.Modes.PPC64LE.args_write_r8 s v
  split
  · refine WP.mono (Proof.Modes.PPC64LE.cfbDecSeq_wp (Serial.coreSpec .encrypt)
      ((seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cfbDec 4) rfl hs).write_r8 v)
      (keyArgs_r8 v (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cfbDec 4) rfl hs))) fun _ ⟨h1, h2, h3, _⟩ => ?_
    simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN, eM, cipher_ser] at h2 h3
    exact ⟨Proof.Modes.PPC64LE.abiPreserved_r8 h1, h2, h3⟩
  · refine WP.mono (Proof.Modes.PPC64LE.cfbDecWide_wp (dirCoreSpec .encrypt) (lg := 4) (by decide) (by decide)
      (by decide) ((seqPre_of (dirCore .encrypt) rfl rfl (dirCoreSpec .encrypt).layout (M := Mode.cfbDecEarly 4) rfl
        hs).write_r8 v)
      (keyArgs_r8 v (keyArgs_of (dirCore .encrypt) rfl (M := Mode.cfbDecEarly 4) rfl hs))) fun _ ⟨h1, h2, h3, _⟩ => ?_
    simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN, eM, cipher_enc] at h2 h3
    exact ⟨Proof.Modes.PPC64LE.abiPreserved_r8 h1, h2, h3⟩

theorem cipher_serDec (k : Spec.Sm4.Schedule) : (Serial.coreSpec .decrypt).cipher k = Spec.Sm4.invCipher k := by
  simp only [Serial.coreSpec, Proof.Sm4.PPC64LE.dirCipher]

theorem cbcDecryptChained_correct (s : State) (hs : (modeContract 16 cbcDecPost).pre s) :
    ∃ t s', Exec isa cbcDecryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 16 cbcDecPost).post s s' := by
  refine pick_correct fun v => ?_
  obtain ⟨-, eP, eD, eN, eM, -, -⟩ := Proof.Modes.PPC64LE.args_write_r8 s v
  split
  · refine WP.mono (Proof.Modes.PPC64LE.cbcDecChained_wp (Serial.coreSpec .decrypt)
      ((seqPre_of (Serial.core .decrypt) rfl rfl (Serial.coreSpec .decrypt).layout (M := Mode.cbcDecChained 4) rfl
        hs).write_r8 v)
      (keyArgs_r8 v (keyArgs_of (Serial.core .decrypt) rfl (M := Mode.cbcDecChained 4) rfl hs))) fun _ ⟨h1, h2, h3⟩ => ?_
    simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN, eM, cipher_serDec] at h2 h3
    exact ⟨Proof.Modes.PPC64LE.abiPreserved_r8 h1, h2, h3⟩
  · refine WP.mono (Proof.Modes.PPC64LE.cbcDecWide_wp (dirCoreSpec .decrypt) (lg := 4) (by decide) (by decide)
      (by decide) ((seqPre_of (dirCore .decrypt) rfl rfl (dirCoreSpec .decrypt).layout (M := Mode.cbcDecChained 4) rfl
        hs).write_r8 v)
      (keyArgs_r8 v (keyArgs_of (dirCore .decrypt) rfl (M := Mode.cbcDecChained 4) rfl hs))) fun _ ⟨h1, h2, h3, _⟩ => ?_
    simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN, eM, cipher_dec] at h2 h3
    exact ⟨Proof.Modes.PPC64LE.abiPreserved_r8 h1, h2, h3⟩

/-! ## The contracts -/

/-- A state satisfying the modes' precondition: the schedule at `0x1000`,
the IV at `0x2000`, no data at `0x3000`, and the scratch buffer at `0x4000`. -/
def modeSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | .r7 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 432⟩]

theorem modePub_iff (s₁ s₂ : State) : modePub s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 := by
  simp [modePub]

theorem cbcEncryptChained_verified :
    Verified target cbcEncryptChained (Proof.Sm4.cbcEncChainedScratchContract abi (slots + 6)) := by
  refine Verified.of_correct cbcEncryptChained_correct cbcEncryptChained_constantTime ?_
  sig_implies [Proof.Sm4.cbcEncChainedScratchContract, Proof.Sm4.cbcChainedScratchSig,
    Spec.Sm4.cbcChainedSig, Proof.Sm4.cbcEncChainedPost, abi, argRegs, modeContract, cbcEncPost,
    modePub_iff, slots_eq] [modeSat] using modeSat

theorem cbcDecryptChained_verified :
    Verified target cbcDecryptChained (Proof.Sm4.cbcDecChainedScratchContract abi (slots + 6)) := by
  refine Verified.of_correct cbcDecryptChained_correct cbcDecryptChained_constantTime ?_
  sig_implies [Proof.Sm4.cbcDecChainedScratchContract, Proof.Sm4.cbcChainedScratchSig,
    Spec.Sm4.cbcChainedSig, Proof.Sm4.cbcDecChainedPost, abi, argRegs, modeContract, cbcDecPost,
    modePub_iff, slots_eq] [modeSat] using modeSat

theorem ofb_verified :
    Verified target ofb (Proof.Sm4.fbScratchContract abi (slots + 6) Proof.Sm4.ofbPost) := by
  refine Verified.of_correct ofb_correct ofb_constantTime ?_
  sig_implies [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
    Proof.Sm4.ofbPost, abi, argRegs, modeContract, ofbPost, modePub_iff, slots_eq] [modeSat] using modeSat

theorem cfbEncrypt_verified :
    Verified target cfbEncrypt (Proof.Sm4.fbScratchContract abi (slots + 6) Proof.Sm4.cfbEncPost) := by
  refine Verified.of_correct cfbEncrypt_correct cfbEncrypt_constantTime ?_
  sig_implies [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
    Proof.Sm4.cfbEncPost, abi, argRegs, modeContract, cfbEncPost, modePub_iff, slots_eq] [modeSat] using modeSat

theorem cfbDecrypt_verified :
    Verified target cfbDecrypt (Proof.Sm4.fbScratchContract abi (slots + 6) Proof.Sm4.cfbDecPost) := by
  refine Verified.of_correct cfbDecrypt_correct cfbDecrypt_constantTime ?_
  sig_implies [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
    Proof.Sm4.cfbDecPost, abi, argRegs, modeContract, cfbDecPost, modePub_iff, slots_eq] [modeSat] using modeSat

end VG.Proof.Sm4.PPC64LE.Modes
