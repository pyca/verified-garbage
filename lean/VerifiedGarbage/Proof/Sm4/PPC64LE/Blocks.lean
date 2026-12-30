module

public import VerifiedGarbage.Proof.Sm4.PPC64LE.Round
public import VerifiedGarbage.Spec.Aes.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Sm4.CtrCipher
import VerifiedGarbage.Proof.Sm4.Layout

/-!
# SM4 on PPC64LE's vector registers: tables, blocks and words

What the code around the rounds does (`Impl/Sm4/PPC64LE/Layers.lean`): the
tables and counts to their registers (`setup_run`), the words of four blocks
to a group (`loadGroup_run`) and back (`storeBlock_run`).
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Sm4.PPC64LE
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Impl.Sm4 (Lin)
open VG.Spec.Aes (bytesAt)

/-! ## Memory -/

theorem readBE_word (m : Mem) (p : Addr) (i : Nat) (hi : i < 4) :
    rev32 (m.readW (p + BitVec.ofNat 64 (4 * i)) 32) = Spec.Sm4.wordAt (Spec.Sm4.blockAt m p) (4 * i) := by
  rw [rev32_readW, Spec.Sm4.wordAt]
  rw [Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]), Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]),
    Proof.Sm4.blockAt_getD _ _ (by omega_using [hi]), Proof.Sm4.blockAt_getD _ _ (by omega_using [hi])]
  have add1 (j : Nat) : p + BitVec.ofNat 64 (j + 1) = p + BitVec.ofNat 64 j + 1 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  simp only [show 4 * i + 2 = (4 * i + 1) + 1 by omega_using [], show 4 * i + 3 = ((4 * i + 1) + 1) + 1 by omega_using [], add1]

theorem stored_bytes {m : Mem} {p : Addr} {z : Nat → BitVec 32}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z (3 - i))) :
    bytesAt m p 16 = (Proof.Sm4.outBlock z).toList := by
  apply List.ext_getElem (by simp [bytesAt])
  intro i hi _
  obtain hi16 : i < 16 := by simpa [bytesAt] using hi
  simp only [bytesAt, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain b := Mem.readW_byte m (p + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (by omega_using [])
  rw [VG.Offset.add_add, show 4 * (i / 4) + i % 4 = i by omega_using [], h (i / 4) (by omega_using [hi16])] at b
  rw [b, BitVec.getLsbD_extractLsb', Proof.Sm4.getLsbD_outBlock' z hi16 hj]
  simp only [hj, decide_true, Bool.true_and]
  change (byteRev32 (z (3 - i / 4))).getLsbD (8 * (i % 4) + j) = _
  rw [byteRev32_getLsbD _ (by omega_using [hj])]
  congr 1 <;> omega_using [hj]

/-- Bit `i` of a little-endian 32-bit word is bit `i % 8` of its byte `i / 8`. -/
theorem getLsbD_readW32' (m : Mem) (a : Addr) {i : Nat} (hi : i < 32) :
    (m.readW a 32).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
  rw [← Mem.extractLsb'_read m a (n := 4) (by omega_using [hi]), BitVec.getLsbD_extractLsb']
  simp only [Mem.readW, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i % 8 < 8 from Nat.mod_lt _ (by decide)]
  congr 1; omega_using []

theorem schedule_readW (m : Mem) (p : Addr) (i : Nat) (hi : i < 32) :
    m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = (Spec.Sm4.scheduleAt m p).getD i 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Proof.Aes.getD_eq _ hi, getLsbD_readW32' m _ hj, VG.Offset.add_add]
  obtain h := Proof.Sm4.getLsbD_scheduleAt m p (i := i) (c := j / 8) (j := j % 8) hi (by omega_using [hj]) (by omega_using [])
  rw [show 8 * (j / 8) + j % 8 = j by omega_using []] at h
  rw [h]

/-- The block that `stxvd2x` writes from the words `z`, turned. -/
theorem stored_block {m : Mem} {p : Addr} {z : Nat → BitVec 32}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z (3 - i))) :
    Spec.Sm4.blockAt m p = Proof.Sm4.outBlock z :=
  Vector.toList_inj.mp (by rw [← stored_bytes h, Proof.Sm4.bytesAt_eq_blockAt])

/-- A block outside a frame. -/
theorem blockAt_frame {m m' : Mem} {b : Addr} {o n d : Nat} (hf : Frame [⟨b + BitVec.ofNat 64 o, n⟩] m m')
    (h : d + 16 ≤ o ∨ o + n ≤ d) (hd : d + 16 ≤ 2 ^ 64) (ho : o + n ≤ 2 ^ 64) :
    Spec.Sm4.blockAt m' (b + BitVec.ofNat 64 d) = Spec.Sm4.blockAt m (b + BitVec.ofNat 64 d) := by
  refine Vector.ext fun i hi => ?_
  simp only [Spec.Sm4.blockAt, Vector.getElem_ofFn]
  refine hf.bytes (R := ⟨b + BitVec.ofNat 64 d, 16⟩) (fun r hr => ?_) (by show 16 ≤ 2 ^ 64; decide) hi
  rw [List.mem_singleton.mp hr]
  exact VG.Offset.disjoint b h hd ho

/-! ## The tables -/

theorem tval_ok : (TabOk (tblv tableWords 0) inLo ∧ TabOk (tblv tableWords 1) inHi ∧ TabOk (tblv tableWords 2) outLo ∧
      TabOk (tblv tableWords 3) outHi) ∧
    TabOk (tblv tableWords 4) ctl0 ∧ TabOk (tblv tableWords 5) ctl1 ∧ TabOk (tblv tableWords 6) ctlHi ∧
      TabOk (tblv tableWords 7) ctlLo := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (intro j hj; revert j; decide)

theorem tableAddr_run (s : State) :
    ∃ t, runBlock isa tableAddr s = some t ∧ Same [.r0, .r10] [] s t ∧ t.mem = s.mem ∧ t.gpr .r10 = t.syms tableSym :=
  symAddr_run s (by decide) (by decide) tableSym

theorem ctlRegs_consts : ∀ x ∈ ctlRegs, x ∈ consts := by decide

theorem loadTables_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadTables s = some t ∧ Same [.r11] consts s t ∧ t.mem = s.mem ∧
      Tabs (t.readX (.v .v12)) (t.readX (.v .v13)) (t.readX (.v .v14)) (t.readX (.v .v15)) ∧ Ctls t.readX := by
  obtain ⟨t, e, sm, m, v⟩ := loadTbls_run (ws := tableWords) tregs 0 s h10 (by decide) (by decide) (by decide)
  obtain ⟨⟨a, b, c, d⟩, w, x, y, z⟩ := tval_ok
  refine ⟨t, e, sm.imp (fun _ h => h) (by decide), m, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [v 0 _ rfl]; exact a
  · rw [v 1 _ rfl]; exact b
  · rw [v 2 _ rfl]; exact c
  · rw [v 3 _ rfl]; exact d
  · rw [v 4 _ rfl]; exact w
  · rw [v 5 _ rfl]; exact x
  · rw [v 6 _ rfl]; exact y
  · rw [v 7 _ rfl]; exact z

/-- The counts' registers. -/
def rotRegs : List VSR := [.v .v7, .v .v8, .v .v9, .v .v10, .v .v11]

theorem setRots_run (l : Lin) (s : State) :
    VRun (setRots l) s rotRegs fun t => ∀ p ∈ cnt l, Count p.2 (t.readX (.v p.1)) := by
  cases l
  · refine .one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
      (.one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
        (.one (exec_splatImm (by decide)) (by decide) (.nil fun p hp => ?_)))))
    simp only [cnt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false] <;> exact count_splat (by decide)
  · refine .one (exec_splatImm (by decide)) (by decide) (.one (exec_splatImm (by decide)) (by decide)
      (.one (exec_splatImm (by decide)) (by decide) (.nil fun p hp => ?_)))
    simp only [cnt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false] <;> exact count_splat (by decide)

theorem setup_run (l : Lin) (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa (loadTables ++ setRots l) s = some t ∧ Same [.r11] consts s t ∧ t.mem = s.mem ∧
      Regs l t.readX ∧ Ctls t.readX := by
  obtain ⟨a, ea, sa, ma, ta, ca⟩ := loadTables_run s h10
  obtain ⟨b, eb, sb, mb, cb⟩ := (setRots_run l a).same
  refine ⟨b, run_append ea eb, sa.trans (sb.imp nil_sub (by decide)), mb.trans ma, ⟨?_, cb⟩, ?_⟩
  · rw [sb.vec _ (by decide), sb.vec _ (by decide), sb.vec _ (by decide), sb.vec _ (by decide)]; exact ta
  · obtain ⟨c, d, e, f⟩ := ca
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sb.vec _ (by decide)] <;> with_reducible assumption

/-! ## Blocks -/

theorem loadGroup_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) {j : Nat} (hj : j < 4) (s : State)
    (h : Ctls s.readX) (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) :
    ∃ t, runBlock isa (loadGroup base off j) s = some t ∧ Same [.r11] (gregs j ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        Proof.Sm4.ofBlock (Spec.Sm4.blockAt s.mem (s.gpr base + BitVec.ofNat 64 (off e))) w := by
  obtain ⟨t, e, sm, m, v⟩ := VBlocks.PPC64LE.loadGroup_run hb off hj s h ho hr
  exact ⟨t, e, sm, m, fun e he w hw => (v e he w hw).trans (readBE_word _ _ _ hw)⟩

/-- The final reversal `R`, and a block stored. -/
theorem storeBlock_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {off k : Nat} (hk : k < 4) {s : State}
    (h : Ctls s.readX) {z : Nat → Nat → BitVec 32} (hz : Turned s.readX fun e i => z e (3 - i)) (ho : off < 2 ^ 15)
    (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 off) 16) :
    ∃ t, runBlock isa (storeBlock base off k) s = some t ∧ Same [.r11] [.v .v16] s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 off, 16⟩] s.mem t.mem ∧
      Spec.Sm4.blockAt t.mem (s.gpr base + BitVec.ofNat 64 off) = Proof.Sm4.outBlock (z k) := by
  obtain ⟨t, e, sm, f, v⟩ := VBlocks.PPC64LE.storeBlock_run hb hk h hz ho hw
  exact ⟨t, e, sm, f, stored_block v⟩

end VG.Proof.Sm4.PPC64LE
