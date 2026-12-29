module

public import VerifiedGarbage.Proof.Framework.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# Inlining verified code (x86-64)

The inlining theory (`Proof/Framework/Inline.lean`) for x86-64 states
(`regionModel`): running code from a state that permits more memory gives
the same result (`Exec.widen`), code never writes outside the regions its
state permits (`Exec.regions`), and `WP.inline` combines the two with the
correctness part of the inlined function's `Verified` proof.
-/

@[expose] public section

namespace VG.X86_64

/-- `s`, permitted to read `rd` and write `wr` instead. -/
def State.withRegions (s : State) (rd wr : List Region) : State := { s with rd := rd, wr := wr }

@[simp] theorem State.withRegions_gpr (s : State) (rd wr) : (s.withRegions rd wr).gpr = s.gpr := rfl
@[simp] theorem State.withRegions_mem (s : State) (rd wr) : (s.withRegions rd wr).mem = s.mem := rfl
@[simp] theorem State.withRegions_mxcsr (s : State) (rd wr) : (s.withRegions rd wr).mxcsr = s.mxcsr := rfl
@[simp] theorem State.withRegions_rd (s : State) (rd wr) : (s.withRegions rd wr).rd = rd := rfl
@[simp] theorem State.withRegions_wr (s : State) (rd wr) : (s.withRegions rd wr).wr = wr := rfl
@[simp] theorem State.withRegions_self (s : State) : s.withRegions s.rd s.wr = s := rfl
@[simp] theorem State.withRegions_withRegions (s : State) (rd wr rd' wr') :
    (s.withRegions rd wr).withRegions rd' wr' = s.withRegions rd' wr' := rfl

section
variable {s s' : State} {rd wr : List Region}

theorem load64_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 64}
    (h : s.load64 a = some v) : (s.withRegions rd wr).load64 a = some v := by
  simp only [State.load64] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load64, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem load32_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 32}
    (h : s.load32 a = some v) : (s.withRegions rd wr).load32 a = some v := by
  simp only [State.load32] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load32, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem load8_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : Byte}
    (h : s.load8 a = some v) : (s.withRegions rd wr).load8 a = some v := by
  simp only [State.load8] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load8, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem readSrc_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {src : Src} {v : BitVec 64}
    (h : readSrc s src = some v) : readSrc (s.withRegions rd wr) src = some v := by
  cases src with
  | mem m => exact load64_widen hc h
  | _ => exact h

theorem readSrc32_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {src : Src} {v : BitVec 32}
    (h : readSrc32 s src = some v) : readSrc32 (s.withRegions rd wr) src = some v := by
  cases src with
  | mem m => exact load32_widen hc h
  | _ => exact h

theorem store64_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 64} (h : s.store64 a v = some s') :
    (s.withRegions rd wr).store64 a v = some (s'.withRegions rd wr) := by
  simp only [State.store64] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store64, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem store32_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 32} (h : s.store32 a v = some s') :
    (s.withRegions rd wr).store32 a v = some (s'.withRegions rd wr) := by
  simp only [State.store32] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store32, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem store8_widen (hc : Covers s.wr wr) {a : Addr} {v : Byte} (h : s.store8 a v = some s') :
    (s.withRegions rd wr).store8 a v = some (s'.withRegions rd wr) := by
  simp only [State.store8] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store8, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem store16_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 16} (h : s.store16 a v = some s') :
    (s.withRegions rd wr).store16 a v = some (s'.withRegions rd wr) := by
  simp only [State.store16] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store16, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem load16_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 16}
    (h : s.load16 a = some v) : (s.withRegions rd wr).load16 a = some v := by
  simp only [State.load16] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load16, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem load128_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 128}
    (h : s.load128 a = some v) : (s.withRegions rd wr).load128 a = some v := by
  simp only [State.load128] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load128, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem store128_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 128} (h : s.store128 a v = some s') :
    (s.withRegions rd wr).store128 a v = some (s'.withRegions rd wr) := by
  simp only [State.store128] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store128, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem load256_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 256}
    (h : s.load256 a = some v) : (s.withRegions rd wr).load256 a = some v := by
  simp only [State.load256] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load256, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h


theorem setVy_withRegions (s : State) (rd wr : List Region) (r : VReg) (v : BitVec 256) :
    (s.withRegions rd wr).setVy r v = (s.setVy r v).withRegions rd wr := by
  cases r <;> rfl

theorem setVz_withRegions (s : State) (rd wr : List Region) (r : VReg) (l0 l1 l2 l3 : BitVec 128) :
    (s.withRegions rd wr).setVz r l0 l1 l2 l3 = (s.setVz r l0 l1 l2 l3).withRegions rd wr := by
  cases r <;> rfl

theorem store256_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 256} (h : s.store256 a v = some s') :
    (s.withRegions rd wr).store256 a v = some (s'.withRegions rd wr) := by
  simp only [State.store256] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store256, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem load512_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {v : BitVec 512}
    (h : s.load512 a = some v) : (s.withRegions rd wr).load512 a = some v := by
  simp only [State.load512] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load512, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem vz_withRegions (s : State) (rd wr : List Region) (r : VReg) (i : Nat) :
    (s.withRegions rd wr).vz r i = s.vz r i := by
  cases r <;> rfl

theorem loadZ_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {n : Nat} {v : BitVec 512}
    (h : s.loadZ a n = some v) : (s.withRegions rd wr).loadZ a n = some v := by
  simp only [State.loadZ] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.loadZ, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem loadZEach_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {n : Nat} {v : BitVec 512}
    (h : s.loadZEach a n = some v) : (s.withRegions rd wr).loadZEach a n = some v := by
  simp only [State.loadZEach] at h ⊢
  split at h <;> [rename_i hi; cases h]
  split
  · exact h
  · rename_i hn; exact (hn fun i hin => hc _ _ (hi i hin)).elim

theorem epubLoad_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {op : EPubLoadOp} {a : Addr} {v : BitVec 512}
    (h : op.load s a = some v) : op.load (s.withRegions rd wr) a = some v := by
  cases op with
  | ypermb r => exact loadZ_widen hc h
  | vpexpandb k => exact loadZEach_widen hc h

theorem store512_widen (hc : Covers s.wr wr) {a : Addr} {v : BitVec 512} (h : s.store512 a v = some s') :
    (s.withRegions rd wr).store512 a v = some (s'.withRegions rd wr) := by
  simp only [State.store512] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store512, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

theorem exec_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) (hw : Covers s.wr wr) {i : Instr}
    (h : exec i s = some s') : exec i (s.withRegions rd wr) = some (s'.withRegions rd wr) := by
  cases i with
  | mov d src =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec, readSrc_widen hc hv, Option.map_some]; rfl
  | mov32 d src =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec, readSrc32_widen hc hv, Option.map_some]; rfl
  | movzx8 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load8_widen hc hv]; rfl
  | movzx16 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load16_widen hc hv]; rfl
  | store m r | vmovqStore m r | kmovqStore m r => exact store64_widen hw h
  | storeImm m v => exact store64_widen hw h
  | storeImm8 m v => exact store8_widen hw h
  | movdqaStore m r =>
    simp only [reduceExec] at h ⊢
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl]
    split at h <;> [skip; cases h]
    rename_i ha; rw [ite_eq_left ha]; exact store128_widen hw h
  | aluStore op m r =>
    simp only [reduceExec, execAluStore, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, load64_widen hc ha, by cases op <;> exact store64_widen (s := arithFlags s _ _ _) hw h⟩
  | orStoreImm m v =>
    simp only [reduceExec, execAluStore, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, load64_widen hc ha, store64_widen (s := arithFlags s _ _ _) hw h⟩
  | incMem m | decMem m =>
    simp only [reduceExec, execIncMem, execDecMem, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, load64_widen hc ha, by refine store64_widen ?_ h; exact hw⟩
  | movzxAh d =>
    simp only [reduceExec, execMovzxAh] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hd; rw [ite_eq_left hd]; cases h; rfl
  | setcc cc d =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc', rfl⟩ := h
    exact ⟨c, by cases cc <;> exact hc', rfl⟩
  | cmpMemImm m v =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, load64_widen hc ha, rfl⟩
  | movsx16 d m | addLoad16 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, load16_widen hc ha, rfl⟩
  | movupsLoad d m | vpmovzxbwLoad d m | vinserti128Load d _ m _ =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, load128_widen hc ha, rfl⟩
  | movupsStore m r | vextracti128Store m r _ | evStore128 m r => exact store128_widen hw h
  | movzxBh d =>
    simp only [reduceExec, execMovzxBh] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hd; rw [ite_eq_left hd]; cases h; rfl
  | vpbroadcastdLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, load32_widen hc ha, rfl⟩
  | movLow8 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load8_widen hc hv]; rfl
  | movLow16 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load16_widen hc hv]; rfl
  | cmpMem sz m r =>
    cases sz <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨v, hv, rfl⟩ := h <;>
      simp only [reduceExec] <;> rw [show (s.withRegions rd wr).ea m = s.ea m from rfl] <;>
      first | rw [load8_widen hc hv] | rw [load16_widen hc hv] | rw [load32_widen hc hv] | rw [load64_widen hc hv]
    all_goals rfl
  | shl8 d n =>
    simp only [reduceExec, execShl8] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | bt32 r n =>
    simp only [reduceExec, execBt32] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | cmov32 cc d r =>
    simp only [reduceExec, execCmov32, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc', rfl⟩ := h
    exact ⟨c, by cases cc <;> exact hc', rfl⟩
  | store32 m r | vmovdStore m r => exact store32_widen hw h
  | store8 m r => exact store8_widen hw h
  | store16 m r => exact store16_widen hw h
  | alu op d src =>
    simp only [reduceExec, Taint.execAlu_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨b, hb, out, ho, rfl⟩ := h
    refine ⟨b, readSrc_widen hc hb, out, ho, ?_⟩
    split <;> rfl
  | alu32 op d src =>
    simp only [reduceExec, Taint.execAlu32_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨b, hb, out, ho, rfl⟩ := h
    refine ⟨b, readSrc32_widen hc hb, out, ho, ?_⟩
    split <;> rfl
  | shift32 op d n =>
    simp only [reduceExec, execShift32] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    cases op <;> (simp only [Option.some.injEq] at h; subst h; rfl)
  | bswap32 d => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | rorx32 d r n =>
    simp only [reduceExec, execRorx32] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | andn32 d a b => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | rorx d r n =>
    simp only [reduceExec, execRorx] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | andn d a b => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | shiftCl op d => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | shiftx op d r c => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | bswap d => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | shift op d n =>
    simp only [reduceExec, execShift] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    cases op <;> (simp only [Option.some.injEq] at h; subst h; rfl)
  | movImm64 d v => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | leaSym d name => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | lea d m => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | inc d | dec d | lea32 d m | inc32 d | dec32 d | neg d | movzx8r d r | movzx16r d r | movzx16rq d r | cmp8 a b
  | imul32 d r | imul32Imm d r v | bts32 d r | bts d r | rolCl d | bzhi d r i | bextr d r i | cmpImm16 a v
  | popcnt32 d r | bzhi32 d r i | test8 a v | not32 d | vmovdR d r | vmovqR d r | pdep d r i | neg32 d => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | epub op d =>
    rw [exec_epub_congr (·.withRegions rd wr) (fun r i => vz_withRegions s rd wr r i) rfl
      (fun r _ _ _ _ => setVz_withRegions s rd wr r _ _ _ _), h]; rfl
  | epubLoad op d m =>
    have hk : (s.withRegions rd wr).kreg = s.kreg := rfl
    simp only [reduceExec] at h ⊢
    split at h <;> [cases h; rename_i ha]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, ite_eq_right ha, epubLoad_widen hc hv,
      Option.map_some]
    simp only [EPubLoadOp.lane_congr (vz_withRegions s rd wr) hk, setVz_withRegions]
  | evmovqR d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; cases r <;> rfl
  | kop op => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; cases op <;> rfl
  | kmovqLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, load64_widen hc ha, rfl⟩
  | kcmpLoad op d k a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, load512_widen hc hv, rfl⟩
  | ekop op d k z =>
    rw [exec_ekop_congr (·.withRegions rd wr) (fun r i => vz_withRegions s rd wr r i) rfl
      (fun r _ _ _ _ => setVz_withRegions s rd wr r _ _ _ _), h]; rfl
  | emem op d m =>
    simp only [reduceExec] at h ⊢
    split at h <;> [rename_i ha; cases h]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, ite_eq_left ha, loadZ_widen hc hv, Option.map_some]
    simp only [EMemOp.lane_congr (vz_withRegions s rd wr), setVz_withRegions]
  | ememTbl op d m n ws =>
    rw [exec_ememTbl_congr (·.withRegions rd wr) (fun r i => vz_withRegions s rd wr r i)
      (fun r _ _ _ _ => setVz_withRegions s rd wr r _ _ _ _) _ rfl rfl rfl, h]; rfl
  | evMaskLoad8 w d k m =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h ⊢ <;>
      (obtain ⟨v, hv, rfl⟩ := h
       exact ⟨v, State.loadMasked512B_mono (t := s.withRegions rd wr) hc rfl hv, setVz_withRegions ..⟩)
  | evMaskStore8 m k r =>
    have e : ∀ i, (s.withRegions rd wr).vz r i = s.vz r i := vz_withRegions s rd wr r
    cases k <;> simp only [reduceExec, reduceCtorEq] at h ⊢ <;>
      (rw [e, e, e, e, show (s.withRegions rd wr).ea m = s.ea m from rfl,
        show (s.withRegions rd wr).kreg = s.kreg from rfl,
        State.storeMasked512B_mono (t := s.withRegions rd wr) hw rfl h]
       obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; rfl)
  | aluTbl op d m n ws =>
    have e : ∀ b, execAluW op d b (s.withRegions rd wr) = (execAluW op d b s).map (·.withRegions rd wr) := by
      intro b; cases op <;> first | rfl | (simp only [execAluW, Option.map_map]; rfl)
    simp only [reduceExec] at h ⊢
    split at h <;> [rename_i hc'; cases h]
    have e₁ : (s.withRegions rd wr).ea m = s.ea m := rfl
    have e₂ : (s.withRegions rd wr).syms = s.syms := rfl
    have e₃ : (s.withRegions rd wr).gpr = s.gpr := rfl
    simp only [e₁, e₂, e₃]
    split
    · rw [e, h]; rfl
    · contradiction
  | vmovdquTbl d m n ws | vmovdqu32Tbl d m n ws | movdquTbl d m n ws =>
    simp only [reduceExec] at h ⊢
    split at h <;> [rename_i hc'; cases h]
    cases h
    have e₁ : (s.withRegions rd wr).ea m = s.ea m := rfl
    have e₂ : (s.withRegions rd wr).syms = s.syms := rfl
    have e₃ : (s.withRegions rd wr).gpr = s.gpr := rfl
    simp only [e₁, e₂, e₃]
    exact ite_eq_left_of_eq_true _ _ (eq_true hc') |>.trans rfl
  | vpmovmskb len d r | pmovmskb d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | vpcmpltuw d a b | vpcompressw d a b | evCmpUq _ d a b => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | kmovwK d r | kmovwR d r | kxorw d _ r | kmovqR d r | kortestq d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | vpblendmq d k a b =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h ⊢ <;> subst h <;>
      exact setVz_withRegions _ _ _ _ _ _ _ _
  | kBroadcastLoad d k m =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
      obtain ⟨v, hv, rfl⟩ := h <;> simp only [reduceExec] <;>
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load64_widen hc hv, Option.map_some,
        setVz_withRegions] <;> rfl
  | kAddSub _ d k a b =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h ⊢ <;> subst h <;>
      (rw [setVy_withRegions]; rfl)
  | kAddSubBcst _ d k a m =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
      obtain ⟨v, hv, rfl⟩ := h <;> simp only [reduceExec] <;>
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load64_widen hc hv, Option.map_some,
        setVy_withRegions] <;> rfl
  | movqR d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | movdquLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
  | movdquStore m r => exact store128_widen hw h
  | xop op => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; cases op <;> rfl
  | vop op =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h
    cases op <;> simp only [VOp.exec] <;> (try split) <;> rfl
  | vmovdquLoad len d m =>
    cases len
    · simp only [reduceExec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp only [reduceExec]
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp only [reduceExec]
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv]; rfl
  | vbroadcasti128 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
  | vmovqLoad d m | vpbroadcastqLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load64_widen hc hv]; rfl
  | vbinLoad op len d a m =>
    cases len
    · simp only [reduceExec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp only [reduceExec]
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp only [reduceExec]
      rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv]; rfl
  | vmovdquStore len m r =>
    cases len
    · exact store128_widen hw h
    · exact store256_widen hw h
  | zop op =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; cases op <;> rfl
  | evMaskAddQ _ d _ _ =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h
    rw [setVy_withRegions]; rfl
  | eop op =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h
    cases op <;> exact setVy_withRegions _ _ _ _ _
  | evLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv, Option.map_some,
      setVy_withRegions]
  | evMadd52Load hi d a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv, Option.map_some,
      setVy_withRegions]
    rfl
  | evStore m r | e5ExtractStore m r _ => exact store256_widen hw h
  | e5op op =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h
    cases op <;> exact setVz_withRegions _ _ _ _ _ _ _ _
  | evBroadcastLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load64_widen hc hv, Option.map_some,
      setVy_withRegions]
  | e5Load d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load512_widen hc hv, Option.map_some,
      setVz_withRegions]
  | e5Broadcast d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv, Option.map_some,
      setVz_withRegions]
  | e5InsertLoad d a m n =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv, Option.map_some,
      setVz_withRegions]
    rfl
  | kLoad k d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, State.withRegions_gpr,
      State.loadMasked512_mono (t := s.withRegions rd wr) hc rfl hv]; rfl
  | kStore m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨u, h, rfl⟩ := h
    refine ⟨u.withRegions rd wr, ?_, rfl⟩
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, State.withRegions_gpr,
      show (s.withRegions rd wr).zmm r = s.zmm r from rfl,
      State.storeMasked512_mono (t := s.withRegions rd wr) hw rfl h]
    obtain ⟨_, rfl⟩ := State.storeMasked512_eq h; rfl
  | kLoad8 k d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, State.withRegions_gpr,
      State.loadMasked512B_mono (t := s.withRegions rd wr) hc rfl hv]; rfl
  | kStore8 m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨u, h, rfl⟩ := h
    refine ⟨u.withRegions rd wr, ?_, rfl⟩
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, State.withRegions_gpr,
      show (s.withRegions rd wr).zmm r = s.zmm r from rfl,
      State.storeMasked512B_mono (t := s.withRegions rd wr) hw rfl h]
    obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; rfl
  | vmovdqu32Load d m | vmovshdupLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load512_widen hc hv]; rfl
  | vbroadcasti32x4 d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
  | vbroadcasti32x4H d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load128_widen hc hv]; rfl
  | zbcst op d a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load64_widen hc hv]; rfl
  | vpbroadcastdZ d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load32_widen hc hv]; rfl
  | zbcstd op d a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load32_widen hc hv]; rfl
  | vpmadd52Load hi d a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load256_widen hc hv]; rfl
  | vmovdqu32Store m r | e5Store m r | e5Store32 m r => exact store512_widen hw h
  | stmxcsr m => exact store32_widen hw h
  | ldmxcsr m =>
    simp only [reduceExec, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    simp only [reduceExec]
    rw [show (s.withRegions rd wr).ea m = s.ea m from rfl, load32_widen hc hv, Option.bind_some]
    split at h <;> [cases h; cases h]
    rename_i hr; simp only [hr, ite_true]; rfl
  | lfence => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | mul r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | imul d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | imul3 d r v => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | popcnt d r => simp only [reduceExec, Option.some.injEq] at h ⊢; subst h; rfl
  | bitScan op d r =>
    simp only [reduceExec, execBitScan] at h ⊢
    cases op with
    | tzcnt => cases h; rfl
    | _ =>
      obtain ⟨hn, h⟩ := Option.ite_none_left_eq_some.mp h
      cases h
      exact ite_eq_right hn
  | shld d r n =>
    simp only [reduceExec, execShld] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, and_self, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | btr d n =>
    simp only [reduceExec, execBtr] at h ⊢
    split at h <;> [skip; cases h]
    rename_i hn
    simp only [hn, ite_true]
    simp only [Option.some.injEq] at h; subst h; rfl
  | mulx hi lo src =>
    simp only [reduceExec, execMulx] at h ⊢
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨b, hb, rfl⟩ := h
      exact ⟨b, readSrc_widen hc hb, rfl⟩
  | adcx d src =>
    simp only [reduceExec, execAdcx] at h ⊢
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨b, hb, c, hc', rfl⟩ := h
      exact ⟨b, readSrc_widen hc hb, c, hc', rfl⟩
  | adox d src =>
    simp only [reduceExec, execAdox] at h ⊢
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨b, hb, c, hc', rfl⟩ := h
      exact ⟨b, readSrc_widen hc hb, c, hc', rfl⟩
  | cmov cc d src =>
    simp only [reduceExec, execCmov] at h ⊢
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨b, hb, c, hc', rfl⟩ := h
      exact ⟨b, readSrc_widen hc hb, c, by cases cc <;> exact hc', by cases c <;> rfl⟩
  | push | pop | subRsp | addRsp | allocDyn | freeDyn | callr | callm =>
    simp only [reduceExec, reduceCtorEq] at h

theorem addrs_withRegions (i : Instr) (s : State) (rd wr : List Region) :
    addrs i (s.withRegions rd wr) = addrs i s := by
  cases i <;> rfl

theorem exec_regions {i : Instr} (h : exec i s = some s') : s'.rd = s.rd ∧ s'.wr = s.wr := (exec_ctx h).2.2

theorem exec_frame {i : Instr} (h : exec i s = some s') : Frame s.wr s.mem s'.mem := by
  cases i with
  | store m r | storeImm m v | vmovqStore m r | kmovqStore m r =>
    simp only [reduceExec, State.store64] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | store32 m r | vmovdStore m r =>
    simp only [reduceExec, State.store32] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | store8 m r | storeImm8 m v =>
    simp only [reduceExec, State.store8] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | store16 m r =>
    simp only [reduceExec, State.store16] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | movdqaStore m r =>
    simp only [reduceExec, State.store128] at h
    split at h <;> [skip; cases h]
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | aluStore op m r => obtain ⟨_, _, _, _, _, ⟨_, hr, hc⟩, rfl⟩ := Taint.execAluStore_some h; exact (Frame.refl _ _).writeW hr _ hc
  | orStoreImm m v => obtain ⟨_, _, _, _, _, ⟨_, hr, hc⟩, rfl⟩ := Taint.execAluStore_some (op := .or) (b := v.signExtend 64) h; exact (Frame.refl _ _).writeW hr _ hc
  | incMem m => obtain ⟨_, _, _, _, _, ⟨_, hr, hc⟩, rfl⟩ := Taint.execIncMem_some h; exact (Frame.refl _ _).writeW hr _ hc
  | decMem m => obtain ⟨_, _, _, _, _, ⟨_, hr, hc⟩, rfl⟩ := Taint.execDecMem_some h; exact (Frame.refl _ _).writeW hr _ hc
  | cmp8 a b | cmpImm16 a v | test8 a v => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | cmpMemImm m v | movupsLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | cmpMem sz m r =>
    cases sz <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨_, _, rfl⟩ := h <;> exact Frame.refl _ _
  | bt32 r n => simp only [reduceExec, execBt32] at h; split at h <;> cases h; exact Frame.refl _ _
  | movdquStore m r | movupsStore m r | vextracti128Store m r _ | evStore128 m r =>
    simp only [reduceExec, State.store128] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | movdquLoad d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | xop op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; cases op <;> exact Frame.refl _ _
  | vop op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.VOp.exec_eq op s]; exact Frame.refl _ _
  | vmovdquLoad len d m | vbinLoad _ len d _ m =>
    cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨_, _, rfl⟩ := h <;>
      exact Frame.refl _ _
  | vmovdquTbl d m n ws | vmovdqu32Tbl d m n ws | movdquTbl d m n ws => simp only [reduceExec] at h; split at h <;> cases h; exact Frame.refl _ _
  | vbroadcasti128 d m | vmovqLoad d m | vpbroadcastqLoad d m | vpbroadcastdLoad d m | vpmovzxbwLoad d m | vinserti128Load d _ m _ =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | vmovdquStore len m r =>
    cases len
    · simp only [reduceExec, State.store128] at h; split at h <;> cases h
      rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
    · simp only [reduceExec, State.store256] at h; split at h <;> cases h
      rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | zop op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.ZOp.exec_eq op s]; exact Frame.refl _ _
  | evMaskAddQ _ d _ _ =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; cases d <;> exact Frame.refl _ _
  | vpcompressw d k r => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | eop op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.EOp.exec_eq op s]; exact Frame.refl _ _
  | e5op op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.E5Op.exec_eq op s]; exact Frame.refl _ _
  | evLoad d m | evMadd52Load _ d _ m | evBroadcastLoad d m | e5InsertLoad d _ m _ | e5Load d m | e5Broadcast d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; cases d <;> exact Frame.refl _ _
  | evStore m r | e5ExtractStore m r _ =>
    simp only [reduceExec, State.store256] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | kLoad k d m | kLoad8 k d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | kStore m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
    have hf := State.storeMasked512_frame h; exact hf
  | kStore8 m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
    have hf := State.storeMasked512B_frame h; exact hf
  | kmovwK d r | kmovwR d r | kxorw d _ r | kop _ | kortestq _ _ =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | epub op d => obtain ⟨_, _, _, _, rfl⟩ := exec_epub h; cases d <;> exact Frame.refl _ _
  | epubLoad op d m => obtain ⟨_, _, _, _, rfl⟩ := exec_epubLoad h; cases d <;> exact Frame.refl _ _
  | kmovqLoad d m | kcmpLoad _ d k a m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | ekop op d k z => obtain ⟨_, _, _, _, rfl⟩ := exec_ekop h; cases d <;> exact Frame.refl _ _
  | emem op d m => obtain ⟨_, _, _, _, rfl⟩ := exec_emem h; cases d <;> exact Frame.refl _ _
  | ememTbl op d m n ws => obtain ⟨_, _, _, _, rfl⟩ := exec_ememTbl h; cases d <;> exact Frame.refl _ _
  | evMaskLoad8 w d k m => obtain ⟨_, _, _, _, rfl⟩ := exec_evMaskLoad8 h; cases d <;> exact Frame.refl _ _
  | evMaskStore8 m k r =>
    obtain ⟨_, h⟩ := exec_evMaskStore8 h
    have hf := State.storeMasked512B_frame h; exact hf
  | vpblendmq d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;>
      exact Frame.refl _ _
  | kBroadcastLoad d k _ | kAddSubBcst _ d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
      obtain ⟨_, _, rfl⟩ := h <;> cases d <;> exact Frame.refl _ _
  | kAddSub _ d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;>
      exact Frame.refl _ _
  | vmovdqu32Load d m | vmovshdupLoad d m | vbroadcasti32x4 d m | zbcst _ d _ m | vpbroadcastdZ d m | zbcstd _ d _ m | vpmadd52Load _ d _ m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | vbroadcasti32x4H d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | vmovdqu32Store m r | e5Store m r | e5Store32 m r =>
    simp only [reduceExec, State.store512] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | stmxcsr m =>
    simp only [reduceExec, State.store32] at h; split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi; exact (Frame.refl _ _).writeW hr _ hc
  | ldmxcsr m =>
    simp only [reduceExec, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h
    split at h <;> cases h; exact Frame.refl _ _
  | lfence => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | mul r => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | imul d r => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | imul3 d r v => simp only [reduceExec, Option.some.injEq] at h; subst h; exact Frame.refl _ _
  | shld d r n => simp only [reduceExec, execShld] at h; split at h <;> cases h; exact Frame.refl _ _
  | bitScan op d r =>
    simp only [reduceExec, execBitScan] at h
    cases op <;> simp only at h <;> (try split at h) <;> cases h <;> exact Frame.refl _ _
  | btr d n => simp only [reduceExec, execBtr] at h; split at h <;> cases h; exact Frame.refl _ _
  | mulx hi lo src =>
    simp only [reduceExec, execMulx] at h; split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact Frame.refl _ _
  | push | pop | subRsp | addRsp | allocDyn | freeDyn | callr | callm =>
    simp only [reduceExec, reduceCtorEq] at h
  | _ => rw [(Taint.exec_nonstore rfl h).2.2.1]; exact Frame.refl _ _

theorem eval_withRegions (c : Cond) (s : State) (rd wr : List Region) :
    eval c (s.withRegions rd wr) = eval c s := by
  cases c <;> rfl

end

/-- Calls and returns change only `rsp` (by 8 each way), and the memory. -/
theorem call_gpr {s s' : State} (h : isa.call s = some s') (r : Reg) :
    s'.gpr r = if r = .rsp then s.gpr .rsp - 8 else s.gpr r := by
  simp only [isa, call, Option.some.injEq] at h; subst h; rfl

theorem ret_gpr {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') (r : Reg) :
    s₂.gpr .rsp = s₁.gpr .rsp ∧ s'.gpr r = if r = .rsp then s₂.gpr .rsp + 8 else s₂.gpr r := by
  simp only [isa, ret] at h; split at h <;> cases h; rename_i hc; exact ⟨hc.1, rfl⟩

theorem ofNat_eight_mul_succ (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) = BitVec.ofNat 64 (8 * n) + 8 := by
  rw [show 8 * (n + 1) = 8 * n + 8 by omega_using [], BitVec.ofNat_add]; rfl

theorem pushRegs_eq (s : State) (rs : List Reg) :
    (pushRegs s rs).rd = s.rd ∧ (pushRegs s rs).wr = s.wr ∧
      (pushRegs s rs).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) ∧
      ∀ r, r ≠ .rsp → (pushRegs s rs).gpr r = s.gpr r := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl, by simp [pushRegs], fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih { s.setReg .rsp (s.gpr .rsp - 8) with
      mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr x) }
    refine ⟨h₁, h₂, ?_, fun r hr => ?_⟩
    · simp only [pushRegs, h₃, List.length_cons, ofNat_eight_mul_succ]
      simp only [State.setReg, ite_true]
      rw [BitVec.sub_sub, BitVec.add_comm]
    · simp only [pushRegs, h₄ r hr]
      simp [State.setReg, hr]

theorem popReg_eq (s : State) (d : Reg) (k : Nat) :
    (popReg s d k).rd = s.rd ∧ (popReg s d k).wr = s.wr ∧
      (popReg s d k).gpr .rsp = s.gpr .rsp + BitVec.ofNat 64 (8 * k) ∧
      ∀ r, r ≠ .rsp → r ≠ d → (popReg s d k).gpr r = s.gpr r := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl, by simp [popReg], fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ((s.setReg d (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp
      (s.gpr .rsp + 8))
    refine ⟨h₁, h₂, ?_, fun r hr hr' => ?_⟩
    · simp only [popReg, h₃, ofNat_eight_mul_succ]
      simp only [State.setReg, ite_true]
      rw [BitVec.add_assoc, BitVec.add_comm (8 : BitVec 64)]
    · simp only [popReg, h₄ r hr hr']
      simp [State.setReg, hr, hr']

theorem pushRegs_withRegions (s : State) (rs : List Reg) (rd wr : List Region) :
    pushRegs (s.withRegions rd wr) rs = (pushRegs s rs).withRegions rd wr := by
  induction rs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact ih { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr x) }

theorem popReg_withRegions (s : State) (d : Reg) (k : Nat) (rd wr : List Region) :
    popReg (s.withRegions rd wr) d k = (popReg s d k).withRegions rd wr := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    exact ih ((s.setReg d (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8))

/-- A frame's push adds its region at the head of `wr`, which ends at the
`rsp` before it, and changes only the registers it clobbers. -/
theorem push_eq {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ f : Region, s₁.rd = s.rd ∧ s₁.wr = f :: s.wr ∧
      (∀ r, Taint.clobbers i r = false → s₁.gpr r = s.gpr r) ∧
      s.gpr .rsp = f.base + BitVec.ofNat 64 f.len := by
  cases isPush h <;> simp only [isa, push] at h
  case push rs =>
    split at h <;> cases h
    obtain ⟨h₁, -, h₃, h₄⟩ := pushRegs_eq s rs
    refine ⟨_, h₁, rfl, fun r hr => h₄ r fun e => ?_, ?_⟩
    · subst e; simp [Taint.clobbers] at hr
    · exact (BitVec.sub_add_cancel _ _).symm
  case subRsp bytes =>
    split at h <;> cases h
    refine ⟨_, rfl, rfl, fun r hr => ?_, (BitVec.sub_add_cancel _ _).symm⟩
    have : r ≠ .rsp := fun e => by subst e; simp [Taint.clobbers] at hr
    simp only [State.setReg, State.setFlags, this, ite_false]
  case allocDyn r tmp max =>
    split at h <;> cases h
    refine ⟨_, rfl, rfl, fun q hq => ?_, ?_⟩
    · simp only [Taint.clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hq
      simp only [State.setReg, State.setFlags, hq.1, hq.2, ite_false]
    · rw [BitVec.add_assoc, show (8 : BitVec 64) + BitVec.ofNat 64 (s.gpr r).toNat =
        BitVec.ofNat 64 ((s.gpr r).toNat + 8) by rw [BitVec.ofNat_add, BitVec.add_comm]; rfl,
        BitVec.sub_add_cancel]

/-- A frame's pop removes the region at the head of `wr`, and leaves `rsp`
at its end; it changes only its register and `rsp`. -/
theorem pop_eq {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    s₂.wr = s₁.wr ∧ s'.rd = s₂.rd ∧ s'.wr = s₂.wr.tail ∧
      (∀ r, r ≠ .rsp → Taint.clobbers j r = false → s'.gpr r = s₂.gpr r) ∧
      s₂.gpr .rsp = s₁.gpr .rsp ∧
      ∃ f : Region, s₁.wr.head? = some f ∧ s'.gpr .rsp = f.base + BitVec.ofNat 64 f.len := by
  cases isPop h <;> simp only [isa, pop] at h
  case pop d k =>
    split at h <;> cases h
    rename_i hc
    obtain ⟨h₁, -, h₃, h₄⟩ := popReg_eq s₂ d k
    refine ⟨hc.2.2.2.1, h₁, rfl, fun r hr hd => h₄ r hr ?_, hc.2.2.1, _, hc.2.2.2.2, ?_⟩
    · intro e; subst e; simp [Taint.clobbers] at hd
    · rw [h₃, hc.2.2.1]
  case addRsp bytes =>
    split at h <;> cases h
    rename_i hc
    refine ⟨hc.2.2.2.2.1, rfl, rfl, fun r hr _ => ?_, hc.2.2.2.1, _, hc.2.2.2.2.2, ?_⟩
    · simp only [State.setReg, addRspFlags, State.setFlags, hr, ite_false]
    · simp only [State.setReg, addRspFlags, State.setFlags, ite_true, hc.2.2.2.1]
  case freeDyn =>
    cases hd : s₁.wr.head? with
    | none => simp only [hd, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hd] at h
      split at h <;> cases h
      rename_i hc
      refine ⟨hc.2.2.1, rfl, rfl, fun r hr _ => ?_, hc.2.1, _, rfl, ?_⟩
      · simp only [State.setReg, hr, ite_false]
      · simp only [State.setReg, ite_true, hc.1, hc.2.1]
        rw [BitVec.add_assoc, show (8 : BitVec 64) + BitVec.ofNat 64 v = BitVec.ofNat 64 (v + 8) by
          rw [BitVec.ofNat_add, BitVec.add_comm]; rfl]

theorem push_widen {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ f, s₁.rd = s.rd ∧ s₁.wr = f :: s.wr ∧ ∀ rd wr,
      isa.push i (s.withRegions rd wr) = some (s₁.withRegions rd (f :: wr)) := by
  cases isPush h <;> simp only [isa, push] at h
  case allocDyn =>
    split at h <;> cases h
    rename_i hc
    exact ⟨_, rfl, rfl, fun rd wr => (ite_eq_left hc).trans rfl⟩
  case push rs =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, (pushRegs_eq s rs).1, rfl, fun rd wr => ?_⟩
    simp only [isa, push, State.withRegions_gpr, ne_eq, hc.1, hc.2.1, hc.2.2, not_false_eq_true,
      and_self, ite_true, pushRegs_withRegions]
    rfl
  case subRsp bytes =>
    split at h <;> cases h
    rename_i hc
    refine ⟨_, rfl, rfl, fun rd wr => ?_⟩
    simp only [isa, push, State.withRegions_gpr, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, and_self, ite_true]
    rfl

theorem pop_widen {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') (rd : List Region)
    {wr : List Region} (hw : wr.head? = s₁.wr.head?) :
    isa.pop j (s₁.withRegions rd wr) (s₂.withRegions rd wr) = some (s'.withRegions rd wr.tail) := by
  cases isPop h <;> simp only [isa, pop] at h
  case pop =>
    split at h <;> cases h
    rename_i hc
    simp only [isa, pop, State.withRegions_gpr, State.withRegions_wr, ne_eq, hw, hc.1, hc.2.1,
      hc.2.2.1, hc.2.2.2.2, and_self, ite_true, not_false_eq_true, popReg_withRegions]
    rfl
  case addRsp =>
    split at h <;> cases h
    rename_i hc
    simp only [isa, pop, State.withRegions_gpr, State.withRegions_wr, hw, hc.1, hc.2.1, hc.2.2.1,
      hc.2.2.2.1, hc.2.2.2.2.2, and_self, ite_true]
    rfl
  case freeDyn =>
    cases hd : s₁.wr.head? with
    | none => simp only [hd, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hd] at h
      split at h <;> cases h
      rename_i hc
      simp only [isa, pop, State.withRegions_gpr, State.withRegions_wr, State.withRegions_mem, hw, hd]
      exact (ite_eq_left ⟨hc.1, hc.2.1, trivial, hc.2.2.2⟩).trans rfl

theorem exec_gpr {i : Instr} {r : Reg} (hi : Taint.clobbers i r = false) {s s' : State}
    (h : exec i s = some s') : s'.gpr r = s.gpr r := by
  cases hd : Taint.dstOf i with
  | some d =>
    have hc : Taint.clobbers i d = true := by cases i <;> cases hd <;> exact beq_self_eq_true _
    refine (Taint.exec_nonstore hd h).2.2.2 r fun h' => ?_
    rw [h', hc] at hi; cases hi
  | none =>
    cases i <;> cases hd
    · simp only [reduceExec, State.store64] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store64] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store32] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store8] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store16] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store8] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · rename_i sz _ _; cases sz <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;>
        obtain ⟨_, _, rfl⟩ := h <;> rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, State.store128] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store128] at h
      split at h <;> [skip; cases h]
      split at h <;> cases h; rfl
    · simp only [reduceExec] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rename_i op; cases op <;> rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rename_i op
      rw [Taint.VOp.exec_eq op s]
    · rename_i len _ _; cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;>
        obtain ⟨_, _, rfl⟩ := h <;> rfl
    · rename_i len _ _; cases len
      · simp only [reduceExec, State.store128] at h; split at h <;> cases h; rfl
      · simp only [reduceExec, State.store256] at h; split at h <;> cases h; rfl
    · simp only [reduceExec] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · rename_i len _ _ _; cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;>
        obtain ⟨_, _, rfl⟩ := h <;> rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rename_i op
      rw [Taint.ZOp.exec_eq op s]
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store512] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rename_i op
      rw [Taint.EOp.exec_eq op s]
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVy_eq]
    · simp only [reduceExec, State.store256] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVy_eq]
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rename_i op
      rw [Taint.E5Op.exec_eq op s]
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVy_eq]
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVz_eq]
    · simp only [reduceExec, State.store256] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVz_eq]
    · simp only [reduceExec, State.store512] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
      rw [Taint.setVz_eq]
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
      obtain ⟨_, rfl⟩ := State.storeMasked512_eq h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
      obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · rename_i _ d _ _
      simp only [reduceExec, Option.some.injEq] at h; subst h; cases d <;> rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · rename_i d k _ _
      cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;> rfl
    · rename_i d k _
      cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
        obtain ⟨_, _, rfl⟩ := h <;> cases d <;> rfl
    · rename_i _ d k _ _
      cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;> rfl
    · rename_i _ d k _ _
      cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
        obtain ⟨_, _, rfl⟩ := h <;> cases d <;> rfl
    · obtain ⟨_, _, _, _, rfl⟩ := exec_epub h; rw [Taint.setVz_eq]
    · obtain ⟨_, _, _, _, rfl⟩ := exec_epubLoad h; rw [Taint.setVz_eq]
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, State.store64] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · obtain ⟨_, _, _, _, rfl⟩ := exec_ekop h; rw [Taint.setVz_eq]
    · obtain ⟨_, _, _, _, rfl⟩ := exec_emem h; rw [Taint.setVz_eq]
    · obtain ⟨_, _, _, _, rfl⟩ := exec_ememTbl h; rw [Taint.setVz_eq]
    · obtain ⟨_, _, _, _, rfl⟩ := exec_evMaskLoad8 h; rw [Taint.setVz_eq]
    · obtain ⟨_, h⟩ := exec_evMaskStore8 h
      obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; rfl
    · simp only [reduceExec, State.store512] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store128] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store32] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h
      split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · rename_i q
      simp only [Taint.clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hi
      simp only [reduceExec, Option.some.injEq] at h; subst h
      exact Taint.execMul_gpr q s hi.1 hi.2
    · simp only [reduceExec, execBt32] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execAluStore_some h; rfl
    · rename_i v; obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execAluStore_some (op := .or) (b := v.signExtend 64) h; rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execIncMem_some h; rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execDecMem_some h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, State.store128] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.some.injEq] at h; subst h; rfl
    · simp only [reduceExec, State.store32] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, State.store64] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, State.store128] at h; split at h <;> cases h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · rename_i hi' lo src
      simp only [Taint.clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hi
      simp only [reduceExec, execMulx] at h; split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h
        exact Taint.mulx_gpr s _ _ hi.1 hi.2
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h
    · simp only [reduceExec, reduceCtorEq] at h

/-- A call and its return restore every register, `rsp` included. -/
theorem call_ret_gpr {s s₁ s₂ s' : State} (hc : isa.call s = some s₁) (hr : isa.ret s₁ s₂ = some s')
    {r : Reg} (hb : s₂.gpr r = s₁.gpr r) : s'.gpr r = s.gpr r := by
  obtain ⟨hsp, h'⟩ := ret_gpr hr r
  rw [h']
  by_cases hrs : r = .rsp
  · subst hrs
    rw [ite_eq_left rfl, hsp, call_gpr hc, ite_eq_left rfl]
    exact BitVec.sub_add_cancel _ _
  · simp only [hrs, ite_false, hb, call_gpr hc]

/-- A frame restores `rsp`. -/
theorem frame_rsp {i j : Instr} {s s₁ s₂ s' : State} (hp : isa.push i s = some s₁)
    (hq : isa.pop j s₁ s₂ = some s') : s'.gpr .rsp = s.gpr .rsp := by
  obtain ⟨f, -, w₁, -, e₁⟩ := push_eq hp
  obtain ⟨-, -, -, -, -, f', h₃, e₃⟩ := pop_eq hq
  rw [w₁, List.head?_cons, Option.some.injEq] at h₃
  rw [e₃, ← h₃, e₁]

/-- A frame restores every register but its push's and its pop's. -/
theorem frame_gpr {i j : Instr} {s s₁ s₂ s' : State} {r : Reg} (hi : Taint.clobbers i r = false)
    (hj : Taint.clobbers j r = false)
    (hp : isa.push i s = some s₁) (hq : isa.pop j s₁ s₂ = some s') (hb : s₂.gpr r = s₁.gpr r) :
    s'.gpr r = s.gpr r := by
  by_cases hrs : r = .rsp
  · subst hrs; exact frame_rsp hp hq
  · obtain ⟨-, -, -, g₁, -⟩ := push_eq hp
    obtain ⟨-, -, -, g₂, -⟩ := pop_eq hq
    rw [g₂ r hrs hj, hb, g₁ r hi]

/-- The permissions of x86-64 states, for the inlining theory
(`Proof/Framework/Inline.lean`). -/
def regionModel : RegionModel isa where
  rd := State.rd
  wr := State.wr
  mem := State.mem
  withRegions := State.withRegions
  rd_with _ _ _ := rfl
  wr_with _ _ _ := rfl
  mem_with _ _ _ := rfl
  with_self _ := rfl
  with_with _ _ _ _ _ := rfl
  exec_regions h := ⟨(exec_regions h).1, (exec_regions h).2, exec_frame h⟩
  exec_widen hc hw h := exec_widen hc hw h
  addrs_with := addrs_withRegions
  eval_with := eval_withRegions
  callAddrs_with _ _ _ := rfl
  retAddrs_with _ _ _ := rfl
  call_widen h := by
    simp only [isa, call, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  ret_widen h := by
    simp only [isa, ret] at h; split at h <;> cases h; rename_i hc
    exact ⟨rfl, rfl, fun _ _ => (ite_eq_left hc).trans rfl⟩
  push_widen := push_widen
  pop_widen h := ⟨(pop_eq h).1, (pop_eq h).2.1, (pop_eq h).2.2.1, fun _ _ hw => pop_widen h _ hw⟩
  icall_widen {i} _ _ _ _ hc h := by
    cases i with
    | callm m => exact load64_widen hc h
    | _ => exact h

theorem execBlock_regions {is : List Instr} {s s' : State} {t : List Leak}
    (h : execBlock isa is s = some (s', t)) : s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame s.wr s.mem s'.mem :=
  regionModel.execBlock_regions h

/-- The permissions never change. -/
theorem Exec.rdwr {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.rd = s.rd ∧ s'.wr = s.wr :=
  regionModel.rdwr h

/-- Code that calls no function changes memory only within the regions it
may write (a call also stores its return address below the stack pointer). -/
theorem Exec.regions {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hn : c.noCalls = true) : s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame s.wr s.mem s'.mem :=
  regionModel.regions h (Code.noFrames_of_noCalls hn) (.inl hn)

/-- Running from a state that permits more memory. -/
theorem Exec.widen {c : Prog isa} {s s' : State} {t : List Leak} {rd wr : List Region}
    (h : Exec isa c s t s') (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) (hw : Covers s.wr wr) :
    Exec isa c (s.withRegions rd wr) t (s'.withRegions rd wr) :=
  regionModel.widen h hc hw

theorem execBlock_gpr {is : List Instr} {r : Reg} (hc : ∀ i ∈ is, Taint.clobbers i r = false)
    {s s' : State} {t : List Leak} (h : execBlock isa is s = some (s', t)) : s'.gpr r = s.gpr r :=
  execBlock_keep (fun s : State => s.gpr r) (fun hi he => exec_gpr hi he) hc h

/-- A register that no instruction writes keeps its value. -/
theorem Exec.gpr {c : Prog isa} {r : Reg} (hc : ∀ i ∈ instrs c, Taint.clobbers i r = false)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') : s'.gpr r = s.gpr r :=
  Exec.keepFrames (fun s : State => s.gpr r) (fun hi he => exec_gpr hi he)
    (fun hi hj hp hq hb => frame_gpr hi hj hp hq hb) hc (.inr fun _ _ _ _ hc hr hb => call_ret_gpr hc hr hb) h

/-- A register that no instruction writes keeps its value, as a
postcondition. -/
theorem WP.gpr {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) {r : Reg}
    (hc : ∀ i ∈ instrs c, Taint.clobbers i r = false) : WP isa c s fun s' => Q s' ∧ s'.gpr r = s.gpr r := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.gpr hc he⟩

/-- Inlining verified code: from a state `s` in which the code's precondition
holds once its permissions are narrowed to `rd` and `wr`, the code
terminates in a state satisfying its postcondition and calling-convention
obligations (both on the narrowed states), which has the permissions of `s`,
differs from it in memory only within `wr`, and keeps every register that no
instruction writes. -/
theorem WP.inline {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} (hpre : k.pre (s.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → abiPreserved s s' → Frame wr s.mem s'.mem →
      (∀ r, (∀ i ∈ instrs c, Taint.clobbers i r = false) → s'.gpr r = s.gpr r) →
      k.post (s.withRegions rd wr) (s'.withRegions rd wr) → Q s')
    (hn : c.noCalls = true := by decide +kernel) : WP isa c s Q :=
  regionModel.wp_narrow (hv _ hpre) hc hw (Code.noFrames_of_noCalls hn) (.inl hn)
    fun _ _ he hr hw hf hp => hQ _ hr hw hp.1 hf (fun _ h => Exec.gpr h he) hp.2

/-- Widening writable regions: code verified against `k` is verified against
a contract `k'` whose states permit writing regions that extend (same bases,
at least as long) the ones `k` permits (`wr s`), reading the same ones, if
`k'` asks nothing more. The code runs as it does from the narrowed state,
with the same trace and result. -/
theorem Verified.widen {c : Prog isa} {k k' : Contract isa} (h : Verified target c k)
    (wr : State → List Region)
    (hpre : ∀ s, k'.pre s → k.pre (s.withRegions s.rd (wr s)))
    (hwr : ∀ s, k'.pre s → List.Forall₂ Region.Prefix (wr s) s.wr)
    (hpost : ∀ s s', k'.pre s →
      k.post (s.withRegions s.rd (wr s)) (s'.withRegions s.rd (wr s)) → k'.post s s')
    (hpub : ∀ s₁ s₂, k'.pre s₁ → k'.pre s₂ → k'.pub s₁ s₂ →
      k.pub (s₁.withRegions s₁.rd (wr s₁)) (s₂.withRegions s₂.rd (wr s₂)))
    (hsat : ∃ s, k'.pre s) : Verified target c k' :=
  regionModel.verified_widen (T := target) (fun _ _ _ _ h => h) h wr hpre hwr hpost hpub hsat

end VG.X86_64
