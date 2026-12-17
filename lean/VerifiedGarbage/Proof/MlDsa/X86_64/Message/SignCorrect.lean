module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.FrameAlloc
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Layout
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.MlKem.X86_64.Wp

/-! ### `MlDsa.X86_64.Message.Entry`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86-64, `sign_message` and `verify_message`: the frame

Untrusted: everything here is checked by Lean. The frame's allocation, the
stores in it of nine registers (`rs`) holding the key, `msg`, `msg_len`,
`ctx`, `ctx_len`, `sig`, `rnd`, `scratch` and 0, then the store of `ctx_len`
after the 0, give `Ctx` (`entry_ok`); a frame whose body keeps `Ctx` returns with the permissions,
`rsp` and callee-saved registers of entry (`frame_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Spec.Sha3 (bytesAt)

/-- The values stored in the frame, the first at `SP + 64`. -/
def Lay.vals (L : Lay) : List (BitVec 64) := [L.key, L.msg, L.len, L.ctx, L.ctxLen, L.sig, L.rnd, L.scr, 0]

theorem frame_base (B : Addr) : B + BitVec.ofNat 64 240 - BitVec.ofNat 64 72 = B + BitVec.ofNat 64 168 := by
  rw [Offset.sub_ofNat_eq _ (a := 72) (b := 240) (by decide), BitVec.add_sub_cancel]

theorem setWidth8 (x : BitVec 64) (_h : x.toNat < 256) : x.setWidth 8 = BitVec.ofNat 8 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! The states the frame's allocation and release leave (`allocState`, `freeState`). -/

theorem allocU_rsp (b : Nat) (s : State) : (allocState b s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 b := by
  simp [allocState, State.setReg, State.setFlags]

theorem allocU_syms (b : Nat) (s : State) : (allocState b s).syms = s.syms := by
  simp [allocState, State.setReg, State.setFlags]

theorem freeU_rsp (b : Nat) (t : State) :
    (freeState b t.undefFlags).gpr .rsp = t.gpr .rsp + BitVec.ofNat 64 b := by
  simp [freeState, State.undefFlags, State.setReg, State.setFlags]

theorem freeU_gpr (b : Nat) (t : State) {r : Reg} (h : r ≠ .rsp) : (freeState b t.undefFlags).gpr r = t.gpr r := by
  simp [freeState, State.undefFlags, State.setReg, State.setFlags, h]

theorem freeU_mxcsr (b : Nat) (t : State) : (freeState b t.undefFlags).mxcsr = t.mxcsr := by
  simp [freeState, State.undefFlags, State.setReg, State.setFlags]

/-- The stores of `saveRegs rs` from `t`, whose writable regions hold the
`8 * rs.length` bytes at `rsp`, write only those bytes, `rs[j]` at
`rsp + 8 (rs.length - 1 - j)`, where a push of `rs` would leave it. -/
theorem saveRegs_wp : ∀ (rs : List Reg) (t : State) {is : List Instr} {Q : State → Prop},
    8 * rs.length ≤ 4096 →
    (∀ k, k < rs.length → InRegions t.wr (t.gpr .rsp + BitVec.ofNat 64 (8 * k)) 8) →
    (∀ m, Frame [⟨t.gpr .rsp, 8 * rs.length⟩] t.mem m →
      (∀ j (hj : j < rs.length),
        m.readW (t.gpr .rsp + BitVec.ofNat 64 (8 * (rs.length - 1 - j))) 64 = t.gpr rs[j]) →
      WP isa (.block is) { t with mem := m } Q) →
    WP isa (.block (saveRegs rs ++ is)) t Q
  | [], t, _, _, _, _, k => k t.mem (Frame.refl _ _) fun _ hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, t, is, Q, hn, hin, k => by
    simp only [List.length_cons] at hn hin k
    have hx := hin xs.length (Nat.lt_succ_self _)
    refine WP.block_cons_iff.mpr ⟨{ t with mem := t.mem.writeW (t.gpr .rsp + BitVec.ofNat 64 (8 * xs.length)) (t.gpr x) },
      ?_, ?_⟩
    · show t.store64 (t.ea (stk (8 * xs.length))) (t.gpr x) = _
      rw [ea_stk, State.store64]; exact ite_eq_left hx
    · refine saveRegs_wp xs _ (by omega) (fun j hj => hin j (by omega)) fun m fm hs => k m ?_ ?_
      · have f1 : Frame [⟨t.gpr .rsp, 8 * (xs.length + 1)⟩] t.mem
            (t.mem.writeW (t.gpr .rsp + BitVec.ofNat 64 (8 * xs.length)) (t.gpr x)) :=
          (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))
        exact f1.trans (fm.sub fun r hr => ⟨_, List.mem_singleton_self _, by
          simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega)⟩)
      · intro j hj
        cases j with
        | zero =>
          rw [show xs.length + 1 - 1 - 0 = xs.length by omega, List.getElem_cons_zero]
          rw [fm.readW (r := ⟨t.gpr .rsp + BitVec.ofNat 64 (8 * xs.length), 8⟩) (Region.contains_self _ _)
            (fun r hr => by
              simp only [List.mem_singleton] at hr; subst hr
              exact Offset.disjoint_base _ (Nat.le_refl _) (by omega)) (by decide)]
          exact Mem.readW_writeW_self64 _ _ _
        | succ j =>
          rw [show xs.length + 1 - 1 - (j + 1) = xs.length - 1 - j by omega, List.getElem_cons_succ]
          exact hs j (by omega)

/-- After the stores of the registers `rs` holding `L.vals`, in the frame of
`72` bytes, and the store of `ctx_len`: `Ctx`. -/
theorem entry_ok {L : Lay} (hL : L.Ok) {rs : List Reg} (hlen : rs.length = 9) (hrs : .rsp ∉ rs) {s : State}
    (hsp : s.gpr .rsp = L.B + BitVec.ofNat 64 240) (hrd : s.rd = L.rd) (hwr : s.wr = L.wr)
    (hv : ∀ j (hj : j < 9), s.gpr (rs[j]'(by omega_using [hlen, hj])) = L.vals[j]'(by simp [Lay.vals]; omega_using [hj]))
    (h8 : s.gpr .r8 = L.ctxLen) :
    WP isa (.block (saveRegs rs ++ setHdr)) (allocState 72 s) fun t => Ctx L s.gpr s.mxcsr s.mem t ∧
      t.wr = (allocState 72 s).wr ∧ t.gpr .rsp = (allocState 72 s).gpr .rsp := by
  have hrsp : (allocState 72 s).gpr .rsp = L.SP := by
    rw [allocU_rsp, hsp]; exact frame_base L.B
  have hwr' : (allocState 72 s).wr = L.FR :: L.wr := by
    simp only [allocState]; rw [hsp, hwr]; exact congrArg (· :: L.wr) (congrArg (Region.mk · 72) (frame_base L.B))
  have ham : (allocState 72 s).mem = s.mem := by simp [allocState, State.setReg, State.setFlags]
  have hard : (allocState 72 s).rd = s.rd := by simp [allocState, State.setReg, State.setFlags]
  have hamx : (allocState 72 s).mxcsr = s.mxcsr := by simp [allocState, State.setReg, State.setFlags]
  have hag : ∀ r, r ≠ .rsp → (allocState 72 s).gpr r = s.gpr r := fun r h => by
    simp [allocState, State.setReg, State.setFlags, h]
  refine saveRegs_wp rs _ (by rw [hlen]; decide) (fun k hk =>
    ⟨L.FR, by rw [hwr']; exact List.mem_cons_self .., by
      rw [hrsp]; exact Offset.contains_base _ (by omega_using [hk, hlen]) (by omega_using [hk, hlen])⟩)
    fun m hf hw => ?_
  have hslot : ∀ j (hj : j < 9), m.readW (L.SP + BitVec.ofNat 64 (64 - 8 * j)) 64 =
      L.vals[j]'(by simp [Lay.vals]; omega_using [hj]) := fun j hj => by
    have h1 := hw j (by omega_using [hlen, hj])
    rw [hag _ (fun e => hrs (e ▸ List.getElem_mem _)), hrsp,
      show 8 * (rs.length - 1 - j) = 64 - 8 * j by omega_using [hlen, hj]] at h1
    rw [h1]; exact hv j hj
  rw [hrsp, hlen] at hf
  generalize hu : ({ allocState 72 s with mem := m } : State) = u
  have hurd : u.rd = L.rd := by rw [← hu]; exact hard.trans hrd
  have huwr : u.wr = L.FR :: L.wr := by rw [← hu]; exact hwr'
  have husp : u.gpr .rsp = L.SP := by rw [← hu]; exact hrsp
  have hug : ∀ r, r ≠ .rsp → u.gpr r = s.gpr r := fun r h => by rw [← hu]; exact hag r h
  have humx : u.mxcsr = s.mxcsr := by rw [← hu]; exact hamx
  have hum : u.mem = m := by rw [← hu]
  rw [hwr', hrsp, ← huwr, ← husp]
  have hin : InRegions u.wr (L.SP + BitVec.ofNat 64 1) 1 :=
    ⟨L.FR, by rw [huwr]; simp, Offset.contains_base _ (by omega_using []) (by omega_using [])⟩
  have h8' : u.gpr .r8 = L.ctxLen := by rw [hug _ (by decide), h8]
  apply WP.of_runBlock
  simp only [setHdr, fHdr, runBlock_cons, runStep_some, runBlock_nil, exec, State.store8, ea_stk, husp,
    Nat.reduceAdd, hin, ite_true, Option.some.injEq, exists_eq_left', h8', hum,
    setWidth8 _ hL.ctxLt]
  -- The memory after the store.
  generalize hm : m.writeW (L.SP + BitVec.ofNat 64 1) (BitVec.ofNat 8 L.ctxLen.toNat) = m'
  have hsep : ∀ j (hj : j < 8), m'.readW (L.SP + BitVec.ofNat 64 (64 - 8 * j)) 64 =
      m.readW (L.SP + BitVec.ofNat 64 (64 - 8 * j)) 64 := fun j hj => by
    rw [← hm]
    exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hj]) (by omega_using []) (by omega_using [])) (by decide)
  refine ⟨⟨by simp [hurd], by simp [huwr], by simp [husp], fun r hr hr' => by simp [hug r hr'], by simp [humx],
    (hsep 7 (by omega_using [])).trans (hslot 7 (by omega_using [])), (hsep 6 (by omega_using [])).trans (hslot 6 (by omega_using [])),
    (hsep 5 (by omega_using [])).trans (hslot 5 (by omega_using [])), (hsep 4 (by omega_using [])).trans (hslot 4 (by omega_using [])),
    (hsep 3 (by omega_using [])).trans (hslot 3 (by omega_using [])), (hsep 2 (by omega_using [])).trans (hslot 2 (by omega_using [])),
    (hsep 1 (by omega_using [])).trans (hslot 1 (by omega_using [])), (hsep 0 (by omega_using [])).trans (hslot 0 (by omega_using [])), ?_, ?_⟩,
    trivial, trivial⟩
  · -- The two bytes: the low byte of the stored 0, and `ctx_len`.
    have h0 := hslot 8 (by omega_using [])
    simp only [Lay.vals, Nat.reduceMul, Nat.sub_self, BitVec.add_zero] at h0
    have b0 : m L.SP = 0 := by
      have := Mem.extractLsb'_read m L.SP (n := 8) (j := 0) (by omega_using [])
      simp only [BitVec.add_zero, Nat.mul_zero] at this
      rw [← this]
      have e : m.read L.SP 8 = m.readW L.SP 64 := by
        simp only [Mem.readW]; rfl
      rw [e, h0]; rfl
    rw [← hm]
    simp only [bytesAt, List.range, List.range.loop, List.map_cons, List.map_nil, BitVec.add_zero]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
    · rw [Mem.writeW, Mem.write_apply (by
        rw [Offset.toNat_sub_add _ _ (by decide), BitVec.sub_self]; simp)]
      exact b0
    · simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.reduceDiv, Nat.lt_add_one,
        ite_true]
      ext i hi
      simp
  · show Frame [L.XS, L.STK] s.mem m'
    rw [← hm]
    have hf1 : Frame [L.STK] s.mem m := by
      rw [← ham]
      refine Frame.sub hf fun r hr => ?_
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨L.STK, by simp, ?_⟩
      exact hL.stk_sub (by omega_using [])
    have hf2 : Frame [L.STK] s.mem (m.writeW (L.SP + 1#64) (BitVec.ofNat 8 L.ctxLen.toNat)) :=
      hf1.writeW (List.mem_singleton_self _) _ (by
        rw [Lay.SP, add_add]; exact hL.stk_sub (d := 168 + 1) (n := 1) (by decide) _ (Region.contains_self _ _))
    exact hf2.mono fun r hr => by simp at hr ⊢; exact .inr hr

end VG.Proof.MlDsa.X86_64.Message

end

end

/-!
# ML-DSA on x86-64, `sign_message`: correctness

Untrusted: everything here is checked by Lean. From a state satisfying
`signMessageContract p X86_64.abi 272`, `signMessage n c p` returns 2 if
the context string is longer than 255 bytes; otherwise it computes `μ` of
the formatted message and calls the signing function on `μ` `c`, which
gives the signature of `ML-DSA.Sign_internal` on the formatted message
(`signMessage_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlKem.X86_64 (Keep WP.keep)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The branch on `ctx_len` -/

theorem wp_ite_t {c : isa.Cond} {th el : Prog isa} {s : State} {Q : State → Prop}
    (hc : isa.eval c s = some true) (h : WP isa th s Q) : WP isa (.ite c th el) s Q :=
  let ⟨_, _, e, q⟩ := h; ⟨_, _, .iteT hc e, q⟩

theorem wp_ite_f {c : isa.Cond} {th el : Prog isa} {s : State} {Q : State → Prop}
    (hc : isa.eval c s = some false) (h : WP isa el s Q) : WP isa (.ite c th el) s Q :=
  let ⟨_, _, e, q⟩ := h; ⟨_, _, .iteF hc e, q⟩

/-- `cmp r8, 256`. -/
theorem cmp_ok (s : State) :
    WP isa (.block [.alu .cmp .r8 (.imm 256)]) s fun s1 => s1.gpr = s.gpr ∧ s1.mem = s.mem ∧
      s1.rd = s.rd ∧ s1.wr = s.wr ∧ s1.mxcsr = s.mxcsr ∧
      isa.eval .b s1 = some (decide ((s.gpr .r8).toNat < 256)) := by
  xrun [show BitVec.signExtend 64 (256 : BitVec 32) = 256 by decide]
  exact ⟨rfl, rfl⟩

/-! ## Before the frame -/

theorem stackArgAddr0 (s : State) : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := rfl

/-- `sig` to `r10`, `scratch` to `r11`, 0 to `rax`. -/
theorem signMov_ok {p : Params} {prep : Bool} {s s1 : State} (h : SPre p prep s) (hg : s1.gpr = s.gpr) (hm : s1.mem = s.mem)
    (hrd : s1.rd = s.rd) :
    WP isa (.block [.mov .r10 (.mem (stk 8)), .mov .r11 (.mem (stk 16)), .mov32 .rax (.imm 0)]) s1 fun s2 =>
      (s2.gpr .r10 = stackArg s 0 ∧ s2.gpr .r11 = stackArg s 1 ∧ s2.gpr .rax = 0 ∧ s2.mem = s.mem ∧
        s2.mxcsr = s1.mxcsr) ∧ Keep [.r10, .r11, .rax] s1 s2 := by
  have hin : ∀ d, d + 8 ≤ 16 → InRegions (s1.rd ++ s1.wr) (s1.gpr .rsp + BitVec.ofNat 64 (8 + d)) 8 := by
    intro d hd
    refine ⟨rArgs s, by simp [hrd, h.rd], ?_⟩
    rw [hg, ← add_add, ← stackArgAddr0]
    exact Offset.contains_base _ hd (by omega_using [hd])
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  have h8 := hin 0 (by omega_using [])
  have h16 := hin 8 (by omega_using [])
  simp only [Nat.add_zero, Nat.reduceAdd] at h8 h16
  xrun [ea_stk, h8, h16, RegUpd.mxcsr_setReg]
  rw [hm, hg]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The function -/

theorem cs_tmp : ∀ r ∈ calleeSaved, r ∉ [Reg.r10, .r11, .rax] := by decide

/-- The arguments of `signRegs`, pushed. -/
theorem signRegs_vals {p : Params} {prep : Bool} {ys : List Addr} {s s2 : State} (hk : ∀ r, r ∉ [Reg.r10, .r11, .rax] → s2.gpr r = s.gpr r)
    (h10 : s2.gpr .r10 = stackArg s 0) (h11 : s2.gpr .r11 = stackArg s 1) (hax : s2.gpr .rax = 0) :
    ∀ j (hj : j < 9), s2.gpr (signRegs[j]'(by simp [signRegs]; omega_using [hj])) =
      (slay p prep s ys).vals[j]'(by simp [Lay.vals]; omega_using [hj]) := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega_using [hj]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [signRegs, Lay.vals, slay, List.getElem_cons_zero, List.getElem_cons_succ, h10, h11, hax] <;>
    exact hk _ (by decide)

/-- The postcondition of `signMessageContract` and `preparedSignMessageContract`, spelled out. -/
def SPost (p : Params) (s s' : State) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat) (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat) with
  | none => (s'.gpr .rax).setWidth 32 = 2 ∧
    bytesAt s'.mem (stackArg s 0) p.sigLen = bytesAt s.mem (stackArg s 0) p.sigLen
  | some M' =>
    Outcome (fun b => signInternal p b (bytesAt s.mem (s.gpr .rdi) p.skLen) M' (bytesAt s.mem (s.gpr .r9) 32))
      ((s'.gpr .rax).setWidth 32) (bytesAt s'.mem (stackArg s 0) p.sigLen)

/-- The bytes of a region apart from a frame are what they were once the
frame's bytes are lost. -/
private theorem bytes_lost {F : Region} {m m' : Mem} (f : Frame [F] m m') {p : Addr} {n : Nat}
    (hd : (⟨p, n⟩ : Region).Disjoint F) : bytesAt m' p n = bytesAt m p n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => lost_byte f hd (List.mem_range.mp hi)

theorem signMessage_wp {p : Params} {prep : Bool} {N : List String} {n : String} {c : Prog isa} (hS : SignFn p N c)
    (hp : p ∈ params) {s : State} (h : SPre p prep s) :
    WP isa (signMessage n c p (flagOf prep)) s fun s' => abiPreserved s s' ∧ SPost p s s' := by
  have hK := keyLen_ge hp prep
  unfold signMessage top
  refine WP.seq (WP.mono (cmp_ok s) fun s1 ⟨hg1, hm1, hrd1, hwr1, hx1, hc1⟩ => ?_)
  by_cases h8 : (s.gpr .r8).toNat < 256
  · rw [decide_eq_true h8] at hc1
    refine wp_ite_t hc1 (WP.seq (WP.mono (signMov_ok h hg1 hm1 hrd1) fun s2 ⟨⟨h10, h11, hax, hm2, hx2⟩, k2⟩ => ?_))
    have hL := slay_ok (prep := prep) hp h h8
    have hg2 : ∀ r, r ∉ [Reg.r10, .r11, .rax] → s2.gpr r = s.gpr r := fun r hr => (k2.gpr hr).trans (by rw [hg1])
    have hsp2 : s2.gpr .rsp = (slay p prep s).B + BitVec.ofNat 64 240 := by
      rw [hg2 _ (by decide), slay_B]
    have hn : 72 ≤ (s2.gpr .rsp).toNat := by
      rw [hg2 _ (by decide)]; have := h.sp; omega_using [this]
    refine sub_frame_ok (by decide) hn ?_
    refine WP.seq (WP.mono (entry_ok hL rfl (by decide) hsp2 (k2.2.1.trans hrd1) (k2.2.2.trans hwr1)
      (signRegs_vals hg2 h10 h11 hax) (hg2 _ (by decide)))
      fun t ⟨hc, htw, htsp⟩ => ?_)
    have wtr : Within ⟨(slay p prep s).key + BitVec.ofNat 64 64, 64⟩ (slay p prep s).KEY :=
      within_off _ (show 64 + 64 ≤ keyLen p prep by omega_using [hK])
    refine WP.seq (WP.mono (muHash_ok hL rfl hc (tr := .slotOff fKey 64) (by decide)
      (fun t' hc' => by rw [hc'.slotOff, fKey, hc'.pKey]) ⟨_, List.mem_append_left _ hL.inKey, wtr⟩
      ((hL.xKey.symm.sub_left wtr.sub).sub_right (Region.sub_prefix (by decide : 200 ≤ 1024)))
      ((hL.xKey.symm.sub_left wtr.sub).sub_right (Offset.sub_base _ (by decide : 200 + 640 ≤ 1024)))
      ((hL.stk0_r hL.kKey (n := 168) (by decide)).sub_right wtr.sub))
      fun t₁ ⟨hc₁, hf₁, hμ⟩ => ?_)
    refine WP.mono (signCall_ok hS hp h h8 hc₁ hm2.symm) fun s' ⟨hrd', hwr', hsp', hcs', hx', hf', hq⟩ => ?_
    have hm₀ : s2.mem = s.mem := hm2
    refine ⟨by rw [hsp', hc₁.rsp, ← htsp, hc.rsp], by rw [hwr', hc₁.wr, ← htw, hc.wr], fun m uk fm => ?_⟩
    -- The pop loses the frame's 72 bytes, in the stack below `rsp`, apart from
    -- the signature and the return address.
    rw [hg2 .rsp (by decide)] at fm
    obtain hF : Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 72, 72⟩ (rStk s 272) :=
      Offset.sub_below _ (by decide) (by decide)
    dsimp only
    refine ⟨?_, ?_⟩
    · -- The calling convention.
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · by_cases hr' : r = .rsp
        · subst hr'
          rw [freeU_rsp, hsp', hc₁.rsp, Lay.SP, add_add, show 168 + 72 = 240 from rfl, slay_B]
        · rw [freeU_gpr _ _ hr', hcs' r hr, hc₁.cs r hr hr', hg2 r (cs_tmp r hr)]
      · have dS : (rRet s).Disjoint (slay p prep s).STK :=
          slay_stk p prep s ▸ Offset.base_disjoint_below (s.gpr .rsp) (by decide)
        rw [fm.readW (r := rRet s) (Region.contains_self _ _) (fun r hr => by
            rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint_below (s.gpr .rsp) (by decide)) (by decide),
          hf'.readW (r := rRet s) (Region.contains_self _ _) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact h.retSig
            · exact h.retScr.sub_right (scrMu_sub p s)
            · exact dS.sub_right (Region.sub_prefix (Nat.le_add_right_of_le (by decide)))) (by decide),
          hc₁.frame.readW (r := rRet s) (Region.contains_self _ _) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact h.retScr.sub_right (slay_X p prep s).sub
            · exact dS) (by decide), hm₀]
      · rw [freeU_mxcsr, hx', hc₁.mx, hx2, hx1]
    · unfold SPost
      rw [bytes_lost fm (h.stkSig.symm.sub_right hF)]
      rw [formatMessage_some (by rw [Proof.MlKem.bytesAt_length]; exact h8)]
      simp only [signInternal, messageRep, skTr]
      have ek : bytesAt t₁.mem (s.gpr .rdi) p.skLen = bytesAt s.mem (s.gpr .rdi) p.skLen := by
        rw [hc₁.bytesAt_eq (p := s.gpr .rdi) (n := p.skLen) (hL.xKey.sub_right (Region.sub_prefix hK.2.2))
          (hL.kKey.sub_right (Region.sub_prefix hK.2.2)) (by have := h.nSk; omega_using [hK]), hm₀]
      have er : bytesAt t₁.mem (s.gpr .r9) 32 = bytesAt s.mem (s.gpr .r9) 32 := by
        rw [hc₁.bytesAt_eq (p := s.gpr .r9) (n := 32) (h.rndScr.symm.sub_left (slay_X p prep s).sub) h.kRnd (by decide), hm₀]
      have etr : bytesAt t.mem ((slay p prep s).key + BitVec.ofNat 64 64) 64 =
          ((bytesAt s.mem (s.gpr .rdi) p.skLen).drop 64).take 64 := by
        rw [hc.bytesAt_eq (hL.xKey.sub_right wtr.sub) (hL.kKey.sub_right wtr.sub) (by decide), hm₀,
          Proof.MlKem.bytesAt_slice _ _ (show 64 + 64 ≤ p.skLen by have := skLen_ge hp; omega_using [this])]
        rfl
      rw [ek, er, hμ, etr, hm₀] at hq
      simp only [hdrBytes, Proof.MlKem.bytesAt_length, List.append_assoc] at hq ⊢
      exact hq
  · rw [decide_eq_false h8] at hc1
    refine wp_ite_f hc1 ?_
    xrun [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl]
    refine ⟨⟨fun r hr => ?_, by rw [RegUpd.mem_setReg, hm1], by rw [RegUpd.mxcsr_setReg, hx1]⟩, ?_⟩
    · rw [RegUpd.gpr_setReg_of_ne _ _ (fun e => by subst e; revert hr; decide), hg1]
    · unfold SPost
      rw [formatMessage_none (by rw [Proof.MlKem.bytesAt_length]; omega_using [h8])]
      exact ⟨rfl, by rw [RegUpd.mem_setReg, hm1]⟩

theorem sPost_of {p : Params} {s s' : State} (h : SPost p s s') : (signMessageContract p X86_64.abi 272).post s s' := by
  sig_post [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range, List.range.loop]
  exact h

theorem sPostP_of {p : Params} {s s' : State} (h : SPost p s s') :
    (preparedSignMessageContract p X86_64.abi 272).post s s' := by
  sig_post [preparedSignMessageContract, preparedSignMessageSig, X86_64.abi, X86_64.argRegs, List.range,
    List.range.loop]
  exact h

end VG.Proof.MlDsa.X86_64.Message
