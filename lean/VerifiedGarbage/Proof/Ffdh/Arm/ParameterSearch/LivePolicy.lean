module

public import VerifiedGarbage.Impl.Ffdh.Arm.GenerateKey
public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterSearch
public import VerifiedGarbage.Proof.EntropyRequest
public import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Controller
public import VerifiedGarbage.Proof.Ffdh.Arm.Output
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.RequestBlocks
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.State
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Packed
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.TerminalMemory
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Bounds
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CallPreserves
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Controller
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Live
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Select
import VerifiedGarbage.Proof.Ffdh.Arm.ZeroBuffer
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Rc2.PairMem


/-! ### `Ffdh.Arm.ParameterSearch.Terminal`, which only this module used -/

section

/-! Terminal results clear both halves of the native attempt and request words. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont VG.Proof.Ffdh.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Controller lowWord)
open VG.Proof.X25519.Arm (Rest)

def terminalMem (m : Mem) (base : BitVec 32) (status : Nat) : Mem :=
  ((((m.writeW (off (State.addr base) 0) (0#32)).writeW (off (State.addr base) 4) (0#32)).writeW
    (off (State.addr base) 24) (0#32)).writeW (off (State.addr base) 28) (0#32)).writeW
    (off (State.addr base) 104) (BitVec.ofNat 32 status)

theorem terminal_ok (s : State) {base : BitVec 32} {status : Nat}
    (h : Controller base s) (bound : status = 1 ∨ status = 3) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterSearch.terminal status)) s fun t =>
      t.mem = terminalMem s.mem base status ∧ Rest [.r10, .r11] s t := by
  refine withRest_all [.r10, .r11] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.terminal VG.Impl.Ffdh.Arm.ParameterSearch.stf terminalMem
  rcases bound with rfl | rfl <;>
    ffrun [controllerAddr h 0 (by decide), controllerAddr h 4 (by decide),
      controllerAddr h 24 (by decide), controllerAddr h 28 (by decide), controllerAddr h 104 (by decide),
      h.space.write (off := 0) (by decide), h.space.write (off := 4) (by decide),
      h.space.write (off := 24) (by decide), h.space.write (off := 28) (by decide),
      h.space.write (off := 104) (by decide)]
  all_goals rfl

theorem terminalMem_frame (m : Mem) (base : BitVec 32) (status : Nat) :
    Frame [⟨State.addr base, 128⟩] m (terminalMem m base status) := by
  unfold terminalMem
  exact (((((Frame.refl _ _).writeW (by simp) _ (Offset.contains_base _ (by decide : 0 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (Offset.contains_base _ (by decide : 4 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (Offset.contains_base _ (by decide : 24 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (Offset.contains_base _ (by decide : 28 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (Offset.contains_base _ (by decide : 104 + 4 ≤ 128) (by decide))

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Exact low and high halves after native terminal and refill writes. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont
open VG.Proof.Ffdh.Arm.KeySearch (lowWord lowWord_store highStore_low highStore_high highWord_store)

theorem terminalMem_low (m : Mem) (base : BitVec 32) (status j : Nat) (hj : j < 16) :
    lowWord (terminalMem m base status) base j =
      if j = 13 then BitVec.ofNat 32 status else if j = 0 ∨ j = 3 then 0 else lowWord m base j := by
  unfold terminalMem
  rw [lowWord_store (i := 13) _ _ _ (by decide) hj,
    highStore_low (i := 3) _ _ _ (by decide) hj,
    lowWord_store (i := 3) _ _ _ (by decide) hj,
    highStore_low (i := 0) _ _ _ (by decide) hj,
    lowWord_store (i := 0) _ _ _ (by decide) hj]
  by_cases h13 : j = 13
  · simp [h13]
  · by_cases h0 : j = 0
    · simp [h0]
    · by_cases h3 : j = 3 <;> simp [h13, h0, h3]

theorem terminalMem_high (m : Mem) (base : BitVec 32) (status j : Nat) (hj : j < 4) :
    (terminalMem m base status).readW (off (State.addr base) (8 * j + 4)) 32 =
      if j = 0 ∨ j = 3 then 0 else m.readW (off (State.addr base) (8 * j + 4)) 32 := by
  unfold terminalMem
  rw [highWord_store (i := 13) _ _ _ (by decide) (by omega_using [hj]),
    highStore_high (i := 3) _ _ _ (by decide) (by omega_using [hj]),
    highWord_store (i := 3) _ _ _ (by decide) (by omega_using [hj]),
    highStore_high (i := 0) _ _ _ (by decide) (by omega_using [hj]),
    highWord_store (i := 0) _ _ _ (by decide) (by omega_using [hj])]
  by_cases h0 : j = 0 <;> by_cases h3 : j = 3 <;> simp [h0, h3]

theorem requestMem_low (m : Mem) (base : BitVec 32) (request j : Nat) (hj : j < 16) :
    lowWord (requestMem m base request) base j =
      if j = 13 then 0 else if j = 3 then BitVec.ofNat 32 request else lowWord m base j := by
  unfold requestMem
  rw [lowWord_store (i := 13) _ _ _ (by decide) hj,
    highStore_low (i := 3) _ _ _ (by decide) hj, lowWord_store (i := 3) _ _ _ (by decide) hj]
  rfl

theorem requestMem_high (m : Mem) (base : BitVec 32) (request j : Nat) (hj : j < 4) :
    (requestMem m base request).readW (off (State.addr base) (8 * j + 4)) 32 =
      if j = 3 then 0 else m.readW (off (State.addr base) (8 * j + 4)) 32 := by
  unfold requestMem
  rw [highWord_store (i := 13) _ _ _ (by decide) (by omega_using [hj]),
    highStore_high (i := 3) _ _ _ (by decide) (by omega_using [hj]),
    highWord_store (i := 3) _ _ _ (by decide) (by omega_using [hj])]
  rfl

theorem requestMem_frame (m : Mem) (base : BitVec 32) (request : Nat) :
    Frame [⟨State.addr base, 128⟩] m (requestMem m base request) := by
  unfold requestMem
  exact (((Frame.refl _ _).writeW (by simp) _ (VG.Offset.contains_base _ (by decide : 24 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (VG.Offset.contains_base _ (by decide : 28 + 4 ≤ 128) (by decide))).writeW
    (by simp) _ (VG.Offset.contains_base _ (by decide : 104 + 4 ≤ 128) (by decide))

theorem word_eq {m m' : Mem} {base : BitVec 32} {j : Nat}
    (low : lowWord m' base j = lowWord m base j)
    (high : m'.readW (off (State.addr base) (8 * j + 4)) 32 =
      m.readW (off (State.addr base) (8 * j + 4)) 32) :
    m'.readW (off (State.addr base) (8 * j)) 64 = m.readW (off (State.addr base) (8 * j)) 64 := by
  rw [VG.Proof.Rc2.Word32.read64_pair, VG.Proof.Rc2.Word32.read64_pair]
  have address : off (State.addr base) (8 * j) + BitVec.ofNat 64 4 = off (State.addr base) (8 * j + 4) := by
    simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address, high, show m'.readW (off (State.addr base) (8 * j)) 32 = _ from low]
  rfl

theorem terminalMem_word (m : Mem) (base : BitVec 32) (status j : Nat) (hj : j < 4) :
    (terminalMem m base status).readW (off (State.addr base) (8 * j)) 64 =
      if j = 0 ∨ j = 3 then 0 else m.readW (off (State.addr base) (8 * j)) 64 := by
  by_cases zero : j = 0 ∨ j = 3
  · rw [ite_eq_left zero]
    exact VG.Proof.Ffdh.Arm.KeySearch.packedWord _ _ _ 0 (by decide)
      (by rw [terminalMem_low _ _ _ _ (by omega_using [hj])]; simp [zero, show j ≠ 13 by omega_using [hj]])
      (by rw [terminalMem_high _ _ _ _ hj]; simp [zero])
  · rw [ite_eq_right zero]
    apply word_eq
    · rw [terminalMem_low _ _ _ _ (by omega_using [hj])]
      simp [zero, show j ≠ 13 by omega_using [hj]]
    · rw [terminalMem_high _ _ _ _ hj, ite_eq_right zero]

theorem requestMem_word (m : Mem) (base : BitVec 32) (request j : Nat) (hj : j < 4)
    (fit : request < 2 ^ 32) :
    (requestMem m base request).readW (off (State.addr base) (8 * j)) 64 =
      if j = 3 then BitVec.ofNat 64 request else m.readW (off (State.addr base) (8 * j)) 64 := by
  by_cases three : j = 3
  · rw [ite_eq_left three]
    exact VG.Proof.Ffdh.Arm.KeySearch.packedWord _ _ _ request fit
      (by rw [requestMem_low _ _ _ _ (by omega_using [hj])]; simp [three])
      (by rw [requestMem_high _ _ _ _ hj]; simp [three])
  · rw [ite_eq_right three]
    apply word_eq
    · rw [requestMem_low _ _ _ _ (by omega_using [hj])]
      simp [three, show j ≠ 13 by omega_using [hj]]
    · rw [requestMem_high _ _ _ _ hj, ite_eq_right three]

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! ### `Ffdh.Arm.ParameterSearch.Outputs`, which the modules that import this one used -/

section

/-! ### `Ffdh.Arm.ParameterSearch.ZeroOutput`, which this module and modules that import it used -/

section

/-! The native retry controller clears rejected or incomplete outputs. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch

open VG VG.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Ffdh.Arm.KeySearch (Controller lowWord)

theorem zeroOutArgs_ok (s : State) {base dst : BitVec 32} {j n : Nat}
    (h : Controller base s) (slot : j < 16)
    (pointer : lowWord s.mem base j = dst) (length : lowWord s.mem base 1 = BitVec.ofNat 32 n) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r0 j,
      VG.Impl.Ffdh.Arm.ParameterSearch.ldf .lr 1, .mov .r2 (.imm 0)]) s fun t =>
      (t.gpr .r0 = dst ∧ t.gpr .lr = BitVec.ofNat 32 n ∧ t.gpr .r2 = 0 ∧ t.mem = s.mem) ∧
      Rest [.r0, .r2, .lr] s t := by
  refine withRest_all [.r0, .r2, .lr] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.ldf lowWord at *
  ffrun [(by omega_using [slot] : 8 * j < 4096), h.addr slot, h.read slot,
    h.addr (by decide : 1 < 16), h.read (by decide : 1 < 16), pointer, length]

theorem zeroOut_ok (s : State) {base dst : BitVec 32} {n : Nat}
    (h : Controller base s) (positive : 0 < n) (fits : n < 2 ^ 32)
    (pointer : lowWord s.mem base 5 = dst) (length : lowWord s.mem base 1 = BitVec.ofNat 32 n)
    (output : VG.Proof.Ffdh.Arm.OutputBuffer dst n s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut) s fun t =>
      Spec.Rsa.bytesAt t.mem (State.addr dst) n = List.replicate n 0 ∧
      Frame [⟨State.addr dst, n⟩] s.mem t.mem ∧ Rest [.r0, .r1, .r2, .lr] s t := by
  rw [VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut, WP.seq_iff]
  refine WP.mono (zeroOutArgs_ok s h (by decide : 5 < 16) pointer length) ?_
  rintro u ⟨⟨ptr, count, zero, mem⟩, restU⟩
  refine WP.mono (zeroBuffer_ok false u positive fits output.fits
    (by rw [restU.wr]; exact output.writable) zero (src := u.gpr .r1) rfl ptr count) ?_
  rintro t ⟨bytes, _, _, frame, rest⟩
  exact ⟨bytes, by rw [mem] at frame; exact frame,
    (restU.mono (by simp)).trans (rest.mono (by simp))⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Clearing an incomplete or exhausted candidate preserves the search and all policy words. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.X25519.Arm

theorem SearchLive.zero_output {p : SearchParams} {used remaining : Nat} {s : State}
    (h : SearchLive p used remaining s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut s fun t =>
      SearchLive p used remaining t ∧
        Spec.Rsa.bytesAt t.mem (State.addr p.c.out) p.c.length = List.replicate p.c.length 0 ∧
        Frame [⟨State.addr p.c.out, p.c.length⟩] s.mem t.mem ∧ Rest [.r0, .r1, .r2, .lr] s t := by
  have pointer := h.saved 5 (by simp [searchSlots])
  have length := h.saved 1 (by simp [searchSlots])
  simp only [searchValues] at pointer length
  have output : VG.Proof.Ffdh.Arm.OutputBuffer p.c.out p.c.length s :=
    ⟨p.c.outputFits, ⟨_, h.buffers.output.2, Region.contains_self _ _⟩⟩
  refine WP.mono (zeroOut_ok s h.buffers.controller (by have := p.width_bounds; omega_using [this])
    (by have := p.width_bounds; omega_using [this]) pointer length output) ?_
  rintro t ⟨bytes, frame, rest⟩
  exact ⟨h.after_call (rest.mono (by simp [searchClobbers])) (frame.mono (by simp [callChanges])),
    bytes, frame, rest⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Terminal and entropy-request policy updates retain the native search's live buffers. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/Request.lean`, which only this module imported.
section

/-! The native refill request is exactly the shared bounded doubling policy. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Controller lowWord)

theorem request_ok {p : SearchParams} {used remaining : Nat} {s : State}
    (h : SearchLive p used remaining s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterSearch.request s fun t =>
      t.mem = requestMem s.mem p.control (parameterRequest p.c.bits (p.c.bytes.length - used)) ∧
        Rest [.r9, .r10, .r11] s t := by
  let available := p.c.bytes.length - used
  let width := p.c.length
  let cap := Spec.Ffdh.parameterEntropy p.c.bits
  let peak := max available (256 * width)
  have widthBound := p.width_bounds
  have capBound := p.entropy_bound
  have tapeBound : p.c.bytes.length ≤ Spec.Ffdh.parameterEntropy p.c.bits := p.tapeBound
  have doubleFits : 2 * peak < 2 ^ 32 := p.policy.double_fits (by omega)
  have availableFits : available < 2 ^ 32 := by have := p.c.tapeCount; omega
  have peakFits : peak < 2 ^ 32 := by omega
  have widthFits : 256 * width < 2 ^ 32 := by dsimp only [width]; omega
  have control := h.buffers.controller
  have tape := h.saved 10 (by simp [searchSlots])
  have length := h.saved 1 (by simp [searchSlots])
  have capacity := h.saved 2 (by simp [searchSlots])
  simp only [searchValues] at tape length capacity
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.request
  rw [WP.seq_iff]
  refine WP.mono (requestHead_ok s control tape length) ?_
  rintro a ⟨⟨leftA, rightA, memA⟩, restA⟩
  refine WP.seq (WP.mono (selectNat_ok true a availableFits widthFits leftA rightA)
    fun c ⟨⟨peakC, memC⟩, restC⟩ => ?_)
  have restSC : Rest [.r9, .r10, .r11] s c :=
    (restA.mono (by simp)).trans (restC.mono (by simp))
  have memSC : c.mem = s.mem := memC.trans memA
  have controlC : Controller p.control c :=
    ⟨control.space.congr restSC.wr, (restSC.gpr .r4 (by simp)).trans control.ptr⟩
  have capC : lowWord c.mem p.control 2 = BitVec.ofNat 32 cap := by rw [memSC]; exact capacity
  rw [WP.seq_iff]
  refine WP.mono (requestDouble_ok c controlC peakC capC) ?_
  rintro d ⟨⟨leftD, rightD, memD⟩, restD⟩
  refine WP.seq (WP.mono (selectNat_ok false d doubleFits p.entropy_fits leftD rightD)
    fun f ⟨⟨requestF, memF⟩, restF⟩ => ?_)
  have restSF : Rest [.r9, .r10, .r11] s f :=
    (restSC.trans (restD.mono (by simp))).trans (restF.mono (by simp))
  have memSF : f.mem = s.mem := memF.trans (memD.trans memSC)
  have controlF : Controller p.control f :=
    ⟨control.space.congr restSF.wr, (restSF.gpr .r4 (by simp)).trans control.ptr⟩
  refine WP.mono (requestStore_ok f controlF requestF) ?_
  rintro t ⟨memT, restT⟩
  exact ⟨by rw [memT, memSF]; rfl, restSF.trans (restT.mono (by simp))⟩

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (lowWord)

theorem SearchLive.terminal {p : SearchParams} {used remaining status : Nat} {s : State}
    (h : SearchLive p used remaining s) (bound : status = 1 ∨ status = 3) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterSearch.terminal status)) s fun t =>
      SearchLive p used 0 t ∧ lowWord t.mem p.control 13 = BitVec.ofNat 32 status ∧
        t.mem.readW (off (State.addr p.control) 24) 64 = 0 ∧
        Frame [⟨State.addr p.control, 128⟩] s.mem t.mem ∧ Rest [.r10, .r11] s t := by
  refine WP.mono (terminal_ok s h.buffers.controller bound) ?_
  rintro t ⟨mem, rest⟩
  have frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem := by
    rw [mem]; exact terminalMem_frame _ _ _
  have live : SearchLive p used 0 t := by
    refine SearchLive.after_control (nextUsed := used) (nextRemaining := 0) h (by decide) frame rest h.usedBound (Nat.zero_le _) ?_ ?_ ?_ ?_
    · have address : off (State.addr p.control) (8 * 0) = State.addr p.control := by simp [off]
      rw [← address, mem, terminalMem_word _ _ _ 0 (by decide)]
      rfl
    · rw [mem, terminalMem_word _ _ _ 1 (by decide)]
      exact h.width
    · rw [mem, terminalMem_word _ _ _ 2 (by decide)]
      exact h.entropy
    · intro j member
      have bounds : j < 16 ∧ j ≠ 13 ∧ ¬ (j = 0 ∨ j = 3) := by
        simp only [searchSlots, List.mem_cons, List.not_mem_nil, or_false] at member
        omega_using [member]
      rw [mem, terminalMem_low _ _ _ j bounds.1, ite_eq_right bounds.2.1, ite_eq_right bounds.2.2]
      exact h.saved j member
  refine ⟨live, ?_, ?_, frame, rest⟩
  · rw [mem, terminalMem_low _ _ _ 13 (by decide)]
    rfl
  · rw [mem]
    exact terminalMem_word s.mem p.control status 3 (by decide)

theorem SearchLive.request {p : SearchParams} {used remaining : Nat} {s : State}
    (h : SearchLive p used remaining s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterSearch.request s fun t =>
      SearchLive p used remaining t ∧ lowWord t.mem p.control 13 = 0 ∧
        t.mem.readW (off (State.addr p.control) 24) 64 =
          BitVec.ofNat 64 (parameterRequest p.c.bits (p.c.bytes.length - used)) ∧
        Frame [⟨State.addr p.control, 128⟩] s.mem t.mem ∧ Rest [.r9, .r10, .r11] s t := by
  let request := parameterRequest p.c.bits (p.c.bytes.length - used)
  have fit : request < 2 ^ 32 := Nat.lt_of_le_of_lt p.policy.request_bounds.2 p.entropy_fits
  refine WP.mono (request_ok h) ?_
  rintro t ⟨mem, rest⟩
  have frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem := by
    rw [mem]; exact requestMem_frame _ _ _
  have live : SearchLive p used remaining t := by
    refine SearchLive.after_control (nextUsed := used) (nextRemaining := remaining) h (by decide) frame rest h.usedBound h.remainingBound ?_ ?_ ?_ ?_
    · have address : off (State.addr p.control) (8 * 0) = State.addr p.control := by simp [off]
      rw [← address, mem, requestMem_word _ _ _ 0 (by decide) fit]
      rw [address]
      exact h.counter
    · rw [mem, requestMem_word _ _ _ 1 (by decide) fit]
      exact h.width
    · rw [mem, requestMem_word _ _ _ 2 (by decide) fit]
      exact h.entropy
    · intro j member
      have bounds : j < 16 ∧ j ≠ 13 ∧ j ≠ 3 := by
        simp only [searchSlots, List.mem_cons, List.not_mem_nil, or_false] at member
        omega_using [member]
      rw [mem, requestMem_low _ _ _ j bounds.1, ite_eq_right bounds.2.1, ite_eq_right bounds.2.2]
      exact h.saved j member
  refine ⟨live, ?_, ?_, frame, rest⟩
  · rw [mem, requestMem_low _ _ _ 13 (by decide)]
    rfl
  · rw [mem]
    exact requestMem_word s.mem p.control request 3 (by decide) fit

end VG.Proof.Ffdh.Arm.ParameterSearch
