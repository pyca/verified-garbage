module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
public import VerifiedGarbage.Proof.SlhDsa.Arm.Contracts
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Impl.SlhDsa.Arm.Wots
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: `WotsChain` builds on it; keeping the calls and the setup here keeps each module's proofs small.

/-!
# SLH-DSA on ARMv7: `wotsLeaves4`, its calls of `thash4`, prologue and setup

As on AArch64 (`Proof/SlhDsa/AArch64/WotsBase.lean`): the parameter sets the
code is built for (`Sz`); a call of an implementation `T` of `thash4`
(`Thash4Impl`) on four lanes of `stride` bytes at `scratch + o`, with `work`
at `scratch` (`t4call_ok`, by `WP.callCalls`: `thash4` calls the
permutation, and has no frames): each output, at `n + 32` in its lane, is
the family's tweakable hash of its message, with the key the first `n` bytes
of lane 0, and the memory changes only in the outputs and
`work[0..workUsed)`. Then the facts of the entry state the proof uses
(`Entry`), what holds at every point of the code (`Base`: the registers that
hold the arguments, the callee-saved registers the code does not use, the
caller's registers in frame 0, and the frame of what the function may
change), the prologue and the setup of the lanes' addresses, and the calls
of `thash4` from a state with `Base`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Wots4

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm

theorem bytesAt_len (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

/-! ## The parameter sets -/

/-- The SHAKE parameter sets and SLH-DSA-SHA2-128s (`Fam7`): `n` of 16, 24
or 32 bytes, `lg_w = 4` (so `len = 2n + 3`). -/
structure Sz (p : Params) : Prop where
  nv : p.n = 16 ∨ p.n = 24 ∨ p.n = 32
  len : p.len = 2 * p.n + 3
  lgw : p.lgw = 4
  fam : Proof.SlhDsa.Fam7 p

section
variable {p : Params}

theorem Sz.n16 (h : Sz p) : 16 ≤ p.n := by rcases h.nv with e | e | e <;> rw [e] <;> decide
theorem Sz.n32 (h : Sz p) : p.n ≤ 32 := by rcases h.nv with e | e | e <;> rw [e] <;> decide
theorem Sz.n8 (h : Sz p) : p.n % 8 = 0 := by rcases h.nv with e | e | e <;> rw [e] <;> decide
theorem Sz.n4 (h : Sz p) : 4 * (p.n / 4) = p.n := by rcases h.nv with e | e | e <;> rw [e] <;> decide

/-- What the code needs of the family of a parameter set it is built for. -/
theorem Sz.fok (h : Sz p) : FamOk p := FamOk.of_fam7 h.fam

/-- The parameter sets the ARMv7 code is registered for. -/
theorem Sz.of4 (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s) : Sz p := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨by decide, by decide, by decide, Or.inr rfl⟩

end

theorem Env.keyA {p : Params} {m : Mem} {S : BitVec 32} {pk a16 : List Byte} (h : Env p m S pk a16) :
    bytesAt m (at' S 2752) p.n = pk := h.seedA 0 (by decide)

theorem Env.keyB {p : Params} {m : Mem} {S : BitVec 32} {pk a16 : List Byte} (h : Env p m S pk a16) :
    bytesAt m (at' S 3264) p.n = pk := h.seedB 0 (by decide)

theorem Env.pk_len {p : Params} {m : Mem} {S : BitVec 32} {pk a16 : List Byte} (h : Env p m S pk a16) :
    pk.length = p.n := by
  rw [← h.seedA 0 (by decide), bytesAt_len]

theorem Env.a16_len {p : Params} {m : Mem} {S : BitVec 32} {pk a16 : List Byte} (h : Env p m S pk a16) :
    a16.length = 16 := by
  rw [← h.adrsA 0 (by decide), bytesAt_len]

/-! ## Addresses -/

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega_using [this])

/-- `b + a` (32 bits, not wrapping) then `d`. -/
theorem at'_reg {S : BitVec 32} {a : Nat} (d : Nat) (h : S.toNat + a < 2 ^ 32) :
    at' (S + BitVec.ofNat 32 a) d = at' S (a + d) := by
  simp only [at']
  rw [addr_add h, ofNat_add']

theorem toNat_reg {S : BitVec 32} {a : Nat} (h : S.toNat + a < 2 ^ 32) :
    (S + BitVec.ofNat 32 a).toNat = S.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega_using [h]), Nat.mod_eq_of_lt h]

theorem toNat_small {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Small immediates are encodable. -/
theorem enc_small {k : Nat} (hk : k < 256) : encodable (BitVec.ofNat 32 k) = true := by
  have := encodable_chunk (c := k) (sh := 0) hk rfl (by omega_using [hk])
  rwa [Nat.pow_zero, Nat.mul_one] at this

/-! ## Calling `thash4` on the lanes of the working space -/

/-- What a call of `thash4` on the lanes at `S + o` changes. -/
def t4ch (n : Nat) (S : BitVec 32) (o st : Nat) : List Region :=
  (List.range 4).map (fun j => ⟨at' S (o + j * st + n + 32), n⟩) ++ [⟨State.addr S, workUsed⟩]

/-- The regions a call of `thash4` on the lanes at `S + o` is given: the lanes and `work`. -/
def t4wr (S : BitVec 32) (o st : Nat) : List Region := [⟨at' S o, 4 * st⟩, ⟨State.addr S, workLen⟩]

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

theorem sub_scr {S : BitVec 32} {o len : Nat} (h : o + len ≤ 65536) :
    Region.Sub ⟨at' S o, len⟩ ⟨State.addr S, 65536⟩ :=
  Offset.sub_base _ h

/-- The regions of the call are in the caller's writable regions. -/
theorem t4cov {s : State} {S : BitVec 32} {o st : Nat} (hscr : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr)
    (hol : o + 4 * st ≤ 65536) :
    Covers ([] ++ t4wr S o st) (s.rd ++ s.wr) ∧ Covers (t4wr S o st) s.wr := by
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · simp only [t4wr, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_append_right _ hscr, o, rfl, by omega_using [hol]⟩
    · exact ⟨_, List.mem_append_right _ hscr, 0, by simp, by simp [workLen]⟩
  · simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, o, rfl, by omega_using [hol]⟩
    · exact ⟨_, hscr, 0, by simp, by simp [workLen]⟩

/-- What the arguments of a call of `thash4` on the lanes at `S + o` are. -/
structure T4Args (s : State) (S : BitVec 32) (o st len : Nat) : Prop where
  r0 : s.gpr .r0 = S + BitVec.ofNat 32 o
  r1 : s.gpr .r1 = BitVec.ofNat 32 st
  r2 : s.gpr .r2 = BitVec.ofNat 32 len
  r3 : s.gpr .r3 = BitVec.ofNat 32 4
  r4 : s.gpr .r4 = S

/-- The callee's precondition, at the entry of a call of `thash4` on the lanes at `S + o`. -/
theorem t4pre {F : Thash4Fam} {n : Nat} {s : State} {S : BitVec 32} {o st len : Nat}
    (hfit : S.toNat + 65536 ≤ 2 ^ 32) (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536) (ha : T4Args s S o st len)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st) (hlo : F.LenOk n len) :
    (thash4Contract F n).pre (s.callEntry.withRegions [] (t4wr S o st)) := by
  have hst' : (BitVec.ofNat 32 st).toNat = st := toNat_small (by omega_using [hol])
  have hlen' : (BitVec.ofNat 32 len).toNat = len := toNat_small (by omega_using [hol, hll])
  have h4' : (BitVec.ofNat 32 4).toNat = 4 := rfl
  have hr0 : State.addr (S + BitVec.ofNat 32 o) = at' S o := addr_add (by omega_using [hol, hfit, hlp, hll])
  have hr0' : (S + BitVec.ofNat 32 o).toNat = S.toNat + o := toNat_reg (by omega_using [hol, hfit, hlp, hll])
  have g0 := ce_gpr (s := s) [] (t4wr S o st) (r := .r0) (by decide)
  have g1 := ce_gpr (s := s) [] (t4wr S o st) (r := .r1) (by decide)
  have g2 := ce_gpr (s := s) [] (t4wr S o st) (r := .r2) (by decide)
  have g3 := ce_gpr (s := s) [] (t4wr S o st) (r := .r3) (by decide)
  have g4 := ce_gpr (s := s) [] (t4wr S o st) (r := .r4) (by decide)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [g0, g1, g2, g3, g4, ha.r0, ha.r1, ha.r2, ha.r3, ha.r4, hst', hlen', h4', hr0, hr0']
  · rfl
  · exact Offset.disjoint_base _ (by simp only [workLen]; omega_using [ho]) (by omega_using [hol])
  · omega_using [hol, hfit]
  · simp only [workLen]; omega_using [hfit]
  · exact hlp
  · exact hlm
  · exact hll
  · exact hno
  · decide
  · decide
  · exact hlo

/-- A call of `thash4` on the lanes at `S + o`. -/
theorem t4call_ok {φ : Family} {n : Nat} (T : Thash4Impl φ n) (name : String) {s : State} {S : BitVec 32}
    {o st len : Nat} (hscr : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 32)
    (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536) (ha : T4Args s S o st len)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st)
    (hlo : (Thash4Fam.of φ).LenOk n len)
    (hmid : (Thash4Fam.of φ).Mid (bytesAt s.mem (at' S Layout.oMid) 32) (bytesAt s.mem (at' S o) n))
    {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (∀ j < 4, bytesAt s'.mem (at' S (o + j * st + n + 32)) n =
        (Thash4Fam.of φ).th (bytesAt s.mem (at' S o) n) (bytesAt s.mem (at' S (o + j * st)) len) n) →
      Frame (t4ch n S o st) s.mem s'.mem → Q s') :
    WP isa (.call name T.code) s Q := by
  have hst' : (BitVec.ofNat 32 st).toNat = st := toNat_small (by omega_using [hol])
  have hlen' : (BitVec.ofNat 32 len).toNat = len := toNat_small (by omega_using [hol, hll])
  have h4' : (BitVec.ofNat 32 4).toNat = 4 := rfl
  have hr0 : State.addr (S + BitVec.ofNat 32 o) = at' S o := addr_add (by omega_using [hol, hfit, hlp, hll])
  have hpre := t4pre (n := n) (F := Thash4Fam.of φ) hfit ho hol ha hlp hlm hll hno hlo
  have hcov := t4cov (s := s) hscr hol
  refine WP.callCalls T.verified.1 hpre hcov.1 hcov.2
    (fun s' hrd hwr hsp' _ hcs _ hpost => k s' hrd hwr hsp' hcs ?_ ?_) T.noFrames
  · intro j hj
    obtain ⟨hout, _⟩ := hpost
    have hm : (Thash4Fam.of φ).Mid (midAt (s.callEntry.withRegions [] (t4wr S o st)))
        (key (s.callEntry.withRegions [] (t4wr S o st)) n) := by
      simp only [midAt, key, State.withRegions_mem, State.callEntry_mem,
        ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r0 ∉ linkRegs by decide), ha.r4, ha.r0, hr0]
      exact hmid
    have e1 := hout hm j (by simp only [ce_gpr _ _ (show Reg.r3 ∉ linkRegs by decide), ha.r3, h4']; exact hj)
    simp only [outAt, laneAt, msg, key, ce_gpr _ _ (show Reg.r0 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.r1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r2 ∉ linkRegs by decide),
      ha.r0, ha.r1, ha.r2, hst', hlen', at', hr0, ofNat_add', State.withRegions_mem, State.callEntry_mem] at e1
    rw [show o + j * st + n + 32 = o + j * st + (n + 32) by omega_using []]
    exact e1
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl
    · refine ⟨⟨at' S (o + j * st + n + 32), n⟩, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
      simp only [outAt, laneAt, ce_gpr _ _ (show Reg.r0 ∉ linkRegs by decide),
        ce_gpr _ _ (show Reg.r1 ∉ linkRegs by decide), ha.r0, ha.r1, hst', hr0, ofNat_add']
      rw [show o + (j * st + (n + 32)) = o + j * st + n + 32 by omega_using []]
      exact fun _ h => h
    · refine ⟨⟨State.addr S, workUsed⟩, by simp [t4ch], ?_⟩
      simp only [ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide), ha.r4]; exact fun _ h => h

/-! ## The layout, as numbers -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 2752 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3264 + 2208 * k := rfl
theorem oSave_eq (i : Nat) : Layout.oSave 0 i = 1024 + 4 * i := rfl
theorem oN_eq : Layout.oN = 12096 := rfl
theorem oFrame0_eq : Layout.oFrame 0 = 1024 := rfl
theorem oDigits_eq : Layout.oDigits = 1536 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 1344 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29760 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem frameLen_eq : Layout.frameLen = 64 := rfl

/-! ## The entry state -/

variable (p : Params)

/-- The layout of `p`. -/
abbrev L : Layout := ⟨p.n, p.len⟩

/-- What the proof uses of the entry state `σ`: the arguments, and the
values of the working space. -/
structure Entry (σ : State) (S sig : BitVec 32) (kp idx : Nat) (pkSeed a16 skSeed : List Byte) : Prop where
  r0 : σ.gpr .r0 = S
  r1 : σ.gpr .r1 = BitVec.ofNat 32 kp
  r2 : σ.gpr .r2 = BitVec.ofNat 32 idx
  r3 : σ.gpr .r3 = sig
  reg : Regions σ S [] ⟨State.addr sig, p.len * p.n⟩
  env : Env p σ.mem S pkSeed a16
  sk : SkAt p σ.mem S skSeed
  kp4 : kp % 4 = 0
  kpN : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots
  idx31 : idx < 2 ^ 31
  dig : ∀ i < p.len, digitAt σ.mem S i < 16

/-- What `wotsLeaves4` may change: the contract's, and the signature. -/
abbrev wch (S sig : BitVec 32) (kp : Nat) : List Region :=
  wotsChanges p S kp ++ [⟨State.addr sig, p.len * p.n⟩]

/-- The callee-saved registers the code keeps fixed: `scratch`, `kp`,
`idx`, `sig`, and those it does not use. -/
abbrev BR : List Reg := [.r4, .r5, .r8, .r9, .r10, .r11]

theorem ne_of_mem {l : List Reg} {a b : Reg} (ha : a ∈ l) (hb : b ∉ l) : a ≠ b := fun e => hb (e ▸ ha)

variable {p} {σ : State} {S sig : BitVec 32} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r4 : s.gpr .r4 = S
  r5 : s.gpr .r5 = BitVec.ofNat 32 kp
  r8 : s.gpr .r8 = BitVec.ofNat 32 idx
  r9 : s.gpr .r9 = sig
  keep : ∀ r ∈ [Reg.r10, .r11], s.gpr r = σ.gpr r
  saved : ∀ i < 7, s.mem.readW (at' S (Layout.oSave 0 i)) 32 = σ.gpr (Wots.saved.getD i .r4)
  frame : Frame (wch p S sig kp) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S sig kp idx pkSeed a16 skSeed)
include hE

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 32 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem sig_fit : sig.toNat + p.len * p.n ≤ 2 ^ 32 := by
  have := hE.reg.out_fit; simp only at this; rwa [addr_toNat] at this

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  ⟨⟨State.addr S, 65536⟩, by rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self .., Offset.contains_base _ h (by
    omega_using [h])⟩

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n := by
  obtain ⟨r, hr', hc⟩ := hE.inScr hw h
  exact ⟨r, List.mem_append_right _ hr', hc⟩

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self ..

/-- A range of the signature is writable. -/
theorem inSig {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ p.len * p.n) (hn : 0 < n) :
    InRegions s.wr (at' sig o) n :=
  ⟨⟨State.addr sig, p.len * p.n⟩, by rw [hw, hE.reg.wr_eq]; simp, Offset.contains_base _ h (by
    have hf := hE.sig_fit; omega_using [hf, h, hn])⟩

omit hE in
/-- Two ranges of `scratch`. -/
theorem dscr {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint _ h (by omega_using [ha]) (by omega_using [hb])

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dsig {o l a m : Nat} (hl : o + l ≤ p.len * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨at' sig o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base _ hl)).sub_right (Offset.sub_base _ ha)

theorem kp_lt (hz : Sz p) : kp + 4 ≤ 1040 := by
  have h2 : (kp + 4) * 16 ≤ (kp + 4) * p.n := Nat.mul_le_mul_left _ hz.n16
  have h3 := hE.kpN
  rw [nodeSlots_eq] at h3
  omega_using [h2, h3]

end Entry

/-! ## The prologue -/

/-- After the saves and moves: the registers of `Base` and the caller's in frame 0. -/
theorem saves_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) :
    WP isa (.block (Wots.pro)) σ (fun t => t.rd = σ.rd ∧ t.wr = σ.wr ∧ t.sp = σ.sp ∧
      t.gpr .r4 = S ∧ t.gpr .r5 = BitVec.ofNat 32 kp ∧ t.gpr .r8 = BitVec.ofNat 32 idx ∧ t.gpr .r9 = sig ∧
      (∀ r ∈ [Reg.r10, .r11], t.gpr r = σ.gpr r) ∧
      (∀ i < 7, t.mem.readW (at' S (Layout.oSave 0 i)) 32 = σ.gpr (Wots.saved.getD i .r4)) ∧
      Frame [⟨at' S (Layout.oFrame 0), Layout.frameLen⟩] σ.mem t.mem) := by
  have hf := hE.scr_fit
  rw [Wots.pro]
  refine WP.block_append (WP.mono (saveRegsAt_ok (s := σ) (o := Layout.oSave 0 0) (b := .r0) (rs := Wots.saved)
    (by decide) (by rw [hE.r0]; simp only [oSave_eq, Wots.saved, List.length_cons, List.length_nil]; omega_using [hf])
    (by rw [hE.r0]; exact hE.inScr rfl (by decide))) fun t ht => ?_)
  rw [hE.r0] at ht
  simp only [mov]
  refine wp_movr fun t₁ u₁ => wp_movr fun t₂ u₂ => wp_movr fun t₃ u₃ => wp_movr fun t₄ u₄ => WP.block_nil ?_
  have hm : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd, ht.keep.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr, ht.keep.wr],
    by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp, ht.keep.sp], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, ht.gpr, hE.r0]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), ht.gpr, hE.r1]
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), ht.gpr, hE.r2]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), ht.gpr, hE.r3]
  · intro r hr
    have h₁ : r ≠ .r4 := ne_of_mem hr (by decide)
    have h₂ : r ≠ .r5 := ne_of_mem hr (by decide)
    have h₃ : r ≠ .r8 := ne_of_mem hr (by decide)
    have h₄ : r ≠ .r9 := ne_of_mem hr (by decide)
    rw [u₄.other _ h₄, u₃.other _ h₃, u₂.other _ h₂, u₁.other _ h₁, ht.gpr]
  · intro i hi
    have := ht.words i (by simp only [Wots.saved, List.length_cons, List.length_nil]; omega_using [hi])
    rw [hm, show Layout.oSave 0 i = Layout.oSave 0 0 + 4 * i by simp [oSave_eq], at'_add, this]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < Wots.saved.length by
      simp only [Wots.saved, List.length_cons, List.length_nil]; omega_using [hi]), Option.getD_some]
  · rw [hm]
    refine ht.frame.sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by rw [oSave_eq, oFrame0_eq] <;> decide)
      (by rw [oSave_eq, oFrame0_eq, frameLen_eq] <;> simp [Wots.saved])⟩

/-! ## Fields of the lanes -/

/-- Field `off` (16, 20, 24 or 28 bytes after `PK.seed`) of the address of
lane `k` of `A`, and of `B`. -/
abbrev fA (p : Params) (m : Mem) (S : BitVec 32) (k off : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) 4
abbrev fB (p : Params) (m : Mem) (S : BitVec 32) (k off : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneB k + p.n + off)) 4

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : BitVec 32} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Entry.dscr (Or.symm h) hb ha) (by omega_using [hb])

/-- A frame of a range within `R` extends a frame of the regions that include `R`. -/
theorem frame_ext {rs : List Region} {m₀ m m' : Mem} (h₀ : Frame rs m₀ m) {R : Region} (hR : R ∈ rs)
    {r : Region} (hr : Region.Sub r R) (h : Frame [r] m m') : Frame rs m₀ m' :=
  h₀.trans (h.sub fun _ hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨R, hR, hr⟩)

theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

theorem tailA_mem (k : Nat) (hk : k < 4) (S sig : BitVec 32) (kp : Nat) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ wch p S sig kp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_self ..⟩))

theorem tailB_mem (k : Nat) (hk : k < 4) (S sig : BitVec 32) (kp : Nat) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ wch p S sig kp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))

theorem work_mem (S sig : BitVec 32) (kp : Nat) : (⟨State.addr S, workUsed⟩ : Region) ∈ wch p S sig kp := by
  simp [wch, wotsChanges]

theorem frame0_mem (S sig : BitVec 32) (kp : Nat) :
    (⟨at' S (Layout.oFrame 0), Layout.frameLen⟩ : Region) ∈ wch p S sig kp := by
  simp [wch, wotsChanges]

theorem sig_mem (S sig : BitVec 32) (kp : Nat) : (⟨State.addr sig, p.len * p.n⟩ : Region) ∈ wch p S sig kp := by
  simp [wch]

theorem nodes_mem (S sig : BitVec 32) (kp : Nat) :
    (⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩ : Region) ∈ wch p S sig kp := by
  simp [wch, wotsChanges]

/-- A range of `scratch` within a lane tail. -/
theorem sub_tailA {S : BitVec 32} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideA) :
    Region.Sub ⟨at' S (Layout.laneA k + a), l⟩ ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ :=
  Offset.sub _ (by omega_using [h₁]) (by omega_using [h₁, h₂])

theorem sub_tailB {S : BitVec 32} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideB) :
    Region.Sub ⟨at' S (Layout.laneB k + a), l⟩ ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ :=
  Offset.sub _ (by omega_using [h₁]) (by omega_using [h₁, h₂])

/-- The saved registers, in frame 0. -/
abbrev saveR (S : BitVec 32) : Region := ⟨at' S 1024, 28⟩

theorem keep_BR {r : Reg} (h : r ∈ [Reg.r10, .r11]) : r ∈ BR := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

/-- `Base` through a change of memory in ranges of `wch` away from the saved registers. -/
theorem Base.ofFrame {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ wch p S sig kp, Region.Sub r R)
    (hsv : ∀ r ∈ rs, Region.Disjoint (saveR S) r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r4],
    by rw [hg _ (by simp), hb.r5], by rw [hg _ (by simp), hb.r8], by rw [hg _ (by simp), hb.r9],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by
      rw [hf.readW (r := ⟨at' S (Layout.oSave 0 i), 4⟩) (by simp [Region.Contains])
        (fun r hr => (hsv r hr).sub_left (by
          rw [oSave_eq]
          exact Offset.sub _ (by omega_using []) (by omega_using [hi]))) (by decide), hb.saved i hi],
    hb.frame.trans (hf.sub hs)⟩

/-- `Base` through a change of registers only. -/
theorem Base.regs {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r4],
    by rw [hg _ (by simp), hb.r5], by rw [hg _ (by simp), hb.r8], by rw [hg _ (by simp), hb.r9],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by rw [hm, hb.saved i hi], by rw [hm]; exact hb.frame⟩

theorem Base.keepK {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hk : Blocks.Keep t t') (hm : t'.mem = t.mem) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r) : Base hE t' :=
  hb.regs hm hk.rd hk.wr hk.sp hg

/-- A 4-byte range of a lane tail of `A` or `B`. -/
def InTail (p : Params) (a : Nat) : Prop :=
  ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneA k + Layout.strideA) ∨
    (Layout.laneB k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneB k + Layout.strideB)

theorem InTail.sub {a : Nat} (h : InTail p a) (S sig : BitVec 32) (kp : Nat) :
    ∃ R ∈ wch p S sig kp, Region.Sub ⟨at' S a, 4⟩ R := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · exact ⟨_, tailA_mem k hk S sig kp, Offset.sub _ (by omega_using [hA]) (by omega_using [hA])⟩
  · exact ⟨_, tailB_mem k hk S sig kp, Offset.sub _ (by omega_using [hB]) (by omega_using [hB])⟩

theorem InTail.lo {a : Nat} (h : InTail p a) : 2752 ≤ a := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq] at hA; omega_using [hA]
  · rw [laneB_eq] at hB; omega_using [hB]

theorem InTail.hi {a : Nat} (h : InTail p a) : a + 4 ≤ 12096 := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq, strideA_eq] at hA; omega_using [hA, hk]
  · rw [laneB_eq, strideB_eq] at hB; omega_using [hB, hk]

/-- A write of 4 bytes in a lane tail keeps the saved registers. -/
theorem saved_keep {m m' : Mem} {S : BitVec 32} {a : Nat} (hf : Frame [⟨at' S a, 4⟩] m m') (ha : 2752 ≤ a)
    (ha' : a + 4 ≤ 65536) (i : Nat) (hi : i < 7) :
    m'.readW (at' S (Layout.oSave 0 i)) 32 = m.readW (at' S (Layout.oSave 0 i)) 32 :=
  hf.readW (r := ⟨at' S (Layout.oSave 0 i), 4⟩) (by simp [Region.Contains])
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact Entry.dscr (Or.inl (by rw [oSave_eq]; omega_using [hi, ha])) (by rw [oSave_eq]; omega_using [hi]) ha')
    (by decide)

variable {is : List Instr} {Q : State → Prop}

/-- `setFieldR` in a lane tail, with `Base`, through the base register `b`
(`r4`, or a pointer into `scratch`). -/
theorem setFieldR_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {b r : Reg}
    {d a : Nat} (hb12 : b ≠ .r12) (hd : d < 4096) (hfit : (t.gpr b).toNat + d + 4 ≤ 2 ^ 32)
    (hat : at' (t.gpr b) d = at' S a) (ha : InTail p a)
    (k : ∀ t', Base hE t' → (∀ g, g ≠ .r12 → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR b d r ++ is)) t Q := by
  have hhi := ha.hi
  refine setFieldR_ok hb12 hd hfit (by rw [hat]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hat] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp
  exact k t' (hb.ofFrame f.keep.rd f.keep.wr f.keep.sp (fun g hg => f.gpr g (ne_of_mem hg (by decide))) f.frame
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨R, hR, hs⟩)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact Entry.dscr (Or.inl (by have := ha.lo; omega_using [this])) (by decide) (by omega_using [hhi])))
    f.gpr f.bytes f.frame

/-- `setField` in a lane tail, with `Base`. -/
theorem setField_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {b : Reg}
    {d a v : Nat} (hb12 : b ≠ .r12) (hd : d < 4096) (hfit : (t.gpr b).toNat + d + 4 ≤ 2 ^ 32)
    (hat : at' (t.gpr b) d = at' S a) (ha : InTail p a) (hv : v < 2 ^ 32)
    (k : ∀ t', Base hE t' → (∀ g, g ≠ .r12 → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte v 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setField b d v ++ is)) t Q := by
  have hhi := ha.hi
  refine setField_ok hb12 hd hv hfit (by rw [hat]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hat] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp
  exact k t' (hb.ofFrame f.keep.rd f.keep.wr f.keep.sp (fun g hg => f.gpr g (ne_of_mem hg (by decide))) f.frame
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨R, hR, hs⟩)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact Entry.dscr (Or.inl (by have := ha.lo; omega_using [this])) (by decide) (by omega_using [hhi])))
    f.gpr f.bytes f.frame

/-- Four bytes of `scratch` that writes of four bytes elsewhere leave. -/
theorem keep4 {m m' : Mem} {S : BitVec 32} {as : List Nat} (hf : Frame (as.map fun a => ⟨at' S a, 4⟩) m m')
    {b : Nat} (h : ∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) :
    bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  bytesAt_frame hf (fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact Entry.dscr (Or.symm (h a ha).1) hb (h a ha).2) (by decide)

/-! ## The setup -/

/-- Lane `k`'s fields after the setup. -/
structure LaneSet (p : Params) (m : Mem) (S : BitVec 32) (kp k : Nat) : Prop where
  a20 : fA p m S k 20 = toByte (kp + k) 4
  b16 : fB p m S k 16 = toByte 1 4
  b20 : fB p m S k 20 = toByte (kp + k) 4
  b24 : fB p m S k 24 = toByte 0 4
  b28 : fB p m S k 28 = toByte 0 4

/-- The fields of lane `k` that the setup writes. -/
def setupOffs (p : Params) (k : Nat) : List Nat :=
  [Layout.laneA k + p.n + 20, Layout.laneB k + p.n + 20, Layout.laneB k + p.n + 16, Layout.laneB k + p.n + 24,
    Layout.laneB k + p.n + 28]

theorem setupOffs_far (hz : Sz p) {k k' : Nat} (hk : k < 4) (hk' : k' < k) :
    ∀ a ∈ setupOffs p k, ∀ off, 16 ≤ off → off ≤ 28 →
      ((a + 4 ≤ Layout.laneA k' + p.n + off ∨ Layout.laneA k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) ∧
      ((a + 4 ≤ Layout.laneB k' + p.n + off ∨ Layout.laneB k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) := by
  have := hz.n32
  intro a ha off h₁ h₂
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq] <;> omega_using [this, hk, hk', h₁, h₂]

theorem LaneSet.keep {m m' : Mem} {k k' : Nat} (hz : Sz p) (hk : k < 4) (hk' : k' < k)
    (hl : LaneSet p m S kp k') (hf : Frame ((setupOffs p k).map fun a => ⟨at' S a, 4⟩) m m') :
    LaneSet p m' S kp k' := by
  have := hz.n32
  have hA : ∀ off, 16 ≤ off → off ≤ 28 → fA p m' S k' off = fA p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).1) (by rw [laneA_eq]; omega_using [this, hk, hk', h₂])
  have hB : ∀ off, 16 ≤ off → off ≤ 28 → fB p m' S k' off = fB p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).2) (by rw [laneB_eq]; omega_using [this, hk, hk', h₂])
  exact ⟨by rw [hA 20 (by decide) (by decide), hl.a20], by rw [hB 16 (by decide) (by decide), hl.b16],
    by rw [hB 20 (by decide) (by decide), hl.b20], by rw [hB 24 (by decide) (by decide), hl.b24],
    by rw [hB 28 (by decide) (by decide), hl.b28]⟩

/-- Ranges of lanes apart. -/
local macro "lane_far" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, laneA_eq, laneB_eq]; omega))

local macro "lane_bnd" : tactic => `(tactic| (simp only [laneA_eq, laneB_eq]; omega))

theorem tA_of (hz : Sz p) {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) :
    InTail p (Layout.laneA k + p.n + o) :=
  ⟨k, hk, Or.inl ⟨by omega_using [h₁], by rw [strideA_eq]; have := hz.n32; omega_using [h₂, this]⟩⟩

theorem tB_of (hz : Sz p) {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) :
    InTail p (Layout.laneB k + p.n + o) :=
  ⟨k, hk, Or.inr ⟨by omega_using [h₁], by rw [strideB_eq]; have := hz.n32; omega_using [h₂, this]⟩⟩

theorem setupStep_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k : Nat} (hk : k < 4)
    {t : State} (hb : Base hE t) (hl : ∀ k' < k, LaneSet p t.mem S kp k')
    (hr0 : t.gpr .r0 = BitVec.ofNat 32 (kp + k)) (hr1 : t.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB k))
    (hr2 : t.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k)) (hr3 : t.gpr .r3 = BitVec.ofNat 32 (4 - k)) :
    WP isa (.block (Wots.setupStep (L p))) t
      (fun t' => (Base hE t' ∧ ∀ k' < k + 1, LaneSet p t'.mem S kp k') ∧
        Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t'.mem ∧
        t'.gpr .r0 = BitVec.ofNat 32 (kp + (k + 1)) ∧ t'.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB (k + 1)) ∧
        t'.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA (k + 1)) ∧ t'.gpr .r3 = BitVec.ofNat 32 (4 - (k + 1)) ∧
        t'.z = decide (k + 1 = 4)) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have hf := hE.scr_fit
  simp only [Wots.setupStep, List.append_assoc, Layout.adrsOff]
  have hv : (t.gpr .r0).toNat = kp + k := by rw [hr0, toNat_small (by omega_using [hkp, hk])]
  have hBk : S.toNat + Layout.laneB k < 2 ^ 32 := by rw [laneB_eq]; omega_using [hf, hk]
  have hAk : S.toNat + Layout.laneA k < 2 ^ 32 := by rw [laneA_eq]; omega_using [hf, hk]
  have hr1n : (S + BitVec.ofNat 32 (Layout.laneB k)).toNat = S.toNat + Layout.laneB k := toNat_reg hBk
  have hr2n : (S + BitVec.ofNat 32 (Layout.laneA k)).toNat = S.toNat + Layout.laneA k := toNat_reg hAk
  have hat : ∀ d, at' (S + BitVec.ofNat 32 (Layout.laneB k)) d = at' S (Layout.laneB k + d) := fun d => at'_reg d hBk
  have hatA : ∀ d, at' (S + BitVec.ofNat 32 (Layout.laneA k)) d = at' S (Layout.laneA k + d) := fun d =>
    at'_reg d hAk
  refine setFieldR_base hE hb (b := .r2) (r := .r0) (a := Layout.laneA k + (p.n + 20)) (by decide)
    (by omega_using [hn]) (by rw [hr2, hr2n, laneA_eq]; omega_using [hf, hk, hn]) (by rw [hr2, hatA])
    (by rw [← Nat.add_assoc]; exact tA_of hz hk (by decide) (by decide)) fun t₃ b₃ g₃ y₃ f₃ => ?_
  have hr3' : t₃.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB k) := by rw [g₃ _ (by decide), hr1]
  refine setFieldR_base hE b₃ (b := .r1) (r := .r0) (a := Layout.laneB k + (p.n + 20)) (by decide)
    (by omega_using [hn]) (by rw [hr3', hr1n, laneB_eq]; omega_using [hf, hk, hn]) (by rw [hr3', hat])
    (by rw [← Nat.add_assoc]; exact tB_of hz hk (by decide) (by decide)) fun t₄ b₄ g₄ y₄ f₄ => ?_
  have hr4 : t₄.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB k) := by rw [g₄ _ (by decide), hr3']
  refine setField_base hE b₄ (b := .r1) (a := Layout.laneB k + (p.n + 16)) (by decide)
    (by omega_using [hn]) (by rw [hr4, hr1n, laneB_eq]; omega_using [hf, hk, hn]) (by rw [hr4, hat])
    (by rw [← Nat.add_assoc]; exact tB_of hz hk (by decide) (by decide)) (by decide) fun t₅ b₅ g₅ y₅ f₅ => ?_
  have hr5 : t₅.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB k) := by rw [g₅ _ (by decide), hr4]
  refine setField_base hE b₅ (b := .r1) (a := Layout.laneB k + (p.n + 24)) (by decide)
    (by omega_using [hn]) (by rw [hr5, hr1n, laneB_eq]; omega_using [hf, hk, hn]) (by rw [hr5, hat])
    (by rw [← Nat.add_assoc]; exact tB_of hz hk (by decide) (by decide)) (by decide) fun t₆ b₆ g₆ y₆ f₆ => ?_
  have hr6 : t₆.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB k) := by rw [g₆ _ (by decide), hr5]
  refine setField_base hE b₆ (b := .r1) (a := Layout.laneB k + (p.n + 28)) (by decide)
    (by omega_using [hn]) (by rw [hr6, hr1n, laneB_eq]; omega_using [hf, hk, hn]) (by rw [hr6, hat])
    (by rw [← Nat.add_assoc]; exact tB_of hz hk (by decide) (by decide)) (by decide) fun t₇ b₇ g₇ y₇ f₇ => ?_
  simp only [← Nat.add_assoc] at y₃ y₄ y₅ y₆ y₇ f₃ f₄ f₅ f₆ f₇
  have g₄0 : t₃.gpr .r0 = t.gpr .r0 := g₃ _ (by decide)
  rw [g₄0, hv] at y₄
  rw [hv] at y₃
  have hf' : Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t₇.mem :=
    frame_cat (frame_cat (frame_cat (frame_cat f₃ f₄) f₅) f₆) f₇
  have gg : ∀ g, g ≠ .r12 → t₇.gpr g = t.gpr g := fun g h => by
    rw [g₇ g h, g₆ g h, g₅ g h, g₄ g h, g₃ g h]
  refine wp_addi (by decide) fun w₁ v₁ => wp_addi (by decide) fun w₂ v₂ => wp_addi (by decide) fun w₃ v₃ =>
    wp_subs (eval_imm (by decide)) fun w₄ v₄ => WP.block_nil ?_
  have m₄ : w₄.mem = t₇.mem := by rw [v₄.fl.mem, v₃.mem, v₂.mem, v₁.mem]
  have hls : ∀ k' < k + 1, LaneSet p t₇.mem S kp k' := by
    intro k' hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt' | rfl
    · exact (hl k' hlt').keep hz hk hlt' hf'
    · have far : ∀ (as : List Nat) {m m' : Mem}, Frame (as.map fun a => (⟨at' S a, 4⟩ : Region)) m m' →
          ∀ b, (∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) → b + 4 ≤ 65536 →
          bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 := fun _ _ _ hf' _ h hb' => keep4 hf' h hb'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [fA, far [Layout.laneB k' + p.n + 20, Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24,
          Layout.laneB k' + p.n + 28] (frame_cat (frame_cat (frame_cat f₄ f₅) f₆) f₇) _ (by lane_far) (by lane_bnd), y₃]
      · rw [fB, far [Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28] (frame_cat f₆ f₇) _ (by lane_far)
          (by lane_bnd), y₅]
      · rw [fB, far [Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28]
          (frame_cat (frame_cat f₅ f₆) f₇) _ (by lane_far) (by lane_bnd), y₄]
      · rw [fB, far [Layout.laneB k' + p.n + 28] f₇ _ (by lane_far) (by lane_bnd), y₆]
      · rw [fB, y₇]
  refine ⟨⟨b₇.regs m₄ (by rw [v₄.fl.rd, v₃.rd, v₂.rd, v₁.rd]) (by rw [v₄.fl.wr, v₃.wr, v₂.wr, v₁.wr])
      (by rw [v₄.fl.sp, v₃.sp, v₂.sp, v₁.sp]) (fun g hg => by
        rw [v₄.other _ (ne_of_mem hg (by decide)), v₃.other _ (ne_of_mem hg (by decide)),
          v₂.other _ (ne_of_mem hg (by decide)), v₁.other _ (ne_of_mem hg (by decide))]),
      fun k' hk' => by rw [m₄]; exact hls k' hk'⟩, by rw [m₄]; exact hf', ?_, ?_, ?_, ?_, ?_⟩
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, gg _ (by decide), hr0,
      ← Nat.add_assoc, BitVec.ofNat_add (kp + k) 1]
    rfl
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), gg _ (by decide), hr1,
      BitVec.add_assoc, ← BitVec.ofNat_add, show Layout.laneB k + Layout.strideB = Layout.laneB (k + 1) by
        rw [laneB_eq, laneB_eq, strideB_eq]; omega_using []]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), gg _ (by decide), hr2,
      BitVec.add_assoc, ← BitVec.ofNat_add, show Layout.laneA k + Layout.strideA = Layout.laneA (k + 1) by
        rw [laneA_eq, laneA_eq, strideA_eq]; omega_using []]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), gg _ (by decide), hr3]
    exact VG.Arm.ZeroLoop.count_pred hk
  · rw [v₄.fl.z, v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), gg _ (by decide), hr3,
      VG.Arm.ZeroLoop.count_pred hk]
    exact VG.Arm.ZeroLoop.count_z (by decide) hk

/-- What holds after the setup. -/
structure SetupPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t : State) : Prop where
  base : Base hE t
  r6 : t.gpr .r6 = 0
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  scr : Frame [⟨State.addr S, Layout.oSigTmp⟩] σ.mem t.mem

/-- Before step `j` of the setup's loop. -/
structure SU (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (j : Nat) (t : State) : Prop where
  base : Base hE t
  lanes : ∀ k' < j, LaneSet p t.mem S kp k'
  scr : Frame [⟨State.addr S, Layout.oSigTmp⟩] σ.mem t.mem
  r0 : t.gpr .r0 = BitVec.ofNat 32 (kp + j)
  r1 : t.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB j)
  r2 : t.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA j)
  r3 : t.gpr .r3 = BitVec.ofNat 32 (4 - j)

theorem setup_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (Wots.start (L p)) σ (SetupPost hE) := by
  unfold Wots.start
  refine WP.seq ?_
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (saves_ok hE) fun t ht => ?_)
  obtain ⟨hrd, hwr, hsp, h4, h5, h8, h9, hkeep, hsv, hfr⟩ := ht
  have hb : Base hE t := ⟨hrd, hwr, hsp, h4, h5, h8, h9, hkeep, hsv,
    hfr.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact frame0_mem S sig kp⟩
  have hn := hz.n32
  have hsub : ∀ {a l : Nat}, a + l ≤ Layout.oSigTmp → Region.Sub ⟨at' S a, l⟩ ⟨State.addr S, Layout.oSigTmp⟩ :=
    fun h => Offset.sub_base _ h
  simp only [mov, List.cons_append]
  refine wp_movr fun t₁ u₁ => lea_ok (d := .r1) (b := .r4) (.inl (by decide)) fun t₂ u₂ =>
    lea_ok (d := .r2) (b := .r4) (.inl (by decide)) fun t₃ u₃ => wp_mov (eval_imm (by decide)) fun t₄ u₄ =>
    WP.block_nil ?_
  have hm₄ : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have g₄ : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → t₄.gpr g = t.gpr g := fun g h0 h1 h2 h3 => by
    rw [u₄.other _ h3, u₃.other _ h2, u₂.other _ h1, u₁.other _ h0]
  have fin : ∀ u, SU hE 4 u → WP isa (.block [.mov .r6 (.imm 0)]) u (SetupPost hE) := fun u hu =>
    wp_movi (by decide) fun t' u' => WP.block_nil ⟨hu.base.regs u'.mem u'.rd u'.wr u'.sp
      (fun g hg => u'.other g (ne_of_mem hg (by decide))), u'.gpr, by rw [u'.mem]; exact hu.lanes,
      by rw [u'.mem]; exact hu.scr⟩
  refine WP.seq (WP.loop (M := isa) (fun m u => ∃ j, j < 4 ∧ m = 4 - j ∧ SU hE j u) ?_ 4 t₄
    ⟨0, by decide, rfl, ⟨hb.regs hm₄ (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
        (by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp]) (fun g hg => g₄ g (ne_of_mem hg (by decide)) (ne_of_mem hg (by decide))
          (ne_of_mem hg (by decide)) (ne_of_mem hg (by decide))),
      fun _ h => absurd h (by omega_using []), by
        rw [hm₄]
        exact hfr.sub fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_singleton_self _, hsub (by rw [oFrame0_eq, frameLen_eq, oSigTmp_eq]; decide)⟩,
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hb.r5]; rfl,
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.r4],
      by rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.r4],
      by rw [u₄.gpr]; rfl⟩⟩)
  rintro m u ⟨j, hj, rfl, hu⟩
  refine WP.mono (setupStep_ok hE hz hj hu.base hu.lanes hu.r0 hu.r1 hu.r2 hu.r3) fun t' ⟨⟨hb', hl'⟩, hf', r0', r1',
    r2', r3', z'⟩ => ?_
  have S' : SU hE (j + 1) t' := ⟨hb', hl', hu.scr.trans (hf'.sub fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    refine ⟨_, List.mem_singleton_self _, hsub ?_⟩
    simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq, oSigTmp_eq] <;>
      omega_using [hj, hn]), r0', r1', r2', r3'⟩
  by_cases e : j + 1 = 4
  · refine .inl ⟨by show some (!t'.z) = some false; rw [z', decide_eq_true e]; rfl, ?_⟩
    rw [e] at S'
    exact fin t' S'
  · exact .inr ⟨by show some (!t'.z) = some true; rw [z', decide_eq_false e]; rfl, 4 - (j + 1),
      by omega_using [hj], j + 1, by omega_using [hj, e], rfl, S'⟩

/-! ## What `wotsLeaves4` never changes -/

/-- A range of `scratch` outside what `wch` allows to change: `work` past
what `thash4` writes, frames 1 to 3, the keys, the digest, the digits, …,
and the lanes' `PK.seed` and `a16`. -/
def Out (p : Params) (a l : Nat) : Prop :=
  (928 ≤ a ∧ a + l ≤ 1024) ∨ (1088 ≤ a ∧ a + l ≤ 2752) ∨ (2752 ≤ a ∧ a + l ≤ 3264 ∧ (a - 2752) % 128 + l ≤ p.n + 16) ∨
    (3264 ≤ a ∧ a + l ≤ 12096 ∧ (a - 3264) % 2208 + l ≤ p.n + 16)

theorem Out.disj (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l : Nat} (h : Out p a l) :
    ∀ R ∈ wch p S sig kp, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have ha : a + l ≤ 12096 := by unfold Out at h; omega_using [h]
  intro R hR
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hR
  rcases hR with (((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl) | rfl
  · exact Offset.disjoint_base _ (by simp only [workUsed]; unfold Out at h; omega_using [h]) (by omega_using [ha])
  · exact Entry.dscr (by rw [oFrame0_eq, frameLen_eq]; unfold Out at h; omega_using [h]) (by omega_using [ha]) (by decide)
  · exact Entry.dscr (by unfold Out at h; rw [laneA_eq, strideA_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneA_eq, strideA_eq]; omega_using [hk, hn])
  · exact Entry.dscr (by unfold Out at h; rw [laneB_eq, strideB_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneB_eq, strideB_eq]; omega_using [hk, hn])
  · have hkp : kp * p.n + 4 * p.n ≤ 16640 := by have := hE.kpN; rw [nodeSlots_eq, Nat.add_mul] at this; exact this
    exact Entry.dscr (by rw [oN_eq]; omega_using [ha, hkp]) (by omega_using [ha]) (by rw [oN_eq]; omega_using [hkp])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base _ (by rw [oSigTmp_eq]; omega_using [ha]))).symm

theorem Base.bytes {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {a l : Nat} (h : Out p a l) : bytesAt t.mem (at' S a) l = bytesAt σ.mem (at' S a) l :=
  bytesAt_frame hb.frame (h.disj hE hz) (by unfold Out at h; omega_using [h])

theorem Base.env {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [hb.bytes hz (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.seedA k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneB_eq]; right; right; right; omega_using [hk, hn])]; exact hE.env.seedB k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.adrsA k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneB_eq]; right; right; right; omega_using [hk, hn])]; exact hE.env.adrsB k hk
  · rw [hb.bytes hz (by unfold Out; left; simp only [Layout.oMid]; omega_using [])]; exact hE.env.mid

theorem Base.sk {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    SkAt p t.mem S skSeed := by
  have hn := hz.n32
  unfold SkAt; rw [hb.bytes hz (by unfold Out; rw [oSkSeed_eq]; right; left; omega_using [hn])]; exact hE.sk

theorem Base.digit {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {i : Nat} (hi : i < p.len) : t.mem (at' S (Layout.oDigits + i)) = σ.mem (at' S (Layout.oDigits + i)) := by
  have hn := hz.n32; have hl := hz.len
  have := hb.frame.bytes (R := ⟨at' S (Layout.oDigits + i), 1⟩)
    (Out.disj hE hz (by unfold Out; rw [oDigits_eq]; right; left; omega_using [hi, hn, hl])) (by show 1 ≤ 2 ^ 64; decide)
    (i := 0) (by show 0 < 1; decide)
  simpa using this

/-! ## The calls of `thash4` -/

/-- The lanes of `A` or of `B`. -/
def Lanes (o st : Nat) : Prop := (o = 2752 ∧ st = 128) ∨ (o = 3264 ∧ st = 2208)

/-- What `thash4` needs at `oMid`, with the key of the lanes at `o`. -/
theorem Base.mid {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {o st : Nat} (hl : Lanes o st) :
    (famOf p).Mid (bytesAt t.mem (at' S Layout.oMid) 32) (bytesAt t.mem (at' S o) p.n) := by
  have he := hb.env hz
  rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact he.midAt (he.seedA 0 (by decide))
  · exact he.midAt (he.seedB 0 (by decide))

theorem Lanes.out_sub {o st : Nat} (h : Lanes o st) (hz : Sz p) {j : Nat} (hj : j < 4) (S sig : BitVec 32)
    (kp : Nat) : ∃ R ∈ wch p S sig kp, Region.Sub ⟨at' S (o + j * st + p.n + 32), p.n⟩ R := by
  have hn := hz.n32
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, tailA_mem j hj S sig kp, Offset.sub _ (by rw [laneA_eq]; omega_using [])
      (by rw [laneA_eq, strideA_eq]; omega_using [hn])⟩
  · exact ⟨_, tailB_mem j hj S sig kp, Offset.sub _ (by rw [laneB_eq]; omega_using [])
      (by rw [laneB_eq, strideB_eq]; omega_using [hn])⟩

/-- What a call of `thash4` changes is in `wch`, away from the saved registers. -/
theorem t4Changes_ok (hz : Sz p) {o st : Nat} (hl : Lanes o st) (S sig : BitVec 32) (kp : Nat) :
    ∀ r ∈ t4ch p.n S o st, (∃ R ∈ wch p S sig kp, Region.Sub r R) ∧ Region.Disjoint (saveR S) r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · refine ⟨hl.out_sub hz hj S sig kp, Entry.dscr ?_ (by decide) ?_⟩ <;>
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn]
  · exact ⟨⟨_, work_mem S sig kp, fun _ h => h⟩, Offset.disjoint_base _ (by decide) (by decide)⟩

/-- What the arguments of a call of `thash4` on the lanes at `o` leave, from `t`. -/
structure ArgsPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t u : State) (o st len : Nat) : Prop where
  base : Base hE u
  mem : u.mem = t.mem
  gpr : ∀ g ∉ [Reg.r0, .r1, .r2, .r3], u.gpr g = t.gpr g
  args : T4Args u S o st len

/-- The arguments of a call of `thash4` on the lanes at `o`, from a state with `Base`. -/
theorem targs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {o st len : Nat} {t : State} (hb : Base hE t) :
    WP isa (.block (thashArgs o st len 4)) t (fun u => ArgsPost hE t u o st len) := by
  simp only [thashArgs, List.append_assoc]
  refine lea_ok (Or.inl (by decide)) fun t₁ u₁ => movI_ok fun t₂ u₂ => movI_ok fun t₃ u₃ =>
    wp_movi (by decide) fun t₄ u₄ => WP.block_nil ?_
  have hm : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg : ∀ g ∉ [Reg.r0, .r1, .r2, .r3], t₄.gpr g = t.gpr g := fun g h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [u₄.other _ h.2.2.2, u₃.other _ h.2.2.1, u₂.other _ h.2.1, u₁.other _ h.1]
  refine ⟨hb.regs hm (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp]) (fun g h' => hg g (by revert h'; revert g; decide)), hm, hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hb.r4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₄.other _ (by decide), u₃.gpr]
  · rw [u₄.gpr]
  · rw [hg _ (by decide), hb.r4]

theorem pres_not_args : ∀ r ∈ preserved, r ≠ .lr → r ∉ [Reg.r0, .r1, .r2, .r3] := by decide

/-- A call of `thash4` on the lanes at `o`, from a state with `Base`. -/
theorem tcall_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {o st len : Nat} (hl : Lanes o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Base hE t' → (∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (o + j * st + p.n + 32)) p.n =
        (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S (o + j * st)) len) p.n) →
      Frame (t4ch p.n S o st) t.mem t'.mem → Q t') :
    WP isa (thashCall name T.code o st len) t Q := by
  have hn := hz.n32
  refine WP.seq (WP.mono (targs_ok hE hb) fun t₅ a => ?_)
  have hb₅ := a.base
  have hm := a.mem
  refine t4call_ok T name (s := t₅) (S := S) (o := o) (st := st) (len := len)
    (hE.scr_mem hb₅.wr) hE.scr_fit
    (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) a.args
    hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega_using [hn]) hlo (hb₅.mid hz hl)
    fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hm] at h₆ h₇
  have hc := t4Changes_ok hz hl S sig kp
  have hpr : ∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r := fun r hr hlr => by
    rw [h₄ r hr hlr]
    exact a.gpr _ (pres_not_args r hr hlr)
  exact k t' (hb₅.ofFrame h₁ h₂ h₃ (fun g hg' => h₄ g (by revert hg'; revert g; decide) (by revert hg'; revert g; decide))
      (by rw [hm]; exact h₇) (fun r hr => (hc r hr).1) fun r hr => (hc r hr).2)
    hpr h₆ h₇

end VG.Proof.SlhDsa.Arm.Wots4
