module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Contracts
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Wots
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the calls of `thash4` and `Base`, which the proofs of `levels`, FORS and XMSS import, as AArch64's.

/-!
# SLH-DSA on PPC64LE: `wotsLeaves4`, its calls of `thash4`, prologue and setup

As on AArch64 (`Proof/SlhDsa/AArch64/WotsBase.lean`): a call of an
implementation `T` of `thash4` (`Thash4Impl`) on four lanes of `stride`
bytes at `scratch + o`, with `work` at `scratch` (`t4call_ok`, by `WP.call`:
`thash4` makes no frames): each output, at `n + 32` in its lane, is the
family's tweakable hash of its message, with the key the first `n` bytes of
lane 0, and the memory changes only in the outputs and `work[0..workUsed)`.
Then, for `wotsLeaves4`: the facts of the entry state the proof uses
(`Entry`), what holds at every point of the code (`Base`: the registers that
hold the arguments, the callee-saved registers the code does not use, the
caller's registers and return address in frame 0, and the frame of what the
function may change), the prologue and the setup of the lanes' addresses, and
the calls of `thash4` from a state with `Base`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Wots4

open VG VG.PPC64LE VG.Proof.SlhDsa.PPC64LE.Blocks
open VG.Proof.X25519.PPC64LE (Upd Mupd WP.cons wp_add wp_sub wp_xor wp_and wp_li wp_addi wp_subi wp_lsl wp_lsr)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

/-- What the code needs of the family of a parameter set it is built for. -/
theorem _root_.VG.Proof.SlhDsa.PPC64LE.Sz.fok {p : Params} (h : Sz p) : FamOk p := FamOk.of_fam7 h.fam

/-- The key of a call of `thash4` on the lanes of `A`: lane 0's `PK.seed`. -/
theorem _root_.VG.Proof.SlhDsa.PPC64LE.Env.keyA {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte}
    (h : Env p m S pk a16) : bytesAt m (at' S 3216) p.n = pk := h.seedA 0 (by decide)

/-- And on the lanes of `B`. -/
theorem _root_.VG.Proof.SlhDsa.PPC64LE.Env.keyB {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte}
    (h : Env p m S pk a16) : bytesAt m (at' S 3728) p.n = pk := h.seedB 0 (by decide)

theorem _root_.VG.Proof.SlhDsa.PPC64LE.Env.pk_len {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte}
    (h : Env p m S pk a16) : pk.length = p.n := by
  rw [← h.seedA 0 (by decide), bytesAt_length']

theorem _root_.VG.Proof.SlhDsa.PPC64LE.Env.a16_len {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte}
    (h : Env p m S pk a16) : a16.length = 16 := by
  rw [← h.adrsA 0 (by decide), bytesAt_length']

/-! ## Calling `thash4` on the lanes of the working space -/

/-- What a call of `thash4` on the lanes at `S + o` changes, from a state
whose stack pointer is `sp`. -/
def t4ch (n : Nat) (S : Addr) (o st : Nat) (sp : Addr) : List Region :=
  (List.range 4).map (fun j => ⟨at' S (o + j * st + n + 32), n⟩) ++ [⟨S, workUsed⟩, below sp t4Stack]

/-- The regions a call of `thash4` on the lanes at `S + o` is given: the lanes and `work`. -/
def t4wr (S : Addr) (o st : Nat) : List Region := [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩]

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

theorem toNat_at {S : Addr} {o : Nat} (hfit : S.toNat + 65536 ≤ 2 ^ 64) (ho : o < 65536) :
    (at' S o).toNat = S.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega_using [ho]),
    Nat.mod_eq_of_lt (by omega_using [hfit, ho])]

theorem sub_scr {S : Addr} {o len : Nat} (h : o + len ≤ 65536) : Region.Sub ⟨at' S o, len⟩ ⟨S, 65536⟩ :=
  Offset.sub_base S h

/-- The regions of the call are in the caller's writable regions. -/
theorem t4cov {F : Thash4Fam} {s : State} {S : Addr} {o st : Nat} (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (hol : o + 4 * st ≤ 65536) :
    Covers (F.rds S ++ t4wr S o st) (s.rd ++ s.wr) ∧ Covers (t4wr S o st) s.wr := by
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rw [F.rds_tab S r hr]
      exact ⟨_, List.mem_append_right _ hscr, tabOff, rfl, by simp only [tabOff, tabLen]; omega_using []⟩
    simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_append_right _ hscr, o, rfl, by omega_using [hol]⟩
    · exact ⟨_, List.mem_append_right _ hscr, 0, by simp, by simp [workLen]⟩
  · simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, o, rfl, by omega_using [hol]⟩
    · exact ⟨_, hscr, 0, by simp, by simp [workLen]⟩

/-- The callee's precondition, at the entry of a call of `thash4` on the lanes at `S + o`. -/
theorem t4pre {F : Thash4Fam} {n : Nat} {s : State} {S : Addr} {o st len : Nat} (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536)
    (h3 : s.gpr .r3 = at' S o) (h4 : s.gpr .r4 = BitVec.ofNat 64 st) (h5 : s.gpr .r5 = BitVec.ofNat 64 len)
    (h6 : s.gpr .r6 = at' S (o + n + 32)) (h7 : s.gpr .r7 = S)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st) (hlo : F.LenOk n len)
    (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    (thash4Contract F n).pre (s.callEntry.withRegions (F.rds S) (t4wr S o st)) := by
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega_using [hol]
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hol, hll]
  have g3 := ce_gpr (s := s) (F.rds S) (t4wr S o st) (r := .r3) (by decide)
  have g4 := ce_gpr (s := s) (F.rds S) (t4wr S o st) (r := .r4) (by decide)
  have g5 := ce_gpr (s := s) (F.rds S) (t4wr S o st) (r := .r5) (by decide)
  have g6 := ce_gpr (s := s) (F.rds S) (t4wr S o st) (r := .r6) (by decide)
  have g7 := ce_gpr (s := s) (F.rds S) (t4wr S o st) (r := .r7) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [g3, g4, g5, g6, g7, h3, h4, h5, h6, h7, hst', hlen', State.withRegions_sp, State.callEntry_sp]
  · rfl
  · rfl
  · exact Offset.disjoint_base S (by simp only [workLen]; omega_using [ho]) (by omega_using [hol])
  · rw [toNat_at hfit (by omega_using [hol, ho, hlp, hll])]; omega_using [hol, hfit]
  · simp only [workLen]; omega_using [hfit]
  · exact hlp
  · exact hlm
  · exact hll
  · rw [ofNat_add', Nat.add_assoc]
  · exact hno
  · exact hsp
  · exact hstk.sub_right (sub_scr (by omega_using [hol]))
  · exact hstk.sub_right (Region.sub_prefix (by decide))
  · exact hlo
  · simp only [tabOff, tabLen]; omega_using [hfit]

/-- A call of `thash4` on the lanes at `S + o`: its outputs if the table holds. -/
theorem t4call_ok' {φ : Family} {n : Nat} (T : Thash4Impl φ n) (name : String) {s : State} {S : Addr} {o st len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536)
    (h3 : s.gpr .r3 = at' S o) (h4 : s.gpr .r4 = BitVec.ofNat 64 st) (h5 : s.gpr .r5 = BitVec.ofNat 64 len)
    (h6 : s.gpr .r6 = at' S (o + n + 32)) (h7 : s.gpr .r7 = S)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st)
    (hlo : (Thash4Fam.of φ).LenOk n len)
    (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      ((Thash4Fam.of φ).Tab (bytesAt s.mem (at' S o) n) s.mem S → ∀ j < 4, bytesAt s'.mem (at' S (o + j * st + n + 32)) n =
        (Thash4Fam.of φ).th (bytesAt s.mem (at' S o) n) (bytesAt s.mem (at' S (o + j * st)) len) n) →
      Frame (t4ch n S o st s.sp) s.mem s'.mem → Q s') :
    WP isa (.call name T.code) s Q := by
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega_using [hol]
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hol, hll]
  have hpre := t4pre (n := n) hfit ho hol h3 h4 h5 h6 h7 hlp hlm hll hno hlo hsp hstk
  have hcov := t4cov (F := Thash4Fam.of φ) (s := s) hscr hol
  refine WP.call T.verified.1 hpre hcov.1 hcov.2
    (fun s' hrd hwr hsp' _ hcs _ hpost => k s' hrd hwr hsp' hcs ?_ ?_) T.noFrames
  · intro htab j hj
    obtain ⟨hout, _⟩ := hpost
    have e1 := hout (by
      simpa only [key, State.withRegions_mem, State.callEntry_mem, ce_gpr _ _ (show Reg.r3 ∉ linkRegs by decide),
        ce_gpr _ _ (show Reg.r7 ∉ linkRegs by decide), h3, h7] using htab) j hj
    simp only [outAt, msg, key, ce_gpr _ _ (show Reg.r3 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.r5 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r6 ∉ linkRegs by decide), h3, h4, h5, h6,
      hst', hlen', ofNat_add', State.withRegions_mem, State.callEntry_mem] at e1
    rw [show o + j * st + n + 32 = o + n + 32 + j * st by omega_using [], e1]
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, State.withRegions_sp, State.callEntry_sp] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine ⟨⟨at' S (o + j * st + n + 32), n⟩, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
      simp only [outAt, ce_gpr _ _ (show Reg.r6 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide),
        h6, h4, hst', ofNat_add']
      rw [show o + n + 32 + j * st = o + j * st + n + 32 by omega_using []]
      exact fun _ h => h
    · refine ⟨⟨S, workUsed⟩, by simp [t4ch], ?_⟩
      simp only [ce_gpr _ _ (show Reg.r7 ∉ linkRegs by decide), h7]; exact fun _ h => h
    · exact ⟨below s.sp t4Stack, by simp [t4ch], fun _ h => h⟩

/-- A call of `thash1` on the lanes at `S + o`: lane 0's output if the table holds. -/
theorem t1call_ok' {φ : Family} {n : Nat} (T : Thash4Impl φ n) (name : String) {s : State} {S : Addr} {o st len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536)
    (h3 : s.gpr .r3 = at' S o) (h4 : s.gpr .r4 = BitVec.ofNat 64 st) (h5 : s.gpr .r5 = BitVec.ofNat 64 len)
    (h6 : s.gpr .r6 = at' S (o + n + 32)) (h7 : s.gpr .r7 = S)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st)
    (hlo : (Thash4Fam.of φ).LenOk n len)
    (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      ((Thash4Fam.of φ).Tab (bytesAt s.mem (at' S o) n) s.mem S → bytesAt s'.mem (at' S (o + n + 32)) n =
        (Thash4Fam.of φ).th (bytesAt s.mem (at' S o) n) (bytesAt s.mem (at' S o) len) n) →
      Frame (t4ch n S o st s.sp) s.mem s'.mem → Q s') :
    WP isa (.call name T.t1) s Q := by
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega_using [hol]
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hol, hll]
  have hpre := t4pre (n := n) hfit ho hol h3 h4 h5 h6 h7 hlp hlm hll hno hlo hsp hstk
  have hcov := t4cov (F := Thash4Fam.of φ) (s := s) hscr hol
  refine WP.call T.t1_verified.1 hpre hcov.1 hcov.2
    (fun s' hrd hwr hsp' _ hcs _ hpost => k s' hrd hwr hsp' hcs ?_ ?_) T.t1_noFrames
  · intro htab
    obtain ⟨hout, _⟩ := hpost
    have e1 := hout (by
      simpa only [key, State.withRegions_mem, State.callEntry_mem, ce_gpr _ _ (show Reg.r3 ∉ linkRegs by decide),
        ce_gpr _ _ (show Reg.r7 ∉ linkRegs by decide), h3, h7] using htab)
    simp only [outAt, msg, key, ce_gpr _ _ (show Reg.r3 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.r5 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r6 ∉ linkRegs by decide), h3, h4, h5, h6,
      hst', hlen', ofNat_add', State.withRegions_mem, State.callEntry_mem, Nat.zero_mul, Nat.add_zero] at e1
    exact e1
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, State.withRegions_sp, State.callEntry_sp] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine ⟨⟨at' S (o + j * st + n + 32), n⟩, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
      simp only [outAt, ce_gpr _ _ (show Reg.r6 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.r4 ∉ linkRegs by decide),
        h6, h4, hst', ofNat_add']
      rw [show o + n + 32 + j * st = o + j * st + n + 32 by omega_using []]
      exact fun _ h => h
    · refine ⟨⟨S, workUsed⟩, by simp [t4ch], ?_⟩
      simp only [ce_gpr _ _ (show Reg.r7 ∉ linkRegs by decide), h7]; exact fun _ h => h
    · exact ⟨below s.sp t4Stack, by simp [t4ch], fun _ h => h⟩

/-- A call of `thash4` on the lanes at `S + o`, with the table of their key. -/
theorem t4call_ok {φ : Family} {n : Nat} (T : Thash4Impl φ n) (name : String) {s : State} {S : Addr} {o st len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (ho : 1024 ≤ o) (hol : o + 4 * st ≤ 65536)
    (h3 : s.gpr .r3 = at' S o) (h4 : s.gpr .r4 = BitVec.ofNat 64 st) (h5 : s.gpr .r5 = BitVec.ofNat 64 len)
    (h6 : s.gpr .r6 = at' S (o + n + 32)) (h7 : s.gpr .r7 = S)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st)
    (hlo : (Thash4Fam.of φ).LenOk n len)
    (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (htab : (Thash4Fam.of φ).Tab (bytesAt s.mem (at' S o) n) s.mem S) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (∀ j < 4, bytesAt s'.mem (at' S (o + j * st + n + 32)) n =
        (Thash4Fam.of φ).th (bytesAt s.mem (at' S o) n) (bytesAt s.mem (at' S (o + j * st)) len) n) →
      Frame (t4ch n S o st s.sp) s.mem s'.mem → Q s') :
    WP isa (.call name T.code) s Q :=
  t4call_ok' T name hscr hfit ho hol h3 h4 h5 h6 h7 hlp hlm hll hno hlo hsp hstk
    fun s' a b c d f g => k s' a b c d (f htab) g

/-! ## The layout, as numbers -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3216 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3728 + 2208 * k := rfl
theorem oSave_eq (i : Nat) : Layout.oSave 0 i = 1024 + 8 * i := rfl
theorem oN_eq : Layout.oN = 12560 := rfl
theorem oVars_eq : Layout.oVars = 1024 := rfl
theorem oFrame0_eq : Layout.oFrame 0 = 1024 := rfl
theorem oDigits_eq : Layout.oDigits = 1856 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 1664 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 30224 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem frameLen_eq : Layout.frameLen = 128 := rfl

/-! ## The entry state -/

variable (p : Params)

/-- The layout of `p`. -/
abbrev L : Layout := ⟨p.n, p.len⟩

/-- What the proof uses of the entry state `σ`: the arguments, and the
values of the working space. -/
structure Entry (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte) : Prop where
  r3 : σ.gpr .r3 = S
  r4 : σ.gpr .r4 = BitVec.ofNat 64 kp
  r5 : σ.gpr .r5 = BitVec.ofNat 64 idx
  r6 : σ.gpr .r6 = sig
  reg : Regions σ S [] ⟨sig, p.len * p.n⟩
  env : Env p σ.mem S pkSeed a16
  sk : SkAt p σ.mem S skSeed
  kp4 : kp % 4 = 0
  kpN : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots
  idx32 : idx < 2 ^ 32
  dig : ∀ i < p.len, digitAt σ.mem S i < 16

/-- What `wotsLeaves4` may change: the contract's, and the signature. -/
abbrev wch (S sig : Addr) (kp : Nat) (sp : Addr) : List Region :=
  wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp t4Stack]

/-- The callee-saved registers the code does not use, which it keeps. -/
abbrev KR : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r25, .r26, .r27, .r28, .r29, .r30, .r31]

/-- The callee-saved registers the code keeps fixed: `scratch`, `kp`,
`idx`, `sig`, and those it does not use. -/
abbrev BR : List Reg :=
  [.r19, .r20, .r23, .r24, .r2, .r14, .r15, .r16, .r17, .r18, .r25, .r26, .r27, .r28, .r29, .r30, .r31]

/-- Slot `i` of frame 0, as the prologue fills it: the registers `saved`, then the return address. -/
def sv (σ : State) (i : Nat) : BitVec 64 := if i < 6 then σ.gpr (Wots.saved.getD i .r19) else σ.lr

theorem ne_of_mem {l : List Reg} {a b : Reg} (ha : a ∈ l) (hb : b ∉ l) : a ≠ b := fun e => hb (e ▸ ha)

variable {p} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r19 : s.gpr .r19 = S
  r20 : s.gpr .r20 = BitVec.ofNat 64 kp
  r23 : s.gpr .r23 = BitVec.ofNat 64 idx
  r24 : s.gpr .r24 = sig
  keep : ∀ r ∈ KR, s.gpr r = σ.gpr r
  saved : ∀ i < 7, s.mem.readW (at' S (Layout.oSave 0 i)) 64 = sv σ i
  frame : Frame (wch p S sig kp σ.sp) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S sig kp idx pkSeed a16 skSeed)
include hE

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  ⟨⟨S, 65536⟩, by rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self .., Offset.contains_base S h (by
    have := hE.reg.scr_fit; simp only [scratchLen] at this; omega_using [this, h])⟩

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n := by
  obtain ⟨r, hr', hc⟩ := hE.inScr hw h
  exact ⟨r, List.mem_append_right _ hr', hc⟩

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self ..

/-- A range of the signature is writable. -/
theorem inSig {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ p.len * p.n) (hn : 0 < n) :
    InRegions s.wr (sig + BitVec.ofNat 64 o) n :=
  ⟨⟨sig, p.len * p.n⟩, by rw [hw, hE.reg.wr_eq]; simp, Offset.contains_base sig h (by
    have hf := hE.reg.out_fit; simp only at hf; omega_using [hf, h, hn])⟩

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

/-- The stack below the stack pointer is apart from `scratch`. -/
theorem stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := hE.reg.stk_scr

omit hE in
/-- Two ranges of `scratch`. -/
theorem dscr {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint S h (by omega_using [ha]) (by omega_using [hb])

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dsig {o l a m : Nat} (hl : o + l ≤ p.len * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨sig + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base sig hl)).sub_right (Offset.sub_base S ha)

end Entry

/-! ## The prologue -/

/-- After `mflr` and the saves: the registers but `r0` as at entry, the
return address and the first `j` registers saved. -/
structure SaveInv (σ : State) (S : Addr) (j : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  saved : ∀ i < 7, (i < j ∨ i = 6) → t.mem.readW (at' S (Layout.oSave 0 i)) 64 = sv σ i
  frame : Frame [⟨at' S (Layout.oFrame 0), Layout.frameLen⟩] σ.mem t.mem

theorem wp_range_map {f : Nat → Instr} {P : Nat → State → Prop} (K : Nat) {s : State} (h0 : P 0 s)
    (hs : ∀ j < K, ∀ t, P j t → WP isa (.block [f j]) t (P (j + 1))) :
    WP isa (.block ((List.range K).map f)) s (P K) := by
  rw [List.map_eq_flatMap]
  exact wp_range_flatMap K h0 hs

theorem saveRegs_eq : saveRegs 0 .r3 Wots.saved = ([.mflr .r0, .store .d .r0 .r3 (Layout.oSave 0 6)] : List Instr) ++
    (List.range 6).map fun i => .store .d (Wots.saved.getD i .r19) .r3 (Layout.oSave 0 0 + 8 * i) := rfl

/-- `mflr d`. -/
theorem wp_mflr {d : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d s.lr → WP isa (.block is) s' Q) : WP isa (.block (.mflr d :: is)) s Q :=
  WP.cons exec_mflr (k _ (Upd.write _ _ _))

/-- One slot of frame 0 written. -/
theorem save_slot {m : Mem} {S : Addr} {j : Nat} (hj : j < 7) (v : BitVec 64) {i : Nat} (hi : i < 7) (e : i ≠ j) :
    (m.writeW (at' S (Layout.oSave 0 j)) v).readW (at' S (Layout.oSave 0 i)) 64 = m.readW (at' S (Layout.oSave 0 i)) 64 :=
  Mem.readW_writeW_sep (Offset.sep S (by rw [oSave_eq, oSave_eq]; omega_using [e, hi, hj])
    (by rw [oSave_eq]; omega_using [hi, hj]) (by rw [oSave_eq]; omega_using [hj])) (by decide)

theorem save_frame {m m' : Mem} {S : Addr} {j : Nat} (hj : j < 7) (v : BitVec 64)
    (hf : Frame [⟨at' S (Layout.oFrame 0), Layout.frameLen⟩] m m') :
    Frame [⟨at' S (Layout.oFrame 0), Layout.frameLen⟩] m (m'.writeW (at' S (Layout.oSave 0 j)) v) := by
  refine hf.writeW (List.mem_singleton_self _) _ ?_
  show (⟨S + BitVec.ofNat 64 1024, 128⟩ : Region).Contains (S + BitVec.ofNat 64 (1024 + 8 * j)) 8
  rw [← ofNat_add']
  exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])

theorem saves_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) :
    WP isa (.block (saveRegs 0 .r3 Wots.saved)) σ (SaveInv σ S 6) := by
  rw [saveRegs_eq, List.cons_append, List.cons_append, List.nil_append]
  refine wp_mflr fun t₁ u₁ => ?_
  refine wp_std (a := at' S (Layout.oSave 0 6)) (by decide) ⟨by decide, by decide⟩
    (by rw [u₁.other _ (by decide), hE.r3]) (by rw [u₁.wr]; exact hE.inScr rfl (by rw [oSave_eq]; decide))
    fun t₂ u₂ => ?_
  refine wp_range_map 6 (P := SaveInv σ S) ⟨fun r hr => by rw [u₂.gpr, u₁.other _ hr], by rw [u₂.sp, u₁.sp], by rw [u₂.rd, u₁.rd],
      by rw [u₂.wr, u₁.wr], fun i hi h => ?_, ?_⟩ fun j hj t ht => ?_
  · rcases h with h | rfl
    · exact absurd h (Nat.not_lt_zero _)
    · rw [u₂.mem, Mem.readW_writeW_self64, u₁.gpr]; rfl
  · rw [u₂.mem, u₁.mem]; exact save_frame (by decide) _ (Frame.refl _ _)
  refine wp_std (a := at' S (Layout.oSave 0 j)) (by decide) ⟨by rw [oSave_eq]; omega_using [hj], by rw [oSave_eq]; omega_using []⟩
    (by rw [ht.gpr _ (by decide), hE.r3, oSave_eq, oSave_eq])
    (hE.inScr ht.wr (by rw [oSave_eq]; omega_using [hj])) fun t' u => WP.block_nil ?_
  refine ⟨fun r hr => by rw [u.gpr, ht.gpr r hr], by rw [u.sp, ht.sp], by rw [u.rd, ht.rd], by rw [u.wr, ht.wr],
    fun i hi h => ?_, by rw [u.mem]; exact save_frame (by omega_using [hj]) _ ht.frame⟩
  rw [u.mem]
  by_cases e : i = j
  · subst e
    rw [Mem.readW_writeW_self64, ht.gpr _ ((show ∀ i < 6, Wots.saved.getD i .r19 ≠ .r0 by decide) _ hj)]
    simp only [sv, hj, ↓reduceIte]
  · rw [save_slot (by omega_using [hj]) _ hi e]
    exact ht.saved i hi (by omega_using [h, e])

/-! ## Fields of the lanes -/

/-- Field `off` (16, 20, 24 or 28 bytes after `PK.seed`) of the address of
lane `k` of `A`, and of `B`. -/
abbrev fA (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte := bytesAt m (at' S (Layout.laneA k + p.n + off)) 4
abbrev fB (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte := bytesAt m (at' S (Layout.laneB k + p.n + off)) 4

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : Addr} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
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

theorem tailA_mem (k : Nat) (hk : k < 4) (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ wch p S sig kp sp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_self ..⟩))

theorem tailB_mem (k : Nat) (hk : k < 4) (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ wch p S sig kp sp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))

theorem work_mem (S sig : Addr) (kp : Nat) (sp : Addr) : (⟨S, workUsed⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

theorem frame0_mem (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.oFrame 0), Layout.frameLen⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

theorem sig_mem (S sig : Addr) (kp : Nat) (sp : Addr) : (⟨sig, p.len * p.n⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch]

theorem stk_mem (S sig : Addr) (kp : Nat) (sp : Addr) : below sp t4Stack ∈ wch p S sig kp sp := by
  simp [wch]

theorem nodes_mem (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

/-- A range of `scratch` within a lane tail. -/
theorem sub_tailA {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideA) :
    Region.Sub ⟨at' S (Layout.laneA k + a), l⟩ ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ := by
  have e : at' S (Layout.laneA k + a) = at' S (Layout.laneA k + p.n + 16) + BitVec.ofNat 64 (a - (p.n + 16)) := by
    rw [ofNat_add', show Layout.laneA k + p.n + 16 + (a - (p.n + 16)) = Layout.laneA k + a by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

theorem sub_tailB {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideB) :
    Region.Sub ⟨at' S (Layout.laneB k + a), l⟩ ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ := by
  have e : at' S (Layout.laneB k + a) = at' S (Layout.laneB k + p.n + 16) + BitVec.ofNat 64 (a - (p.n + 16)) := by
    rw [ofNat_add', show Layout.laneB k + p.n + 16 + (a - (p.n + 16)) = Layout.laneB k + a by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

/-- The saved registers and return address, in frame 0. -/
abbrev saveR (S : Addr) : Region := ⟨at' S 1024, 56⟩

theorem keep_BR {r : Reg} (h : r ∈ KR) : r ∈ BR := by
  revert r h; decide

theorem Base.step {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r)
    {R : Region} (hR : R ∈ wch p S sig kp σ.sp) {r : Region} (hr : Region.Sub r R)
    (hf : Frame [r] t.mem t'.mem) (hsv : ∀ i < 7, t'.mem.readW (at' S (Layout.oSave 0 i)) 64 =
      t.mem.readW (at' S (Layout.oSave 0 i)) 64) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r19],
    by rw [hg _ (by simp), hb.r20], by rw [hg _ (by simp), hb.r23], by rw [hg _ (by simp), hb.r24],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by rw [hsv i hi, hb.saved i hi], frame_ext hb.frame hR hr hf⟩

/-- `Base` through a change of registers only. -/
theorem Base.regs {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r19],
    by rw [hg _ (by simp), hb.r20], by rw [hg _ (by simp), hb.r23], by rw [hg _ (by simp), hb.r24],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by rw [hm, hb.saved i hi], by rw [hm]; exact hb.frame⟩

/-- A write of 4 bytes in a lane tail keeps the saved registers. -/
theorem saved_keep {m m' : Mem} {S : Addr} {a : Nat} (hf : Frame [⟨at' S a, 4⟩] m m') (ha : 3216 ≤ a) (ha' : a + 4 ≤ 65536)
    (i : Nat) (hi : i < 7) : m'.readW (at' S (Layout.oSave 0 i)) 64 = m.readW (at' S (Layout.oSave 0 i)) 64 :=
  hf.readW (r := ⟨at' S (Layout.oSave 0 i), 8⟩) (by simp [Region.Contains])
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact Entry.dscr (Or.inl (by rw [oSave_eq]; omega_using [hi, ha])) (by rw [oSave_eq]; omega_using [hi]) ha')
    (by decide)

/-- A 4-byte range of a lane tail of `A` or `B`. -/
def InTail (p : Params) (a : Nat) : Prop :=
  ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneA k + Layout.strideA) ∨
    (Layout.laneB k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneB k + Layout.strideB)

theorem InTail.sub {a : Nat} (h : InTail p a) (S sig : Addr) (kp : Nat) (sp : Addr) :
    ∃ R ∈ wch p S sig kp sp, Region.Sub ⟨at' S a, 4⟩ R := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · refine ⟨_, tailA_mem k hk S sig kp sp, ?_⟩
    have e := sub_tailA (p := p) (S := S) (k := k) (a := a - Layout.laneA k) (l := 4) (by omega_using [hA])
      (by omega_using [hA])
    rwa [Nat.add_sub_cancel' (by omega_using [hA])] at e
  · refine ⟨_, tailB_mem k hk S sig kp sp, ?_⟩
    have e := sub_tailB (p := p) (S := S) (k := k) (a := a - Layout.laneB k) (l := 4) (by omega_using [hB])
      (by omega_using [hB])
    rwa [Nat.add_sub_cancel' (by omega_using [hB])] at e

theorem InTail.lo {a : Nat} (h : InTail p a) : 3216 ≤ a := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq] at hA; omega_using [hA]
  · rw [laneB_eq] at hB; omega_using [hB]

theorem InTail.hi {a : Nat} (h : InTail p a) : a + 4 ≤ 12560 := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq, strideA_eq] at hA; omega_using [hA, hk]
  · rw [laneB_eq, strideB_eq] at hB; omega_using [hB, hk]

variable {is : List Instr} {Q : State → Prop}

/-- `setFieldR` in a lane tail, with `Base`. -/
theorem setFieldR_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {a : Nat}
    {r : Reg} (hr9 : r ≠ .r9) (ha : InTail p a) (hr : (t.gpr r).toNat < 2 ^ 32)
    (k : ∀ t', Base hE t' → (∀ g, g ≠ .r9 → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR .r19 a r ++ is)) t Q := by
  have hhi := ha.hi
  refine setFieldR_ok ⟨by decide, by decide⟩ hr9 (by omega_using [hhi]) hr
    (by rw [hb.r19]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hb.r19] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp σ.sp
  exact k t' (hb.step f.rd f.wr f.sp (fun g hg => f.gpr g (ne_of_mem hg (by decide))) hR hs f.frame
    (saved_keep f.frame ha.lo (by omega_using [hhi]))) f.gpr f.bytes f.frame

/-- `setField` in a lane tail, with `Base`. -/
theorem setField_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {a v : Nat}
    (ha : InTail p a) (hv : FieldV v)
    (k : ∀ t', Base hE t' → (∀ g, g ≠ .r9 → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte v 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setField .r19 a v ++ is)) t Q := by
  have hhi := ha.hi
  refine setField_ok ⟨by decide, by decide⟩ (by omega_using [hhi]) hv
    (by rw [hb.r19]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hb.r19] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp σ.sp
  exact k t' (hb.step f.rd f.wr f.sp (fun g hg => f.gpr g (ne_of_mem hg (by decide))) hR hs f.frame
    (saved_keep f.frame ha.lo (by omega_using [hhi]))) f.gpr f.bytes f.frame

/-- Four bytes of `scratch` that writes of four bytes elsewhere leave. -/
theorem keep4 {m m' : Mem} {S : Addr} {as : List Nat} (hf : Frame (as.map fun a => ⟨at' S a, 4⟩) m m') {b : Nat}
    (h : ∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) :
    bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  bytesAt_frame hf (fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact Entry.dscr (Or.symm (h a ha).1) hb (h a ha).2) (by decide)

theorem Entry.kp_lt (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) : kp + 4 ≤ 1040 := by
  have h2 : (kp + 4) * 16 ≤ (kp + 4) * p.n := Nat.mul_le_mul_left _ hz.n16
  have h3 := hE.kpN
  rw [nodeSlots_eq] at h3
  omega_using [h2, h3]

/-! ## The setup -/

/-- Lane `k`'s fields after the setup. -/
structure LaneSet (p : Params) (m : Mem) (S : Addr) (kp k : Nat) : Prop where
  a20 : fA p m S k 20 = toByte (kp + k) 4
  b16 : fB p m S k 16 = toByte 1 4
  b20 : fB p m S k 20 = toByte (kp + k) 4
  b24 : fB p m S k 24 = toByte 0 4
  b28 : fB p m S k 28 = toByte 0 4

/-- The fields of lane `k` that the setup writes. -/
def setupOffs (p : Params) (k : Nat) : List Nat :=
  [Layout.laneA k + p.n + 20, Layout.laneB k + p.n + 20, Layout.laneB k + p.n + 16, Layout.laneB k + p.n + 24,
    Layout.laneB k + p.n + 28]

theorem setupOffs_tail (hz : Sz p) {k : Nat} (hk : k < 4) : ∀ a ∈ setupOffs p k, InTail p a := by
  have := hz.n32
  intro a ha
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, hk, Or.inl (by rw [strideA_eq]; omega_using [this])⟩
  all_goals exact ⟨k, hk, Or.inr (by rw [strideB_eq]; omega_using [this])⟩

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

theorem setupLane_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k : Nat} (hk : k < 4)
    {t : State} (hb : Base hE t) (hl : ∀ k' < k, LaneSet p t.mem S kp k') :
    WP isa (.block (([.addi .r10 .r20 k] : List Instr) ++
      setFieldR .r19 (Layout.laneA k + (L p).adrsOff + 20) .r10 ++
      setFieldR .r19 (Layout.laneB k + (L p).adrsOff + 20) .r10 ++
      setField .r19 (Layout.laneB k + (L p).adrsOff + 16) 1 ++ setField .r19 (Layout.laneB k + (L p).adrsOff + 24) 0 ++
      setField .r19 (Layout.laneB k + (L p).adrsOff + 28) 0)) t
      (fun t' => (Base hE t' ∧ ∀ k' < k + 1, LaneSet p t'.mem S kp k') ∧
        Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have ht := setupOffs_tail hz hk
  simp only [List.append_assoc, List.cons_append, List.nil_append, Layout.adrsOff]
  refine wp_addi (by decide) (by omega_using [hk]) fun t₂ u₂ => ?_
  have hr10 : t₂.gpr .r10 = BitVec.ofNat 64 (kp + k) := by
    rw [u₂.gpr, hb.r20, ← BitVec.ofNat_add]
  have hb₂ : Base hE t₂ := hb.regs u₂.mem u₂.rd u₂.wr u₂.sp (fun g hg => u₂.other _ (ne_of_mem hg (by decide)))
  have hv : (t₂.gpr .r10).toNat = kp + k := by
    rw [hr10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hkp, hk])]
  have hlt : (t₂.gpr .r10).toNat < 2 ^ 32 := by rw [hv]; omega_using [hkp, hk]
  rw [← List.append_nil (setField .r19 (Layout.laneB k + p.n + 28) 0)]
  refine setFieldR_base hE hb₂ (by decide) (ht _ (by simp [setupOffs])) hlt fun t₃ b₃ g₃ y₃ f₃ => ?_
  have hr3 : t₃.gpr .r10 = t₂.gpr .r10 := g₃ _ (by decide)
  refine setFieldR_base hE b₃ (by decide) (ht _ (by simp [setupOffs])) (by rw [hr3]; exact hlt)
    fun t₄ b₄ _ y₄ f₄ => ?_
  refine setField_base hE b₄ (ht _ (by simp [setupOffs])) (by decide) fun t₅ b₅ _ y₅ f₅ => ?_
  refine setField_base hE b₅ (ht _ (by simp [setupOffs])) (by decide) fun t₆ b₆ _ y₆ f₆ => ?_
  refine setField_base hE b₆ (ht _ (by simp [setupOffs])) (by decide) fun t₇ b₇ _ y₇ f₇ => ?_
  rw [hr3, hv] at y₄
  rw [hv] at y₃
  have hf : Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t₇.mem := by
    have := frame_cat (frame_cat (frame_cat (frame_cat f₃ f₄) f₅) f₆) f₇
    rw [u₂.mem] at this; exact this
  refine WP.block_nil ⟨⟨b₇, ?_⟩, hf⟩
  intro k' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt' | rfl
  · exact (hl k' hlt').keep hz hk hlt' hf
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

/-- What holds after the setup. -/
structure SetupPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t : State) : Prop where
  base : Base hE t
  r21 : t.gpr .r21 = 0
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  scr : Frame [⟨S, Layout.oSigTmp⟩] σ.mem t.mem

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

theorem setup_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (.block (Wots.pro ++ Wots.setup (L p))) σ (SetupPost hE) := by
  rw [Wots.pro, List.append_assoc]
  refine WP.block_append (WP.mono (saves_ok hE) fun t ht => ?_)
  simp only [Thash4.mov, List.cons_append, List.nil_append]
  refine wp_addi (by decide) (by decide) fun t₁ u₁ => wp_addi (by decide) (by decide) fun t₂ u₂ =>
    wp_addi (by decide) (by decide) fun t₃ u₃ => wp_addi (by decide) (by decide) fun t₄ u₄ => ?_
  have hb : Base hE t₄ := by
    refine ⟨by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd, ht.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr, ht.wr],
      by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp, ht.sp],
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, ht.gpr _ (by decide),
        hE.r3, add0],
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), ht.gpr _ (by decide),
        hE.r4, add0],
      by rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), ht.gpr _ (by decide),
        hE.r5, add0],
      by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), ht.gpr _ (by decide),
        hE.r6, add0],
      fun r hr => ?_, fun i hi => by
        rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
        exact ht.saved i hi (by omega_using [hi]), ?_⟩
    · have h₁ : r ≠ .r19 := ne_of_mem hr (by decide)
      have h₂ : r ≠ .r20 := ne_of_mem hr (by decide)
      have h₃ : r ≠ .r23 := ne_of_mem hr (by decide)
      have h₄ : r ≠ .r24 := ne_of_mem hr (by decide)
      rw [u₄.other _ h₄, u₃.other _ h₃, u₂.other _ h₂, u₁.other _ h₁, ht.gpr _ (ne_of_mem hr (by decide))]
    · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
      exact ht.frame.mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact frame0_mem S sig kp _
  rw [Wots.setup]
  have hn := hz.n32
  have hsub : ∀ {a l : Nat}, a + l ≤ Layout.oSigTmp → Region.Sub ⟨at' S a, l⟩ ⟨S, Layout.oSigTmp⟩ :=
    fun h => Offset.sub_base S h
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun j t => (Base hE t ∧ ∀ k' < j, LaneSet p t.mem S kp k') ∧
      Frame [⟨S, Layout.oSigTmp⟩] σ.mem t.mem)
    ⟨⟨hb, fun _ h => absurd h (by omega_using [])⟩, by
      rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
      exact ht.frame.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, hsub (by rw [oFrame0_eq, frameLen_eq, oSigTmp_eq]; decide)⟩⟩
    fun j hj t ht => WP.mono (setupLane_ok hE hz hj ht.1.1 ht.1.2) fun t' h => ⟨h.1, ht.2.trans (h.2.sub fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      refine ⟨_, List.mem_singleton_self _, hsub ?_⟩
      simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq, oSigTmp_eq] <;>
        omega_using [hj, hn])⟩) fun t ht => ?_)
  refine wp_li (by decide) fun t' u => WP.block_nil ⟨ht.1.1.regs u.mem u.rd u.wr u.sp (fun g hg => u.other g (ne_of_mem hg (by decide))),
    by rw [u.gpr]; rfl, by rw [u.mem]; exact ht.1.2, by rw [u.mem]; exact ht.2⟩

/-! ## What `wotsLeaves4` never changes -/

/-- A range of `scratch` outside what `wch` allows to change: frames 1 to 3,
the keys, the digest, the digits, …, and the lanes' `PK.seed` and `a16`. -/
def Out (p : Params) (a l : Nat) : Prop :=
  (1152 ≤ a ∧ a + l ≤ 3216) ∨ (3216 ≤ a ∧ a + l ≤ 3728 ∧ (a - 3216) % 128 + l ≤ p.n + 16) ∨
    (3728 ≤ a ∧ a + l ≤ 12560 ∧ (a - 3728) % 2208 + l ≤ p.n + 16)

theorem Out.disj (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l : Nat} (h : Out p a l) :
    ∀ R ∈ wch p S sig kp σ.sp, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have ha : a + l ≤ 12560 := by unfold Out at h; omega_using [h]
  intro R hR
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hR
  rcases hR with (((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl) | rfl | rfl
  · exact Offset.disjoint_base S (by simp only [workUsed]; unfold Out at h; omega_using [h]) (by omega_using [ha])
  · exact Entry.dscr (by rw [oFrame0_eq, frameLen_eq]; unfold Out at h; omega_using [h]) (by omega_using [ha]) (by decide)
  · exact Entry.dscr (by unfold Out at h; rw [laneA_eq, strideA_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneA_eq, strideA_eq]; omega_using [hk, hn])
  · exact Entry.dscr (by unfold Out at h; rw [laneB_eq, strideB_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneB_eq, strideB_eq]; omega_using [hk, hn])
  · have hkp : kp * p.n + 4 * p.n ≤ 16640 := by have := hE.kpN; rw [nodeSlots_eq, Nat.add_mul] at this; exact this
    exact Entry.dscr (by rw [oN_eq]; omega_using [ha, hkp]) (by omega_using [ha]) (by rw [oN_eq]; omega_using [hkp])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base S (by rw [oSigTmp_eq]; omega_using [ha]))).symm
  · exact (hE.stk.sub_right (sub_scr (by omega_using [ha]))).symm

theorem Base.bytes {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {a l : Nat} (h : Out p a l) : bytesAt t.mem (at' S a) l = bytesAt σ.mem (at' S a) l :=
  bytesAt_frame hb.frame (h.disj hE hz) (by unfold Out at h; omega_using [h])

theorem Base.env {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    (famOf p).tab_frame hE.env.tab hb.frame (Out.disj hE hz (a := tabOff) (l := tabLen)
      (by unfold Out; simp only [tabOff, tabLen]; omega_using []))⟩
  · rw [hb.bytes hz (by unfold Out; rw [laneA_eq]; right; left; omega_using [hk, hn])]; exact hE.env.seedA k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneB_eq]; right; right; omega_using [hk, hn])]; exact hE.env.seedB k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneA_eq]; right; left; omega_using [hk, hn])]; exact hE.env.adrsA k hk
  · rw [hb.bytes hz (by unfold Out; rw [laneB_eq]; right; right; omega_using [hk, hn])]; exact hE.env.adrsB k hk

theorem Base.sk {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    SkAt p t.mem S skSeed := by
  have hn := hz.n32
  unfold SkAt; rw [hb.bytes hz (by unfold Out; rw [oSkSeed_eq]; left; omega_using [hn])]; exact hE.sk

theorem Base.digit {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {i : Nat} (hi : i < p.len) : t.mem (at' S (Layout.oDigits + i)) = σ.mem (at' S (Layout.oDigits + i)) := by
  have hn := hz.n32; have hl := hz.len
  have := hb.frame.bytes (R := ⟨at' S (Layout.oDigits + i), 1⟩)
    (Out.disj hE hz (by unfold Out; rw [oDigits_eq]; left; omega_using [hi, hn, hl])) (by show 1 ≤ 2 ^ 64; decide)
    (i := 0) (by show 0 < 1; decide)
  simpa using this

/-! ## The calls of `thash4` -/

/-- `Base` through a change of memory in ranges of `wch` away from the saved registers. -/
theorem Base.ofFrame {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ wch p S sig kp σ.sp, Region.Sub r R)
    (hsv : ∀ r ∈ rs, Region.Disjoint (saveR S) r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r19],
    by rw [hg _ (by simp), hb.r20], by rw [hg _ (by simp), hb.r23], by rw [hg _ (by simp), hb.r24],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by
      rw [hf.readW (r := ⟨at' S (Layout.oSave 0 i), 8⟩) (by simp [Region.Contains])
        (fun r hr => (hsv r hr).sub_left (by
          rw [oSave_eq]
          show Region.Sub ⟨S + BitVec.ofNat 64 (1024 + 8 * i), 8⟩ ⟨S + BitVec.ofNat 64 1024, 56⟩
          rw [← ofNat_add']; exact Offset.sub_base _ (by omega_using [hi]))) (by decide), hb.saved i hi],
    hb.frame.trans (hf.sub hs)⟩

/-- The lanes of `A` or of `B`. -/
def Lanes (o st : Nat) : Prop := (o = 3216 ∧ st = 128) ∨ (o = 3728 ∧ st = 2208)

theorem Lanes.out_sub {o st : Nat} (h : Lanes o st) (hz : Sz p) {j : Nat} (hj : j < 4) (S sig : Addr) (kp : Nat)
    (sp : Addr) : ∃ R ∈ wch p S sig kp sp, Region.Sub ⟨at' S (o + j * st + p.n + 32), p.n⟩ R := by
  have hn := hz.n32
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, tailA_mem j hj S sig kp sp, ?_⟩
    have e := sub_tailA (p := p) (S := S) (k := j) (a := p.n + 32) (l := p.n) (by omega_using [])
      (by rw [strideA_eq]; omega_using [hn])
    rwa [laneA_eq, show 3216 + 128 * j + (p.n + 32) = 3216 + j * 128 + p.n + 32 by omega_using []] at e
  · refine ⟨_, tailB_mem j hj S sig kp sp, ?_⟩
    have e := sub_tailB (p := p) (S := S) (k := j) (a := p.n + 32) (l := p.n) (by omega_using [])
      (by rw [strideB_eq]; omega_using [hn])
    rwa [laneB_eq, show 3728 + 2208 * j + (p.n + 32) = 3728 + j * 2208 + p.n + 32 by omega_using []] at e

/-- What a call of `thash4` changes is in `wch`, away from the saved registers. -/
theorem t4Changes_ok (hz : Sz p) {o st : Nat} (hl : Lanes o st) (S sig : Addr) (kp : Nat) {sp : Addr}
    (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) :
    ∀ r ∈ t4ch p.n S o st sp, (∃ R ∈ wch p S sig kp sp, Region.Sub r R) ∧ Region.Disjoint (saveR S) r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · refine ⟨hl.out_sub hz hj S sig kp sp, Entry.dscr ?_ (by decide) ?_⟩ <;>
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn]
  · exact ⟨⟨_, work_mem S sig kp sp, fun _ h => h⟩, Offset.disjoint_base S (by decide) (by decide)⟩
  · exact ⟨⟨_, stk_mem S sig kp sp, fun _ h => h⟩, (hstk.sub_right (sub_scr (by decide))).symm⟩

/-- What the arguments of a call of `thash4` on the lanes at `o` leave, from `t`. -/
structure ArgsPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t u : State) (o st len : Nat) : Prop where
  base : Base hE u
  mem : u.mem = t.mem
  gpr : ∀ g ∉ [Reg.r3, .r4, .r5, .r6, .r7], u.gpr g = t.gpr g
  r3 : u.gpr .r3 = at' S o
  r4 : u.gpr .r4 = BitVec.ofNat 64 st
  r5 : u.gpr .r5 = BitVec.ofNat 64 len
  r6 : u.gpr .r6 = at' S (o + p.n + 32)
  r7 : u.gpr .r7 = S

theorem thashArgs_eq (L : Layout) {o : Nat} (ho : o < 2 ^ 15) (st len : Nat) :
    thashArgs L o st len = [.addi .r3 .r19 o, .li .r4 st, .li .r5 len, .addi .r6 .r3 L.msgOff, .addi .r7 .r19 0] := by
  simp [thashArgs, lea, ho, Thash4.mov]

/-- The arguments of a call of `thash4` on the lanes at `o`, from a state with `Base`. -/
theorem targs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {o st len : Nat} (hl : Lanes o st)
    (hll : len ≤ st) {t : State} (hb : Base hE t) :
    WP isa (.block (thashArgs (L p) o st len)) t (fun u => ArgsPost hE t u o st len) := by
  have hn := hz.n32
  have hst : st < 2 ^ 15 := by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have ho : o < 2 ^ 15 := by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [thashArgs_eq _ ho]
  refine wp_addi (by decide) ho fun t₁ u₁ => wp_li hst fun t₂ u₂ => wp_li (by omega_using [hst, hll]) fun t₃ u₃ =>
    wp_addi (by decide) (by simp only [Layout.msgOff]; omega_using [hn]) fun t₄ u₄ =>
      wp_addi (by decide) (by decide) fun t₅ u₅ => WP.block_nil ?_
  have hm : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg : ∀ g ∉ [Reg.r3, .r4, .r5, .r6, .r7], t₅.gpr g = t.gpr g := fun g h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [u₅.other _ h.2.2.2.2, u₄.other _ h.2.2.2.1, u₃.other _ h.2.2.1, u₂.other _ h.2.1, u₁.other _ h.1]
  have h0 : t₁.gpr .r3 = at' S o := by rw [u₁.gpr, hb.r19]
  refine ⟨hb.regs hm (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]) (fun g h' => hg g (by revert h'; revert g; decide)), hm, hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), h0]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr]
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), h0]
    simp only [Layout.msgOff]
    rw [ofNat_add', Nat.add_assoc]
  · rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.r19, add0]

theorem pres_not_args : ∀ r ∈ preserved, r ∉ [Reg.r3, .r4, .r5, .r6, .r7] := by decide

/-- A call of `thash4` on the lanes at `o`, from a state with `Base`. -/
theorem tcall_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {o st len : Nat} (hl : Lanes o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len)
    {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Base hE t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (o + j * st + p.n + 32)) p.n =
        (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S (o + j * st)) len) p.n) →
      Frame (t4ch p.n S o st σ.sp) t.mem t'.mem → Q t') :
    WP isa (thashCall (L p) name T.code o st len) t Q := by
  have hn := hz.n32
  refine WP.seq (WP.mono (targs_ok hE hz hl hll hb) fun t₅ a => ?_)
  have hb₅ := a.base
  have hm := a.mem
  refine t4call_ok T name (s := t₅) (S := S) (o := o) (st := st) (len := len)
    (hE.scr_mem hb₅.wr) hE.scr_fit
    (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) a.r3 a.r4 a.r5 a.r6 a.r7
    hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega_using [hn]) hlo
    (by rw [hb₅.sp]; exact hE.reg.sp_le) (by rw [hb₅.sp]; exact hE.stk)
    ((hb₅.env hz).tabAt (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hm] at h₆ h₇
  rw [hb₅.sp] at h₇
  have hc := t4Changes_ok hz hl S sig kp hE.stk
  have hpr : ∀ r ∈ preserved, t'.gpr r = t.gpr r := fun r hr => by
    rw [h₄ r hr]
    exact a.gpr _ (pres_not_args r hr)
  exact k t' (hb₅.ofFrame h₁ h₂ h₃ (fun g hg' => h₄ g (by revert hg'; revert g; decide))
      (by rw [hm]; exact h₇) (fun r hr => (hc r hr).1) fun r hr => (hc r hr).2)
    hpr h₆ h₇

end VG.Proof.SlhDsa.PPC64LE.Wots4
