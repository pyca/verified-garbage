module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Tree
public import VerifiedGarbage.Proof.SlhDsa.LevelsSpec
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on PPC64LE: `levels`, its entry, prologue and alignment

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsBase.lean`): a call of `thash4`
on the lanes of the working space (`t4call_ok`, by `WP.call`: `thash4`
makes no frames), the facts of the entry state the proof uses (`Entry`),
what holds at every point of the code (`Base`: the registers that hold
`scratch` and the nodes, the callee-saved registers the code does not use,
the caller's registers and return address in frame 3, the parameters in
frame 3, and the frame of what the function may change), the prologue, and
the alignment of the three shifted values to the first height (`align`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Levels

open VG VG.PPC64LE VG.Proof.SlhDsa.PPC64LE.Blocks
open VG.Proof.X25519.PPC64LE (wp_subi wp_lsr eval_nonzero eval_zero)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

/-! ## The family, and `Env` -/

/-- What the code needs of the family of a parameter set it is built for. -/
theorem fok {p : Params} (h : Sz p) : FamOk p := FamOk.of_fam7 h.fam

theorem keyA {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte} (h : Env p m S pk a16) :
    bytesAt m (at' S 3216) p.n = pk := h.seedA 0 (by decide)

theorem pk_len {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte} (h : Env p m S pk a16) :
    pk.length = p.n := by
  rw [← h.seedA 0 (by decide), bytesAt_length']

theorem a16_len {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte} (h : Env p m S pk a16) :
    a16.length = 16 := by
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

theorem toNat_at' {S : Addr} {o : Nat} (hfit : S.toNat + 65536 ≤ 2 ^ 64) (ho : o < 65536) :
    (at' S o).toNat = S.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega_using [ho]),
    Nat.mod_eq_of_lt (by omega_using [hfit, ho])]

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
  · rw [toNat_at' hfit (by omega_using [hol, ho, hlp, hll])]; omega_using [hol, hfit]
  · simp only [workLen]; omega_using [hfit]
  · exact hlp
  · exact hlm
  · exact hll
  · rw [ofNat_add', Nat.add_assoc]
  · exact hno
  · exact hsp
  · exact hstk.sub_right (Offset.sub_base S (by omega_using [hol]))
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

/-! ## Bytes and frames -/

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

/-- Two ranges of `scratch`. -/
theorem dscr {S : Addr} {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint S h (by omega_using [ha]) (by omega_using [hb])

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : Addr} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dscr (Or.symm h) hb ha) (by omega_using [hb])

theorem bytesAt_split (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, ofNat_add', Nat.add_assoc]

/-- A lane's `PK.seed`, address and message. -/
theorem lane_msg (m : Mem) (S : Addr) (b n L : Nat) :
    bytesAt m (at' S b) (n + 32 + L) = bytesAt m (at' S b) n ++ (bytesAt m (at' S (b + n)) 16 ++
      (bytesAt m (at' S (b + n + 16)) 4 ++ (bytesAt m (at' S (b + n + 20)) 4 ++ (bytesAt m (at' S (b + n + 24)) 4 ++
        (bytesAt m (at' S (b + n + 28)) 4 ++ bytesAt m (at' S (b + n + 32)) L))))) := by
  rw [show n + 32 + L = n + (16 + (4 + (4 + (4 + (4 + L))))) by omega_using [], bytesAt_split, bytesAt_split,
    bytesAt_split, bytesAt_split, bytesAt_split, bytesAt_split]

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : Addr) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

theorem getLsbD_read (m : Mem) : ∀ (n : Nat) (a : Addr) (i : Nat), i < 8 * n →
    (m.read a n).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
  | 0, _, _, h => absurd h (by omega_using [])
  | n + 1, a, i, h => by
    simp only [Mem.read, BitVec.getLsbD_append]
    by_cases hi : i < 8
    · simp [hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · simp only [hi, ite_false]
      rw [getLsbD_read m n (a + 1) (i - 8) (by omega_using [h, hi])]
      have e1 : (i - 8) / 8 = i / 8 - 1 := by omega_using []
      have e2 : (i - 8) % 8 = i % 8 := by omega_using [hi]
      rw [e1, e2]
      congr 2
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
      omega_using [hi]

/-- The low word of a 64-bit load. -/
theorem readW64_lo (m : Mem) (a : Addr) : (m.readW a 64).extractLsb' 0 32 = m.readW a 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add, Mem.readW,
    BitVec.getLsbD_setWidth, show i < 64 by omega_using [hi]]
  rw [getLsbD_read m _ a i (by omega_using [hi]), getLsbD_read m _ a i (by omega_using [hi])]

theorem readW32_toNat {m : Mem} {a : Addr} (h : (m.readW a 64).toNat < 2 ^ 32) :
    ((m.readW a 32).setWidth 64).toNat = (m.readW a 64).toNat := by
  rw [← readW64_lo, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (by omega_using [h]), Nat.mod_eq_of_lt (by omega_using [h])]

theorem wp_range_map {f : Nat → Instr} {P : Nat → State → Prop} (K : Nat) {s : State} (h0 : P 0 s)
    (hs : ∀ j < K, ∀ t, P j t → WP isa (.block [f j]) t (P (j + 1))) :
    WP isa (.block ((List.range K).map f)) s (P K) := by
  rw [List.map_eq_flatMap]
  exact wp_range_flatMap K h0 hs

/-! ## Loop conditions -/

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
   fun h => by rw [h]⟩

theorem sub_ne_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h ((ofNat_eq_iff ha hb).mp (by
      have := congrArg (· + BitVec.ofNat 64 b) e
      rw [BitVec.sub_add_cancel] at this; exact this.trans (by simp)))
    rw [decide_eq_false h]; simpa using this

/-- A loop's condition, `r9 ≠ 0`, for `r9 = a - b`. -/
theorem eval_nz {s : State} {a b : Nat} (h : s.gpr .r9 = BitVec.ofNat 64 a - BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : isa.eval (.nonzero .d .r9) s = some (!decide (a = b)) := by
  rw [eval_nonzero, h, sub_ne_zero ha hb]

/-- `r = 0`, for `r = a`. -/
theorem eval_z {s : State} {r : Reg} {a : Nat} (h : s.gpr r = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    isa.eval (.zero .d r) s = some (decide (a = 0)) := by
  rw [eval_zero, h]
  by_cases e : a = 0
  · subst e; rfl
  · rw [decide_eq_false e]
    have : BitVec.ofNat 64 a ≠ 0 := fun h' => e (by
      have := congrArg BitVec.toNat h'; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this)
    simpa using this

/-! ## The layout, as numbers -/

theorem oSave3_eq (i : Nat) : Layout.oSave 3 i = 1408 + 8 * i := rfl
theorem oVar3_eq (i : Nat) : Layout.oVar 3 i = 1496 + 8 * i := rfl
theorem oFrame3_eq : Layout.oFrame 3 = 1408 := rfl
theorem var_eq (i : Nat) : Tree.var i = 1496 + 8 * i := rfl
theorem laneA_eq (k : Nat) : Layout.laneA k = 3216 + 128 * k := rfl
theorem oN_eq : Layout.oN = 12560 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 30224 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem frameLen_eq : Layout.frameLen = 128 := rfl

/-! ## The entry state -/

variable (p : Params)

/-- What the proof uses of the entry state `σ`: `scratch` `S`, the
authentication path `AU`, `idx`, the number `c = 2^h` of nodes, the first
height `z₀`, and the parameters of frame 3. -/
structure Entry (σ : State) (S AU : Addr) (idx c h z₀ : Nat) (pkSeed a16 : List Byte) : Prop where
  r3 : σ.gpr .r3 = S
  r4 : σ.gpr .r4 = at' S Layout.oN
  r5 : σ.gpr .r5 = BitVec.ofNat 64 c
  r6 : σ.gpr .r6 = BitVec.ofNat 64 z₀
  r7 : σ.gpr .r7 = AU
  r8 : σ.gpr .r8 = BitVec.ofNat 64 idx
  reg : Regions σ S [] ⟨AU, h * p.n⟩
  env : Env p σ.mem S pkSeed a16
  h_pos : 1 ≤ h
  h_le : z₀ + h ≤ 14
  cnt : c = 2 ^ h
  cap : (c + 8) * p.n ≤ 32 * Layout.nodeSlots
  idx32 : idx < 2 ^ 32
  v0 : (varAt σ.mem S 3 0).toNat < 2 ^ 32
  v1 : (varAt σ.mem S 3 1).toNat < 2 ^ 32
  v2 : (varAt σ.mem S 3 2).toNat < 2 ^ 32
  v3 : (varAt σ.mem S 3 3).toNat < 2 ^ 32

/-- What `levels` may change: the contract's, and the path. -/
abbrev lch (S AU : Addr) (c h : Nat) (sp : Addr) : List Region :=
  levelsChanges p S (at' S Layout.oN) c ++ [⟨AU, h * p.n⟩, below sp t4Stack]

/-- The callee-saved registers the code does not use, which it keeps. -/
abbrev KR : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r28, .r29, .r30, .r31]

/-- The registers `levels` keeps fixed: `scratch`, the nodes, and those it does not use. -/
abbrev LR : List Reg := [.r19, .r20, .r2, .r14, .r15, .r16, .r17, .r18, .r28, .r29, .r30, .r31]

theorem lr_ne {r : Reg} (h : r ∈ LR) (x : Reg) (hx : x ∉ LR := by decide) : r ≠ x := fun e => hx (e ▸ h)

theorem kr_lr {r : Reg} (h : r ∈ KR) : r ∈ LR := by
  simp only [KR, LR, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Slot `i` of frame 3, as the prologue fills it: the registers `saved`, then the return address. -/
def sv (σ : State) (i : Nat) : BitVec 64 := if i < 9 then σ.gpr (Tree.saved.getD i .r19) else σ.lr

variable {p} {σ : State} {S AU : Addr} {idx c h z₀ : Nat} {pkSeed a16 : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r19 : s.gpr .r19 = S
  r20 : s.gpr .r20 = at' S Layout.oN
  keep : ∀ r ∈ KR, s.gpr r = σ.gpr r
  saved : ∀ i < 10, s.mem.readW (at' S (Layout.oSave 3 i)) 64 = sv σ i
  vars : ∀ i < 4, s.mem.readW (at' S (Layout.oVar 3 i)) 64 = σ.mem.readW (at' S (Layout.oVar 3 i)) 64
  frame : Frame (lch p S AU c h σ.sp) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S AU idx c h z₀ pkSeed a16)
include hE

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self ..

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  ⟨⟨S, 65536⟩, hE.scr_mem hw, Offset.contains_base S h (by
    have := hE.reg.scr_fit; simp only [scratchLen] at this; omega_using [this, h])⟩

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n := by
  obtain ⟨r, hr', hc⟩ := hE.inScr hw h
  exact ⟨r, List.mem_append_right _ hr', hc⟩

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

/-- The stack below the stack pointer is apart from `scratch`. -/
theorem stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := hE.reg.stk_scr

/-- A range of the path is writable. -/
theorem inAU {s : State} (hw : s.wr = σ.wr) {o n : Nat} (hl : o + n ≤ h * p.n) (hn : 0 < n) :
    InRegions s.wr (AU + BitVec.ofNat 64 o) n :=
  ⟨⟨AU, h * p.n⟩, by rw [hw, hE.reg.wr_eq]; simp, Offset.contains_base AU hl (by
    have hf := hE.reg.out_fit; simp only at hf; omega_using [hf, hl, hn])⟩

/-- A range of the path and one of `scratch` below `oSigTmp`. -/
theorem dAU {o l a m : Nat} (hl : o + l ≤ h * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨AU + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base AU hl)).sub_right (Offset.sub_base S ha)

theorem c_le (hz : Sz p) : c ≤ 2 ^ 13 := by
  have := hE.cap; rw [nodeSlots_eq] at this
  have h16 : (c + 8) * 16 ≤ (c + 8) * p.n := Nat.mul_le_mul_left _ hz.n16
  have hc := hE.cnt
  omega_using [this, h16, hc]

theorem nodes_fit : Layout.oN + (c + 8) * p.n ≤ 29200 := by
  have := hE.cap; rw [nodeSlots_eq] at this; rw [oN_eq]; omega_using [this]

end Entry

/-! ## `Base`, through writes -/

/-- The saved registers, the return address and the parameters, in frame 3. -/
abbrev frameR (S : Addr) : Region := ⟨at' S 1408, 128⟩

theorem Base.regs {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r19],
    by rw [hg _ (by simp), hb.r20], fun r hr => by rw [hg _ (kr_lr hr), hb.keep r hr],
    fun i hi => by rw [hm, hb.saved i hi], fun i hi => by rw [hm, hb.vars i hi], by rw [hm]; exact hb.frame⟩

/-- `Base` through a change of memory in ranges of `lch` away from frame 3. -/
theorem Base.ofFrame {hE : Entry p σ S AU idx c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ lch p S AU c h σ.sp, Region.Sub r R)
    (hsv : ∀ r ∈ rs, Region.Disjoint (frameR S) r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r19],
    by rw [hg _ (by simp), hb.r20], fun r hr => by rw [hg _ (kr_lr hr), hb.keep r hr],
    fun i hi => by
      rw [hf.readW (r := ⟨at' S (Layout.oSave 3 i), 8⟩) (by simp [Region.Contains])
        (fun r hr => (hsv r hr).sub_left (by
          rw [oSave3_eq]; exact Offset.sub S (by omega_using []) (by omega_using [hi]))) (by decide), hb.saved i hi],
    fun i hi => by
      rw [hf.readW (r := ⟨at' S (Layout.oVar 3 i), 8⟩) (by simp [Region.Contains])
        (fun r hr => (hsv r hr).sub_left (by
          rw [oVar3_eq]; exact Offset.sub S (by omega_using []) (by omega_using [hi]))) (by decide), hb.vars i hi],
    hb.frame.trans (hf.sub hs)⟩

/-! ## The prologue -/

/-- The parameters of frame 3, at entry. -/
abbrev capB (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 0).toNat
abbrev baseA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 1).toNat
abbrev tyA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 2).toNat
abbrev kpA (σ : State) (S : Addr) : Nat := (varAt σ.mem S 3 3).toNat

theorem shr1 {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega_using [hx])]

theorem div_pow_succ (x m : Nat) : x / 2 ^ m / 2 = x / 2 ^ (m + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The shifted values at the `m`-th step of the alignment, and the other
registers of the prologue. -/
structure SH (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (m : Nat) (t : State) : Prop where
  base : Base hE t
  r21 : t.gpr .r21 = AU
  r22 : t.gpr .r22 = BitVec.ofNat 64 z₀
  r23 : t.gpr .r23 = BitVec.ofNat 64 c
  r25 : t.gpr .r25 = BitVec.ofNat 64 (idx / 2 ^ m)
  r26 : t.gpr .r26 = BitVec.ofNat 64 (capB σ S / 2 ^ m)
  r27 : t.gpr .r27 = BitVec.ofNat 64 (baseA σ S / 2 ^ (m + 1))
  fr : Frame [frameR S] σ.mem t.mem

theorem pro_eq : Tree.pro = saveRegsAt 1408 .r3 Tree.saved ++
    ([Thash4.mov .r19 .r3, Thash4.mov .r20 .r4, Thash4.mov .r23 .r5, Thash4.mov .r22 .r6, Thash4.mov .r21 .r7,
      Thash4.mov .r25 .r8, .load .d .r26 .r19 1496, .load .d .r27 .r19 1504, .lsr .d .r27 .r27 1] : List Instr) := rfl

theorem varAt_ofNat (m : Mem) (S : Addr) (f i : Nat) : m.readW (at' S (Layout.oVar f i)) 64 =
    BitVec.ofNat 64 (varAt m S f i).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem saved_getD {i : Nat} (h : i < Tree.saved.length) : Tree.saved[i] = Tree.saved.getD i .r19 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem pro_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) : WP isa (.block Tree.pro) σ (SH hE 0) := by
  rw [pro_eq]
  have hfit := hE.scr_fit
  refine saveRegsAt_ok (by decide) ⟨by decide, by decide⟩ (by decide)
    (by rw [hE.r3]; exact hE.inScr rfl (by decide)) fun t k₀ hlr hsv hf => ?_
  rw [hE.r3] at hlr hsv hf
  rw [show Tree.saved.length = 9 from rfl] at hlr hf
  have hsaved : ∀ i < 10, t.mem.readW (at' S (Layout.oSave 3 i)) 64 = sv σ i := fun i hi => by
    by_cases h9 : i < 9
    · rw [sv, ite_eq_left h9, ← saved_getD h9]; exact hsv i h9
    · have e : i = 9 := by omega_using [hi, h9]
      subst e; rw [sv, ite_eq_right (by decide)]; exact hlr
  have hfr : Frame [frameR S] σ.mem t.mem := hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  have hvars : ∀ i < 4, t.mem.readW (at' S (Layout.oVar 3 i)) 64 = σ.mem.readW (at' S (Layout.oVar 3 i)) 64 :=
    fun i hi => hf.readW (r := ⟨at' S (Layout.oVar 3 i), 8⟩) (by simp [Region.Contains])
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact dscr (Or.inr (by rw [oVar3_eq]; omega_using [])) (by rw [oVar3_eq]; omega_using [hi]) (by decide))
      (by decide)
  have hfr' : Frame (lch p S AU c h σ.sp) σ.mem t.mem := hfr.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨at' S (Layout.oFrame 3), Layout.frameLen⟩, by simp [lch, levelsChanges], fun _ h => h⟩
  refine wp_mov (by decide) fun t₁ u₁ => wp_mov (by decide) fun t₂ u₂ => wp_mov (by decide) fun t₃ u₃ =>
    wp_mov (by decide) fun t₄ u₄ => wp_mov (by decide) fun t₅ u₅ => wp_mov (by decide) fun t₆ u₆ => ?_
  have g6 : ∀ r, r ≠ .r19 → r ≠ .r20 → r ≠ .r23 → r ≠ .r22 → r ≠ .r21 → r ≠ .r25 → t₆.gpr r = t.gpr r :=
    fun r a b c d e f => by
      rw [u₆.other _ f, u₅.other _ e, u₄.other _ d, u₃.other _ c, u₂.other _ b, u₁.other _ a]
  have h19 : t₆.gpr .r19 = S := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, k₀.gpr _ (by decide), hE.r3]
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine wp_ld (a := at' S (Layout.oVar 3 0)) (by decide) ⟨by decide, by decide⟩ (by rw [h19]; rfl)
    (by rw [u₆.rd, u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, k₀.rd, k₀.wr]
        exact hE.inScr' rfl (by rw [oVar3_eq]; omega_using [])) fun t₇ u₇ => ?_
  refine wp_ld (a := at' S (Layout.oVar 3 1)) (by decide) ⟨by decide, by decide⟩ (by rw [u₇.other _ (by decide), h19]; rfl)
    (by rw [u₇.rd, u₇.wr, u₆.rd, u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, k₀.rd, k₀.wr]
        exact hE.inScr' rfl (by rw [oVar3_eq]; omega_using [])) fun t₈ u₈ => ?_
  refine wp_lsr (by decide) fun t₉ u₉ => WP.block_nil ?_
  have hm₉ : t₉.mem = t.mem := by rw [u₉.mem, u₈.mem, u₇.mem, hm₆]
  have keep : ∀ r, r ≠ .r26 → r ≠ .r27 → t₉.gpr r = t₆.gpr r := fun r a b => by
    rw [u₉.other _ b, u₈.other _ b, u₇.other _ a]
  refine ⟨⟨by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, k₀.rd],
      by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, k₀.wr],
      by rw [u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, k₀.sp],
      by rw [keep _ (by decide) (by decide), h19],
      by rw [keep _ (by decide) (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
        u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), k₀.gpr _ (by decide), hE.r4],
      fun r hr => ?_,
      fun i hi => by rw [hm₉, hsaved i hi], fun i hi => by rw [hm₉, hvars i hi], by rw [hm₉]; exact hfr'⟩,
    by rw [keep _ (by decide) (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k₀.gpr _ (by decide), hE.r7],
    by rw [keep _ (by decide) (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k₀.gpr _ (by decide), hE.r6],
    by rw [keep _ (by decide) (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), k₀.gpr _ (by decide), hE.r5],
    by rw [keep _ (by decide) (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k₀.gpr _ (by decide), hE.r8, Nat.pow_zero,
      Nat.div_one], ?_, ?_, by rw [hm₉]; exact hfr⟩
  · have hn : r ∉ [Reg.r0, .r19, .r20, .r23, .r22, .r21, .r25, .r26, .r27] :=
      (by decide : ∀ y ∈ KR, y ∉ [Reg.r0, .r19, .r20, .r23, .r22, .r21, .r25, .r26, .r27]) r hr
    have hne : ∀ x ∈ [Reg.r0, .r19, .r20, .r23, .r22, .r21, .r25, .r26, .r27], r ≠ x := fun x hx e =>
      hn (e ▸ hx)
    rw [keep _ (hne _ (by simp)) (hne _ (by simp)),
      g6 _ (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)),
      k₀.gpr _ (by simpa using hne .r0 (by simp))]
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, hm₆, hvars 0 (by decide), varAt_ofNat,
      Nat.pow_zero, Nat.div_one]
  · rw [u₉.gpr, u₈.gpr, u₇.mem, hm₆, hvars 1 (by decide), varAt_ofNat, shr1 (BitVec.isLt _), Nat.zero_add,
      Nat.pow_one]

/-! ## The alignment to the first height -/

theorem align_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {t : State} (ht : SH hE 0 t) :
    WP isa Tree.align t (SH hE z₀) := by
  have hz : z₀ < 15 := by have := hE.h_le; omega_using [this]
  refine WP.ite (decide (z₀ = 0)) (eval_z ht.r22 (by omega_using [hz])) (fun e => ?_) (fun e => ?_)
  · have : z₀ = 0 := of_decide_eq_true e
    subst this; exact WP.block_nil ht
  · have hz0 : z₀ ≠ 0 := of_decide_eq_false e
    refine WP.seq (wp_mov (by decide) fun t₁ u₁ => WP.block_nil ?_)
    have hb₁ : Base hE t₁ := ht.base.regs u₁.mem u₁.rd u₁.wr u₁.sp fun r hr => u₁.other _ (lr_ne hr .r9)
    refine WP.loop (M := isa) (Inv := fun n (u : State) => 1 ≤ n ∧ n ≤ z₀ ∧ SH hE (z₀ - n) u ∧ u.gpr .r9 = BitVec.ofNat 64 n)
      (fun n u hI => ?_) z₀ t₁ ⟨by omega_using [hz0], Nat.le_refl _, ?_, ?_⟩
    rotate_left
    · rw [Nat.sub_self]
      exact ⟨hb₁, by rw [u₁.other _ (by decide), ht.r21],
        by rw [u₁.other _ (by decide), ht.r22], by rw [u₁.other _ (by decide), ht.r23],
        by rw [u₁.other _ (by decide), ht.r25], by rw [u₁.other _ (by decide), ht.r26],
        by rw [u₁.other _ (by decide), ht.r27], by rw [u₁.mem]; exact ht.fr⟩
    · rw [u₁.gpr, ht.r22]
    obtain ⟨h₁, h₂, hu, h9⟩ := hI
    refine wp_lsr (by decide) fun v₁ w₁ => wp_lsr (by decide) fun v₂ w₂ => wp_lsr (by decide) fun v₃ w₃ =>
      wp_subi (by decide) (by decide) fun v₄ w₄ => WP.block_nil ?_
    have hb : Base hE v₄ := hu.base.regs (by rw [w₄.mem, w₃.mem, w₂.mem, w₁.mem]) (by rw [w₄.rd, w₃.rd, w₂.rd, w₁.rd])
      (by rw [w₄.wr, w₃.wr, w₂.wr, w₁.wr]) (by rw [w₄.sp, w₃.sp, w₂.sp, w₁.sp]) fun r hr => by
        rw [w₄.other _ (lr_ne hr .r9), w₃.other _ (lr_ne hr .r27), w₂.other _ (lr_ne hr .r26),
          w₁.other _ (lr_ne hr .r25)]
    have hm : z₀ - n + 1 = z₀ - (n - 1) := by omega_using [h₁, h₂]
    have hidx := hE.idx32
    have hcap : capB σ S < 2 ^ 32 := hE.v0
    have hbase : baseA σ S < 2 ^ 32 := hE.v1
    have hs : SH hE (z₀ - (n - 1)) v₄ := ⟨hb,
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r21],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r22],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r23],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr, hu.r25,
        shr1 (by have := Nat.div_le_self idx (2 ^ (z₀ - n)); omega_using [this, hidx]), div_pow_succ, hm],
      by rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.gpr, w₁.other _ (by decide), hu.r26,
        shr1 (by have := Nat.div_le_self (capB σ S) (2 ^ (z₀ - n)); omega_using [this, hcap]), div_pow_succ, hm],
      by rw [w₄.other _ (by decide), w₃.gpr, w₂.other _ (by decide), w₁.other _ (by decide), hu.r27,
        shr1 (by have := Nat.div_le_self (baseA σ S) (2 ^ (z₀ - n + 1)); omega_using [this, hbase]), div_pow_succ, hm],
      by rw [w₄.mem, w₃.mem, w₂.mem, w₁.mem]; exact hu.fr⟩
    have h9' : v₄.gpr .r9 = BitVec.ofNat 64 n - BitVec.ofNat 64 1 := by
      rw [w₄.gpr, w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), h9]
    have ev := eval_nz h9' (by omega_using [h₂, hz]) (by decide)
    by_cases e1 : n = 1
    · subst e1
      exact Or.inl ⟨by rw [ev]; rfl, by simpa using hs⟩
    · refine Or.inr ⟨by rw [ev, decide_eq_false e1]; rfl, n - 1, by omega_using [h₁], by omega_using [h₁, e1],
        by omega_using [h₂], hs, ?_⟩
      rw [h9']
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega_using [h₁, h₂, hz]

end VG.Proof.SlhDsa.PPC64LE.Levels
