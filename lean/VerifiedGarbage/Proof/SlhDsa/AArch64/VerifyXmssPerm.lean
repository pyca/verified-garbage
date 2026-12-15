module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyXmssLanes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Stable counting sort for AArch64 WOTS verification

The first pass counts the chains of each public digit. The prefix loop
replaces each count by the number of chains with smaller digits. During
the second pass the cursor for digit d is the length of `lst`: the chains
with smaller digits followed by those of digit d already processed.
Thus the store for each chain writes its position in the same `permL`
used by the proof of the WOTS groups.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.XmssPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.SlhDsa.AArch64.TreeBase (Up Mu in_scr in_scr' wp_addi wp_subi wp_addr wp_lsr wp_movz wp_eor wp_ldrb
  wp_strb)

variable {p : Params}

/-- `a - b` is nonzero iff `a ≠ b`. -/
theorem sub_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = true from bne_iff_ne.mpr this]
    exact (decide_eq_true h).symm

theorem upKeep {s s' : State} {d : Reg} {x : BitVec 64} (h : Up s s' d x) : Keep [d] s s' :=
  (upOnly h).keep

theorem muKeep {s s' : State} {m : Mem} (h : Mu s s' m) : Keep [] s s' :=
  ⟨fun r _ => by rw [h.gpr], h.rd, h.wr, h.sp, fun r _ => by rw [h.v]⟩

/-- What every state of `permTable` holds. -/
def PB (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (t : State) : Prop :=
  XK0 p σ S sig pk a D t ∧ t.gpr .x22 = BitVec.ofNat 64 0

/-- The digits as a function. -/
abbrev dgOf (D : List Nat) (c : Nat) : Nat := D.getD c 0

/-- Whether the chains go on after the one at the measure `m`. -/
def icont (p : Params) (m : Nat) : Bool := decide (p.len - m + 1 ≠ p.len)

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The byte just written. -/
theorem write1_self (m : Mem) (x : Addr) (c : Nat) :
    m.write x 1 ((BitVec.ofNat 64 c).setWidth 8) x = BitVec.ofNat 8 c := by
  simp only [Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.lt_one_iff, ↓reduceIte, Nat.mul_zero]
  apply BitVec.eq_of_toNat_eq
  simp

theorem PB.regs (hz : Sz p) {t t' : State} (h : PB p σ S sig pk a D t) {R : List Reg}
    (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x27, .x28], r ∉ R) (hk : Keep R t t') (hm : t'.mem = t.mem) :
    PB p σ S sig pk a D t' :=
  ⟨XK0.stepS' hz h.1 (fun r hr => hR r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h <;> simp [h])) hk (W := []) (by rw [hm]; exact Frame.refl _ _)
      (fun r hr => absurd hr List.not_mem_nil),
    by rw [hk.gpr _ (hR _ (by simp)), h.2]⟩

open VG.Impl.SlhDsa.AArch64.Verify (oPerm oCount)

abbrev first (p : Params) (D : List Nat) (d : Nat) := (sortedBelow p.len (dgOf D) d).length
abbrev number (D : List Nat) (c d : Nat) := (chainsOf c (dgOf D) d).length

def pos (p : Params) (D : List Nat) (scatter : Bool) (c d : Nat) : Nat :=
  (if scatter then first p D d else 0) + number D c d

abbrev dest (p : Params) (D : List Nat) (c : Nat) := pos p D true c (dgOf D c)

theorem pos_eq (p : Params) (D : List Nat) (c d : Nat) :
    pos p D true c d = (lst p.len (dgOf D) d c).length := by
  simp [pos, first, number, lst, chainsOf]

theorem pos_le {c : Nat} (hc : c ≤ p.len) (f : Bool) (d : Nat) :
    pos p D f c d ≤ p.len := by
  have h := lst_len_le (dg := dgOf D) (d := d) hc
  rw [← pos_eq] at h
  cases f <;> simp only [pos, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

theorem pos_succ (p : Params) (D : List Nat) (f : Bool) (c d : Nat) :
    pos p D f (c + 1) d = pos p D f c d + if dgOf D c = d then 1 else 0 := by
  simp only [pos, number, chainsOf, List.range_succ, List.filter_append, List.length_append, Nat.add_assoc]
  by_cases h : dgOf D c = d <;> simp [dgOf] at h <;> simp [h]

theorem dest_spec (hD : ∀ i < p.len, D.getD i 0 < 16) {c : Nat} (hc : c < p.len) :
    ∃ h : dest p D c < (permL p D).length, (permL p D)[dest p D c]'h = c := by
  let d := dgOf D c
  have hd : d < 16 := hD c hc
  have pref : ∃ xs, sortedBelow p.len (dgOf D) 16 = lst p.len (dgOf D) d c ++ c :: xs := by
    have splitAt (n i : Nat) (h : i ≤ n) : List.range n = List.range i ++ (List.range n).drop i := by
      simpa only [List.take_range, Nat.min_eq_left h] using (List.take_append_drop i (List.range n)).symm
    rw [sortedBelow, splitAt 16 (d + 1) hd, List.flatMap_append]
    change ∃ xs, sortedBelow p.len (dgOf D) (d + 1) ++ _ = _
    rw [sortedBelow_succ, chainsOf, splitAt p.len (c + 1) hc, List.filter_append, ← List.append_assoc]
    change ∃ xs, (lst p.len (dgOf D) d (c + 1) ++ _) ++ _ = _
    rw [lst_succ, ite_eq_left (show dgOf D c = d from rfl), List.append_assoc, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨xs, e⟩ := pref
  change permL p D = _ at e
  have z : dest p D c = (lst p.len (dgOf D) d c).length := pos_eq _ _ _ _
  rw [e, z]
  exact ⟨by simp, by simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]⟩

def Written (p : Params) (D : List Nat) (S : Addr) (m : Mem) (c : Nat) : Prop :=
  ∀ i < c, m (at' S (oPerm + dest p D i)) = BitVec.ofNat 8 i

theorem written_ok (hD : ∀ i < p.len, D.getD i 0 < 16) {m : Mem} (h : Written p D S m p.len) :
    ∀ i (hi : i < (permL p D).length), m (at' S (oPerm + i)) = BitVec.ofNat 8 (permL p D)[i] := by
  intro j hj
  have hc := permL_lt hj
  obtain ⟨hi, e⟩ := dest_spec hD hc
  have hn : (permL p D).Nodup := (sorted_perm (dg := dgOf D) (len := p.len)
    (fun c hc => Nat.le_of_lt_succ (hD c hc))).nodup_iff.mpr List.nodup_range
  have eq := (List.Nodup.getElem_inj hn).mp e
  have w := h _ hc
  rw [eq] at w
  exact w

/-- Changes confined to the 128 bytes of frame 2. -/
theorem PB.store (hz : Sz p) {t t' : State} (h : PB p σ S sig pk a D t) {R : List Reg}
    (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x27, .x28], r ∉ R) (hk : Keep R t t')
    {o l : Nat} (fit : PermR o l) (hf : Frame [⟨at' S o, l⟩] t.mem t'.mem) :
    PB p σ S sig pk a D t' :=
  ⟨XK0.stepS' hz h.1 (fun r hr => hR r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h <;> simp [h])) hk hf (fun r hr =>
        .inl ⟨_, _, List.mem_singleton.mp hr, .inr fit⟩), by rw [hk.gpr _ (hR _ (by simp)), h.2]⟩

theorem outside {m m' : Mem} {i j : Nat} (hi : i < 1408) (hj : j < 1408) (ne : i ≠ j)
    (h : Frame [⟨at' S i, 1⟩] m m') : m' (at' S j) = m (at' S j) :=
  h _ fun r hr hc => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint S (d := j) (n := 1) (e := i) (k := 1) (by omega)
      (by omega) (by omega) _ (by simp [Region.Contains]) hc

def Counts (S : Addr) (m : Mem) (g : Nat → Nat) : Prop :=
  ∀ d < 16, m (at' S (oCount + d)) = BitVec.ofNat 8 (g d)

structure Scan (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (f : Bool) (c : Nat) (t : State) : Prop where
  pb : PB p σ S sig pk a D t
  idx : t.gpr .x10 = BitVec.ofNat 64 c
  cnt : Counts S t.mem (pos p D f c)
  out : f = true → Written p D S t.mem c

abbrev ScanInv (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (f : Bool) (m : Nat) (t : State) : Prop :=
  ∃ c, m = p.len - c ∧ c < p.len ∧ Scan p σ S sig pk a D f c t

def Keyed (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (f : Bool) (c : Nat) (t : State) : Prop :=
  Scan p σ S sig pk a D f c t ∧ t.gpr .x11 = BitVec.ofNat 64 (dgOf D c)

def Found (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (f : Bool) (c : Nat) (t : State) : Prop :=
  Scan p σ S sig pk a D f c t ∧ t.gpr .x13 = at' S (dgOf D c) ∧ t.gpr .x14 = BitVec.ofNat 64 (pos p D f c (dgOf D c))

structure Sent (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (f : Bool) (c : Nat) (t : State) : Prop where
  pb : PB p σ S sig pk a D t
  idx : t.gpr .x10 = BitVec.ofNat 64 c
  cnt : Counts S t.mem (pos p D f c)
  out : f = true → Written p D S t.mem (c + 1)
  ptr : t.gpr .x13 = at' S (dgOf D c)
  val : t.gpr .x14 = BitVec.ofNat 64 (pos p D f c (dgOf D c))

variable {t : State} {c : Nat} {f : Bool}

theorem readKey (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (hc : c < p.len) (h : Scan p σ S sig pk a D f c t) :
    WP isa (.block Impl.SlhDsa.AArch64.Verify.key) t (Keyed p σ S sig pk a D f c) := by
  have hl := hz.len
  have hn := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  unfold Impl.SlhDsa.AArch64.Verify.key
  refine wp_addr fun u x => wp_ldrb (a := at' S (Layout.oDigits + c)) (by decide)
    (by rw [x.gpr, h.pb.1.x19, h.idx, addr_add, Nat.add_comm])
    (by rw [x.rd, x.wr]; exact in_scr' hw (by rw [show Layout.oDigits = 1856 from rfl]; omega))
    fun v y => WP.block_nil ?_
  have m := y.mem.trans x.mem
  have keep := (upKeep x).trans (upKeep y)
  refine ⟨⟨h.pb.regs hz (by decide) keep m, by rw [keep.gpr _ (by decide), h.idx],
    by rw [m]; exact h.cnt, by rw [m]; exact h.out⟩, ?_⟩
  rw [y.gpr, x.mem, digit_byte, h.pb.1.dig c hc]

theorem extend_count {v : Nat} (hv : v < 256) :
    (BitVec.ofNat 8 v).setWidth 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem readCursor (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (hc : c < p.len) (hd : dgOf D c < 16) (h : Keyed p σ S sig pk a D f c t) :
    WP isa (.block Impl.SlhDsa.AArch64.Verify.cursor) t (Found p σ S sig pk a D f c) := by
  obtain ⟨h, k⟩ := h
  have hl := hz.len
  have hn := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  unfold Impl.SlhDsa.AArch64.Verify.cursor
  refine wp_addr fun u x => wp_ldrb (a := at' S (oCount + dgOf D c)) (by decide)
    (by rw [x.gpr, h.pb.1.x19, k, addr_add, Nat.add_comm])
    (by rw [x.rd, x.wr]; exact in_scr' hw (by rw [show oCount = 1360 from rfl]; omega))
    fun v y => WP.block_nil ?_
  have m := y.mem.trans x.mem
  have keep := (upKeep x).trans (upKeep y)
  refine ⟨⟨h.pb.regs hz (by decide) keep m, by rw [keep.gpr _ (by decide), h.idx],
    by rw [m]; exact h.cnt, by rw [m]; exact h.out⟩,
    by rw [y.other _ (by decide), x.gpr, h.pb.1.x19, k], ?_⟩
  rw [y.gpr, x.mem, h.cnt _ hd]
  exact extend_count (by have := pos_le (D := D) (Nat.le_of_lt hc) f (dgOf D c); omega)

theorem sendIndex (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (hc : c < p.len) (h : Found p σ S sig pk a D f c t) :
    WP isa (.block (if f then Impl.SlhDsa.AArch64.Verify.emitIndex else [])) t (Sent p σ S sig pk a D f c) := by
  obtain ⟨h, ptr, val⟩ := h
  cases f
  · exact WP.block_nil ⟨h.pb, h.idx, h.cnt, by simp, ptr, val⟩
  have hl := hz.len
  have hn := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  have ep : oPerm = 1280 := rfl
  have ec : oCount = 1360 := rfl
  obtain ⟨hi, ei⟩ := dest_spec hD hc
  have bound : dest p D c < p.len := by rwa [permL_length hD] at hi
  simp only [ite_true, Impl.SlhDsa.AArch64.Verify.emitIndex]
  refine wp_addr fun u x => wp_strb (a := at' S (oPerm + dest p D c)) (by decide)
    (by rw [x.gpr, h.pb.1.x19, val, addr_add, Nat.add_comm])
    (by rw [x.wr]; exact in_scr hw (by omega)) fun v y => WP.block_nil ?_
  have mem : v.mem = t.mem.write (at' S (oPerm + dest p D c)) 1 ((BitVec.ofNat 64 c).setWidth 8) := by
    rw [y.mem, x.mem, x.other _ (by decide), h.idx]
  have frame : Frame [⟨at' S (oPerm + dest p D c), 1⟩] t.mem v.mem := by
    rw [mem]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains])
  have keep := (upKeep x).trans (muKeep y)
  refine ⟨h.pb.store hz (by decide) keep (by unfold PermR; omega) frame, (keep.gpr _ (by decide)).trans h.idx,
    fun d hd => ?_, fun _ i h' => ?_, (keep.gpr _ (by decide)).trans ptr, (keep.gpr _ (by decide)).trans val⟩
  · rw [outside (j := oCount + d) (by omega) (by omega) (by omega) frame, h.cnt d hd]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with lt | rfl
    · obtain ⟨hj, ej⟩ := dest_spec hD (Nat.lt_trans lt hc)
      have ne : dest p D c ≠ dest p D i := fun eq => by
        simp only [eq] at ei
        exact (Nat.ne_of_lt lt) (ej.symm.trans ei)
      have bj : dest p D i < p.len := by rwa [permL_length hD] at hj
      rw [outside (j := oPerm + dest p D i) (by omega) (by omega) (by omega) frame, h.out rfl i lt]
    · rw [mem, write1_self]

theorem advance_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (hc : c < p.len) (hd : dgOf D c < 16) (h : Sent p σ S sig pk a D f c t) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.advance p)) t fun v =>
      Scan p σ S sig pk a D f (c + 1) v ∧ v.gpr .x9 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 p.len := by
  have hl := hz.len
  have hn := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  have ep : oPerm = 1280 := rfl
  have ec : oCount = 1360 := rfl
  unfold Impl.SlhDsa.AArch64.Verify.advance
  refine wp_addi (by decide) fun u x => wp_strb (a := at' S (oCount + dgOf D c)) (by decide)
    (by rw [x.other _ (by decide), h.ptr, addr_add, Nat.add_comm])
    (by rw [x.wr]; exact in_scr hw (by omega)) fun v y => wp_addi (by decide) fun w z =>
    wp_subi (by omega) fun r b => WP.block_nil ?_
  have mem : r.mem = t.mem.write (at' S (oCount + dgOf D c)) 1
      ((BitVec.ofNat 64 (pos p D f c (dgOf D c) + 1)).setWidth 8) := by
    rw [b.mem, z.mem, y.mem, x.mem, x.gpr, h.val, BitVec.ofNat_add]
  have frame : Frame [⟨at' S (oCount + dgOf D c), 1⟩] t.mem r.mem := by
    rw [mem]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains])
  have keep := (((upKeep x).trans (muKeep y)).trans (upKeep z)).trans (upKeep b)
  have idx : w.gpr .x10 = BitVec.ofNat 64 (c + 1) := by rw [z.gpr, y.gpr, x.other _ (by decide), h.idx, BitVec.ofNat_add]
  refine ⟨⟨h.pb.store hz (by decide) keep (by unfold PermR; omega) frame,
    (b.other _ (by decide)).trans idx, fun d hd' => ?_, fun hf i hi => ?_⟩, by rw [b.gpr, idx]⟩
  · rw [pos_succ]
    by_cases e : dgOf D c = d
    · subst d; rw [mem, write1_self, ite_eq_left rfl]
    · rw [outside (j := oCount + d) (by omega) (by omega) (by omega) frame, h.cnt d hd', ite_eq_right e, Nat.add_zero]
  · have bound : dest p D i ≤ p.len := pos_le (by omega) _ _
    rw [outside (j := oPerm + dest p D i) (by omega) (by omega) (by omega) frame, h.out hf i hi]

theorem scan_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (f : Bool) (m : Nat) (s : State) (h : ScanInv p σ S sig pk a D f m s) :
    WP isa (Impl.SlhDsa.AArch64.Verify.scanStep p f) s fun v =>
      isa.eval (.nonzero .x .x9) v = some (icont p m) ∧
      (icont p m = false → Scan p σ S sig pk a D f p.len v) ∧
      (icont p m = true → m - 1 < m ∧ ScanInv p σ S sig pk a D f (m - 1) v) := by
  obtain ⟨i, rfl, hi, h⟩ := h
  have hl := hz.len
  have hn := hz.n32
  unfold Impl.SlhDsa.AArch64.Verify.scanStep
  refine WP.seq (WP.mono (readKey hz hR hi h) fun u hu => WP.seq (WP.mono (readCursor hz hR hi (hD i hi) hu)
    fun w hw => WP.seq (WP.mono (sendIndex hz hR hD hi hw) fun x hx =>
      WP.mono (advance_ok hz hR hi (hD i hi) hx) fun v ⟨hv, e⟩ => ?_)))
  have eq : icont p (p.len - i) = decide (i + 1 ≠ p.len) := by
    simp only [icont, show p.len - (p.len - i) = i by omega]
  rw [eq]
  refine ⟨(MlKem.AArch64.eval_nonzero _ _).trans (by rw [e, sub_bne (by omega) (by omega)]), fun hf => ?_, fun ht => ?_⟩
  · have z : i + 1 = p.len := by simpa using hf
    rw [← z]; exact hv
  · have z : i + 1 ≠ p.len := by simpa using ht
    exact ⟨by omega, i + 1, by omega, by omega, hv⟩

/-- Before digit d, the first d entries are starting positions and
the remaining entries are still counts. -/
def partialCounts (p : Params) (D : List Nat) (d i : Nat) : Nat :=
  if i < d then first p D i else number D p.len i

structure Prefix (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat)
    (d : Nat) (t : State) : Prop where
  pb : PB p σ S sig pk a D t
  idx : t.gpr .x10 = BitVec.ofNat 64 d
  sum : t.gpr .x12 = BitVec.ofNat 64 (first p D d)
  cnt : Counts S t.mem (partialCounts p D d)

def PIx (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (m : Nat) (t : State) : Prop :=
  ∃ d, m = 16 - d ∧ d < 16 ∧ Prefix p σ S sig pk a D d t

def pcont (m : Nat) : Bool := decide (16 - m + 1 ≠ 16)

theorem prefix_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (m : Nat) (s : State) (h : PIx p σ S sig pk a D m s) :
    WP isa (.block Impl.SlhDsa.AArch64.Verify.prefixStep) s fun v =>
      isa.eval (.nonzero .x .x9) v = some (pcont m) ∧
      (pcont m = false → Prefix p σ S sig pk a D 16 v) ∧
      (pcont m = true → m - 1 < m ∧ PIx p σ S sig pk a D (m - 1) v) := by
  obtain ⟨d, rfl, hd, h⟩ := h
  have hl := hz.len
  have hn := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  have ep : oPerm = 1280 := rfl
  have ec : oCount = 1360 := rfl
  unfold Impl.SlhDsa.AArch64.Verify.prefixStep
  refine wp_addr fun u x => wp_ldrb (a := at' S (oCount + d)) (by decide)
    (by rw [x.gpr, h.pb.1.x19, h.idx, addr_add, Nat.add_comm])
    (by rw [x.rd, x.wr]; exact in_scr' hw (by omega)) fun v y =>
    wp_strb (a := at' S (oCount + d)) (by decide)
    (by rw [y.other _ (by decide), x.gpr, h.pb.1.x19, h.idx, addr_add, Nat.add_comm])
    (by rw [y.wr, x.wr]; exact in_scr hw (by omega)) fun w z =>
    wp_addr fun r b => wp_addi (by decide) fun i e => wp_subi (by decide) fun t q => WP.block_nil ?_
  have mem : t.mem = s.mem.write (at' S (oCount + d)) 1 ((BitVec.ofNat 64 (first p D d)).setWidth 8) := by
    rw [q.mem, e.mem, b.mem, z.mem, y.mem, x.mem, y.other _ (by decide), x.other _ (by decide), h.sum]
  have frame : Frame [⟨at' S (oCount + d), 1⟩] s.mem t.mem := by
    rw [mem]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains])
  have keep := (((((upKeep x).trans (upKeep y)).trans (muKeep z)).trans (upKeep b)).trans (upKeep e)).trans (upKeep q)
  have idx : i.gpr .x10 = BitVec.ofNat 64 (d + 1) := by
    rw [e.gpr, b.other _ (by decide), z.gpr, y.other _ (by decide), x.other _ (by decide), h.idx, BitVec.ofNat_add]
  have nv : number D p.len d ≤ p.len := by
    simpa [pos] using pos_le (D := D) (Nat.le_refl p.len) false d
  have sum : t.gpr .x12 = BitVec.ofNat 64 (first p D (d + 1)) := by
    rw [q.other _ (by decide), e.other _ (by decide), b.gpr, z.gpr, y.other _ (by decide), x.other _ (by decide),
      h.sum, y.gpr, x.mem, h.cnt _ hd, partialCounts, ite_eq_right (Nat.lt_irrefl _), extend_count (by omega)]
    simp only [first, sortedBelow_succ, List.length_append, number, BitVec.ofNat_add]
  have next : Prefix p σ S sig pk a D (d + 1) t := by
    refine ⟨h.pb.store hz (by decide) keep (by unfold PermR; omega) frame, (q.other _ (by decide)).trans idx, sum,
      fun j hj => ?_⟩
    by_cases eq : d = j
    · subst j; rw [mem, write1_self, partialCounts, ite_eq_left (by omega)]
    · rw [outside (j := oCount + j) (by omega) (by omega) (by omega) frame, h.cnt _ hj]
      simp only [partialCounts, show (j < d + 1) ↔ (j < d) by omega]
  have eq : pcont (16 - d) = decide (d + 1 ≠ 16) := by simp only [pcont, show 16 - (16 - d) = d by omega]
  rw [eq]
  refine ⟨(MlKem.AArch64.eval_nonzero _ _).trans (by rw [q.gpr, idx, sub_bne (by omega) (by decide)]),
    fun hf => ?_, fun ht => ?_⟩
  · have z : d + 1 = 16 := by simpa using hf
    exact z ▸ next
  · have z : d + 1 ≠ 16 := by simpa using ht
    exact ⟨by omega, d + 1, by omega, by omega, next⟩

theorem beginPrefix (hz : Sz p) (h : Scan p σ S sig pk a D false p.len t) :
    WP isa (.block [.movz .x .x10 0 0, .movz .x .x12 0 0]) t (PIx p σ S sig pk a D 16) := by
  refine wp_movz fun u x => wp_movz fun v y => WP.block_nil ?_
  have m := y.mem.trans x.mem
  exact ⟨0, rfl, by decide, h.pb.regs hz (by decide) ((upKeep x).trans (upKeep y)) m,
    (y.other _ (by decide)).trans x.gpr, y.gpr, fun d hd => by rw [m, h.cnt _ hd]; simp [pos, partialCounts]⟩

theorem beginScatter (hz : Sz p) (h : Prefix p σ S sig pk a D 16 t) :
    WP isa (.block [.movz .x .x10 0 0]) t (ScanInv p σ S sig pk a D true p.len) := by
  have hl := hz.len
  refine wp_movz fun u x => WP.block_nil ⟨0, rfl, by omega, h.pb.regs hz (by decide) (upKeep x) x.mem,
    x.gpr, fun d hd => ?_, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [x.mem, h.cnt _ hd, partialCounts, ite_eq_left hd]; simp [pos, number, chainsOf]

theorem clear_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩)
    (h : PB p σ S sig pk a D t) :
    WP isa (.block Impl.SlhDsa.AArch64.Verify.clearCounts) t (ScanInv p σ S sig pk a D false p.len) := by
  have hl := hz.len
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [h.1.wr]; exact TreeBase.regions_scr hR
  have ep : oPerm = 1280 := rfl
  have ec : oCount = 1360 := rfl
  unfold Impl.SlhDsa.AArch64.Verify.clearCounts
  refine wp_movz fun u x => TreeBase.wp_str (a := at' S oCount) (by decide)
    (by rw [x.other _ (by decide), h.1.x19])
    (by rw [x.wr]; exact in_scr hw (by omega)) fun v y =>
    TreeBase.wp_str (a := at' S (oCount + 8)) (by decide)
    (by rw [y.gpr, x.other _ (by decide), h.1.x19])
    (by rw [y.wr, x.wr]; exact in_scr hw (by omega)) fun w z => WP.block_nil ?_
  have zero : u.gpr .x10 = 0 := x.gpr
  have mem : w.mem = (t.mem.writeW (at' S oCount) (0#64)).writeW (at' S (oCount + 8)) (0#64) := by
    rw [z.mem, y.mem, y.gpr, x.mem, zero]; rfl
  have frame : Frame [⟨at' S oCount, 16⟩] t.mem w.mem := by
    rw [mem]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains S (e := oCount) (d := oCount) (n := 8) (k := 16) (by omega) (by omega) (by omega))).writeW
      (List.mem_singleton_self _) _ (Offset.contains S (e := oCount) (d := oCount+8) (n := 8) (k := 16)
        (by omega) (by omega) (by omega))
  have keep := ((upKeep x).trans (muKeep y)).trans (muKeep z)
  refine ⟨0, rfl, by omega, h.store hz (by decide) keep (by unfold PermR; omega) frame,
    by rw [z.gpr, y.gpr, zero]; rfl, fun d hd => ?_, by simp⟩
  rw [mem]
  have byte (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
      (m.writeW a (0#64)) (a + BitVec.ofNat 64 j) = 0 := by
    simp [Mem.writeW, Mem.write, Mem.sub_ofNat_toNat _ (show j < 2 ^ 64 by omega), hj]
  have e : pos p D false 0 d = 0 := by simp [pos, number, chainsOf]
  rw [e]
  by_cases lt : d < 8
  · have sep : 8 ≤ (at' S (oCount + d) - at' S (oCount + 8)).toNat := by
      unfold at'
      rw [Offset.sub_toNat' _ (by omega) (by omega)]
      split <;> omega
    rw [show at' S (oCount + d) = at' S oCount + BitVec.ofNat 64 d by rw [addr_add]] at sep ⊢
    have keepByte (m : Mem) : (m.writeW (at' S (oCount + 8)) (0#64)) (at' S oCount + BitVec.ofNat 64 d) =
        m (at' S oCount + BitVec.ofNat 64 d) := Mem.write_apply (n := 8) (Nat.not_lt.mpr sep)
    rw [keepByte, byte _ _ lt]; rfl
  · rw [show at' S (oCount + d) = at' S (oCount + 8) + BitVec.ofNat 64 (d - 8) by
      rw [addr_add, show oCount + 8 + (d - 8) = oCount + d by omega], byte _ _ (by omega)]; rfl

theorem sort_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) {s : State}
    (hx : XK0 p σ S sig pk a D s) (h22 : s.gpr .x22 = BitVec.ofNat 64 0) (hD : ∀ c < p.len, D.getD c 0 < 16) :
    WP isa (Impl.SlhDsa.AArch64.Verify.sortChains p) s (Scan p σ S sig pk a D true p.len) := by
  unfold Impl.SlhDsa.AArch64.Verify.sortChains
  refine WP.seq (WP.mono (clear_ok hz hR ⟨hx, h22⟩) fun u hu => ?_)
  refine WP.seq (WP.mono (TreeBase.wpLoop (icont p) (· - 1) (scan_ok hz hR hD false) _ hu) fun v hv => ?_)
  refine WP.seq (WP.mono (beginPrefix hz hv) fun w hw => ?_)
  refine WP.seq (WP.mono (TreeBase.wpLoop pcont (· - 1) (prefix_ok hz hR) _ hw) fun z hz' => ?_)
  refine WP.seq (WP.mono (beginScatter hz hz') fun r hr => ?_)
  exact TreeBase.wpLoop (icont p) (· - 1) (scan_ok hz hR hD true) _ hr

theorem permTable_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) {s : State}
    (hx : XK0 p σ S sig pk a D s) (h22 : s.gpr .x22 = BitVec.ofNat 64 0) (hD : ∀ c < p.len, D.getD c 0 < 16)
    {Q : State → Prop} (k : ∀ t, XK p σ S sig pk a D t → t.gpr .x22 = BitVec.ofNat 64 0 → Q t) :
    WP isa (Impl.SlhDsa.AArch64.Verify.permTable p) s Q := by
  unfold Impl.SlhDsa.AArch64.Verify.permTable
  refine WP.seq (WP.mono (sort_ok hz hR hx h22 hD) fun u h => ?_)
  have hl := hz.len
  have hn := hz.n32
  have ep : oPerm = 1280 := rfl
  have hw : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [h.pb.1.wr]; exact TreeBase.regions_scr hR
  have table := written_ok hD (h.out rfl)
  have length := permL_length hD
  unfold Impl.SlhDsa.AArch64.Verify.repeatLast
  refine wp_ldrb (a := at' S (oPerm + (p.len - 1))) (by omega)
    (by rw [h.pb.1.x19]) (in_scr' hw (by omega)) fun v x =>
    wp_strb (a := at' S (oPerm + p.len)) (by omega)
      (by rw [x.other _ (by decide), h.pb.1.x19]) (by rw [x.wr]; exact in_scr hw (by omega))
      fun w y => WP.block_nil ?_
  have frame : Frame [⟨at' S (oPerm + p.len), 1⟩] u.mem w.mem := by
    rw [y.mem, x.mem]
    exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains])
  have pb := h.pb.store hz (by decide) ((upKeep x).trans (muKeep y)) (by unfold PermR; omega) frame
  refine k w ⟨pb.1, fun i hi => ?_, hD⟩ pb.2
  have get (j : Nat) (hj : j < p.len) : u.mem (at' S (oPerm + j)) = BitVec.ofNat 8 ((permL p D).getD j 0) := by
    rw [table j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [length]
  by_cases e : i = p.len
  · subst i
    rw [Nat.min_eq_right (by omega), y.mem, x.gpr, x.mem, get _ (by omega)]
    simp only [Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.lt_one_iff, ↓reduceIte, Nat.mul_zero]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [outside (j := oPerm + i) (by omega) (by omega) (by omega) frame, Nat.min_eq_left (by omega), get _ (by omega)]

end

end VG.Proof.SlhDsa.AArch64.XmssPk
