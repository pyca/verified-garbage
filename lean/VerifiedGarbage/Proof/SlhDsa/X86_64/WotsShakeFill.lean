module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsShake
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsMain
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4AvxCorrect
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Prep
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Avx

-- separate module: the states that a step of the chains permutes, apart from what the steps compute.

/-!
# SLH-DSA (SHAKE) on x86-64: the states of a step of the chains

`fill` lays out the states of the eight messages `PK.seed ‖ ADRS ‖ value`,
padded (`fill_ok`), whose permutations start with their `SHAKE256`
(`start_byte`). Everything is stated a byte at a time: byte `d` of lane `k` of
the row at `o` is the byte at `o + 8 k + d` of the working space.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (Params toByte)
open VG.Spec.Sha3 (bytesAt keccakF)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl)
open VG.Proof.Sha3 (byteOf xorByte xorAt Rep rep_nil rep_append byteOf_xorAt byteOf_xorByte)
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd wp_vxor wp_vld wp_vst wp_vxorLd wp_vmovq wp_vbcast q4_ymm KState)
open VG.Proof.SlhDsa (fld finalState)
open VG.Proof.SlhDsa.X86_64.Wots4 (Entry Base Sz L cv sext_ofNat wp_range_flatMap laneA_eq oSkSeed_eq)
open VG.Proof.SlhDsa.X86_64.WotsSha2 (at_off bytesAt_get frame_store readW_ext)

/-! ## One block of SHAKE256 -/

/-- Byte `q` of the state that absorbs `M`, padded. -/
def tb (M : List Byte) (q : Nat) : Byte :=
  if q < M.length then M.getD q 0 else if q = M.length then 0x1f else if q = 135 then 0x80 else 0

theorem byteOf_zero (q : Nat) : byteOf Spec.Sha3.zero q = 0 := by
  unfold byteOf Spec.Sha3.zero
  by_cases h : q / 8 < 25
  · simp [h]
  · rw [getElem!_neg (Vector.replicate 25 (0 : BitVec 64)) (q / 8) h]; exact BitVec.extractLsb'_zero

/-- The state that `SHAKE256(M)` permutes. -/
def start (M : List Byte) : KState := xorByte (xorByte (Rep 136 M) (M.length % 136) 0x1f) 135 0x80

theorem start_byte {M : List Byte} (h0 : 0 < M.length) (hM : M.length < 135) {q : Nat} (hq : q < 200) : byteOf (start M) q = tb M q := by
  have r : Rep 136 M = xorAt Spec.Sha3.zero 0 M := by
    have := rep_append (rate := 136) (by decide) (by decide) [] M h0 (by simp only [List.length_nil, Nat.zero_mod]; omega_using [hM])
    simp only [List.nil_append, List.length_nil, Nat.zero_mod, Nat.zero_add, rep_nil] at this
    rwa [ite_eq_right (by omega_using [hM])] at this
  unfold start
  rw [byteOf_xorByte _ _ _ hq, byteOf_xorByte _ _ _ hq, r, byteOf_xorAt _ _ _ hq, byteOf_zero, Nat.mod_eq_of_lt (by omega_using [hM])]
  unfold tb
  by_cases c₁ : q < M.length
  · rw [ite_eq_left c₁, ite_eq_right (by omega_using [c₁, hM]), ite_eq_right (by omega_using [c₁]), ite_eq_left (by omega_using [c₁]),
      Nat.sub_zero]
    exact BitVec.zero_xor
  · rw [ite_eq_right c₁]
    by_cases c₂ : q = M.length
    · rw [ite_eq_left c₂, ite_eq_right (by omega_using [c₂, hM]), ite_eq_left c₂, ite_eq_right (by omega_using [c₂])]; rfl
    · rw [ite_eq_right c₂]
      by_cases c₃ : q = 135
      · rw [ite_eq_left c₃, ite_eq_left c₃, ite_eq_right c₂, ite_eq_right (by omega_using [c₁])]; rfl
      · rw [ite_eq_right c₃, ite_eq_right c₃, ite_eq_right c₂, ite_eq_right (by omega_using [c₁])]

/-! ## The bytes of a message -/

theorem getD_app {a b : List Byte} {n q : Nat} (h : a.length = n) : (a ++ b).getD q 0 = if q < n then a.getD q 0 else b.getD (q - n) 0 := by
  subst h; exact Proof.SlhDsa.getD_append a b q

/-- The byte `d` of word `r` of `PK.seed ‖ ADRS ‖ value`. -/
theorem msg_get {pk a16 val : List Byte} {n ty κ c hh : Nat} (hpk : pk.length = n) (ha : a16.length = 16) (q : Nat) :
    (pk ++ fld a16 ty κ c hh ++ val).getD q 0 = if q < n then pk.getD q 0 else if q < n + 16 then a16.getD (q - n) 0 else
      if q < n + 20 then (toByte ty 4).getD (q - (n + 16)) 0 else if q < n + 24 then (toByte κ 4).getD (q - (n + 20)) 0 else
      if q < n + 28 then (toByte c 4).getD (q - (n + 24)) 0 else if q < n + 32 then (toByte hh 4).getD (q - (n + 28)) 0 else
      val.getD (q - (n + 32)) 0 := by
  have t : ∀ x, (toByte x 4).length = 4 := fun x => toByte_length x 4
  unfold fld
  simp only [List.append_assoc]
  rw [getD_app hpk]
  by_cases c₀ : q < n
  · rw [ite_eq_left c₀, ite_eq_left c₀]
  rw [ite_eq_right c₀, ite_eq_right c₀, getD_app ha]
  by_cases c₁ : q < n + 16
  · rw [ite_eq_left c₁, ite_eq_left (by omega_using [c₀, c₁])]
  rw [ite_eq_right c₁, ite_eq_right (by omega_using [c₁]), getD_app (t _)]
  by_cases c₂ : q < n + 20
  · rw [ite_eq_left c₂, ite_eq_left (by omega_using [c₁, c₂]), show q - n - 16 = q - (n + 16) by omega_using []]
  rw [ite_eq_right c₂, ite_eq_right (by omega_using [c₂]), getD_app (t _)]
  by_cases c₃ : q < n + 24
  · rw [ite_eq_left c₃, ite_eq_left (by omega_using [c₂, c₃]), show q - n - 16 - 4 = q - (n + 20) by omega_using []]
  rw [ite_eq_right c₃, ite_eq_right (by omega_using [c₃]), getD_app (t _)]
  by_cases c₄ : q < n + 28
  · rw [ite_eq_left c₄, ite_eq_left (by omega_using [c₃, c₄]), show q - n - 16 - 4 - 4 = q - (n + 24) by omega_using []]
  rw [ite_eq_right c₄, ite_eq_right (by omega_using [c₄]), getD_app (t _)]
  by_cases c₅ : q < n + 32
  · rw [ite_eq_left c₅, ite_eq_left (by omega_using [c₄, c₅]), show q - n - 16 - 4 - 4 - 4 = q - (n + 28) by omega_using []]
  rw [ite_eq_right c₅, ite_eq_right (by omega_using [c₅]), show q - n - 16 - 4 - 4 - 4 - 4 = q - (n + 32) by omega_using []]

/-! ## Instructions -/

section
variable {σ : State} {S : Addr}

/-- What every instruction needs: the working space is writable, at `rbx`. -/
structure At (S : Addr) (u : State) : Prop where
  scr : InRegions u.wr S 65536
  rbx : u.gpr .rbx = S

/-- `u'` is `u` but for `rax`, `rcx`, the vector registers, the flags and the regions `rs`. -/
structure K (rs : List Region) (u u' : State) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → u'.gpr g = u.gpr g
  rd : u'.rd = u.rd
  wr : u'.wr = u.wr
  frame : Frame rs u.mem u'.mem

theorem K.refl (rs : List Region) (u : State) : K rs u u := ⟨fun _ _ _ => rfl, rfl, rfl, Frame.refl _ _⟩
theorem K.trans {rs : List Region} {u u' u'' : State} (h : K rs u u') (h' : K rs u' u'') : K rs u u'' :=
  ⟨fun g a b => (h'.gpr g a b).trans (h.gpr g a b), h'.rd.trans h.rd, h'.wr.trans h.wr, h.frame.trans h'.frame⟩
theorem K.at {rs : List Region} {u u' : State} (h : K rs u u') (a : At S u) : At S u' :=
  ⟨by rw [h.wr]; exact a.scr, by rw [h.gpr _ (by decide) (by decide)]; exact a.rbx⟩
theorem K.sub {rs rs' : List Region} {u u' : State} (h : K rs u u') (hs : ∀ r ∈ rs, ∃ R ∈ rs', Region.Sub r R) : K rs' u u' :=
  ⟨h.gpr, h.rd, h.wr, h.frame.sub hs⟩

theorem K.vupd (rs : List Region) {u u' : State} {d : XReg} {v : Nat → BitVec 64} (h : VUpd u u' d v) : K rs u u' :=
  ⟨fun g _ _ => by rw [h.gpr], h.rd, h.wr, by rw [h.mem]; exact Frame.refl _ _⟩
theorem K.upd (rs : List Region) {u u' : State} {d : Reg} {v : BitVec 64} (h : Upd u u' d v) (hd : d = .rax ∨ d = .rcx) : K rs u u' :=
  ⟨fun g a b => h.other g (by rcases hd with rfl | rfl <;> with_reducible assumption), h.rd, h.wr, by rw [h.mem]; exact Frame.refl _ _⟩

theorem At.wr {u : State} (h : At S u) {o n : Nat} (ho : o + n ≤ 65536) : InRegions u.wr (at' S o) n :=
  WotsSha2.inRegions_sub h.scr ho (by decide)
theorem At.rw {u : State} (h : At S u) {o n : Nat} (ho : o + n ≤ 65536) : InRegions (u.rd ++ u.wr) (at' S o) n :=
  WotsSha2.inRegions_rw (h.wr ho)

/-- Byte `d` of lane `k` of a register. -/
abbrev rb (u : State) (x : XReg) (k d : Nat) : Byte := (q4 u x k).extractLsb' (8 * d) 8

variable {is : List Instr} {u : State} {Q : State → Prop}

theorem wp_ld {d : XReg} {o : Nat} (a : At S u) (ho : o + 32 ≤ 65536)
    (k : ∀ u', K [] u u' → u'.mem = u.mem → (∀ r, r ≠ d → ∀ k < 4, q4 u' r k = q4 u r k) →
      (∀ k < 4, ∀ j < 8, rb u' d k j = u.mem (at' S (o + 8 * k + j))) → WP isa (.block is) u' Q) :
    WP isa (.block (ld d o :: is)) u Q :=
  wp_vld (a := at' S o) (by rw [at_off, a.rbx]) (a.rw ho) fun u' v => k u' (K.vupd _ v) v.mem v.other fun i hi j hj => by
    rw [rb, v.val i hi, readW_ext _ _ hj, Offset.add_add, Offset.add_add, Nat.add_assoc]

theorem wp_sto {x : XReg} {o : Nat} (a : At S u) (ho : o + 32 ≤ 65536)
    (k : ∀ u', K [⟨at' S o, 32⟩] u u' → (∀ r j, q4 u' r j = q4 u r j) →
      (∀ k < 4, ∀ j < 8, u'.mem (at' S (o + 8 * k + j)) = rb u x k j) → WP isa (.block is) u' Q) :
    WP isa (.block (sto o x :: is)) u Q :=
  wp_vst (a := at' S o) (by rw [at_off, a.rbx]) (a.wr ho) fun u' g q m rd wr => by
    refine k u' ⟨fun r _ _ => by rw [g], rd, wr, by rw [m]; exact frame_store (n := 32) _ rfl⟩ q fun i hi j hj => ?_
    rw [m, Nat.add_assoc, show at' S (o + (8 * i + j)) = at' S o + BitVec.ofNat 64 (8 * i + j) from (Offset.add_add _ _ _).symm, writeW_byte _ _ _ (by omega_using [hi, hj]) (by decide), rb, ← q4_ymm _ _ hi,
      extract_extract _ _ _ _ _ (by omega_using [hj])]
    exact congrArg (fun a => BitVec.extractLsb' a 8 _) (by omega_using [])

theorem wp_bcst {d : XReg} {o : Nat} (a : At S u) (ho : o + 8 ≤ 65536)
    (k : ∀ u', K [] u u' → u'.mem = u.mem → (∀ r, r ≠ d → ∀ k < 4, q4 u' r k = q4 u r k) →
      (∀ k < 4, ∀ j < 8, rb u' d k j = u.mem (at' S (o + j))) → WP isa (.block is) u' Q) :
    WP isa (.block (.vpbroadcastqLoad d (at_ .rbx o) :: is)) u Q := by
  have ea : u.ea (at_ .rbx o) = at' S o := by rw [at_off, a.rbx]
  let q := u.mem.readW (at' S o) 64
  have v : VUpd u (u.setV .l256 d (q ++ q) (q ++ q)) d fun _ => q := by
    refine ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp, rfl⟩
    · simp only [q4, State.lane_setV256, ite_true, ite_self]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h]
      · exact Proof.Sha3.X86_64.X4.qword_app0 _ _
      · exact Proof.Sha3.X86_64.X4.qword_app1 _ _
    · simp only [q4, State.lane_setV256, ite_eq_right hr]
  refine Proof.Sha3.X86_64.WP.cons (s' := _) (by simp only [exec, ea, State.load64, a.rw ho, ite_true, Option.map_some]; rfl)
    (k _ (K.vupd _ v) v.mem v.other fun i hi j hj => ?_)
  rw [rb, v.val i hi, readW_ext _ _ hj, Offset.add_add]

theorem wp_splat {d : XReg} {r : Reg}
    (k : ∀ u', K [] u u' → u'.gpr = u.gpr → u'.mem = u.mem → (∀ x, x ≠ d → ∀ k < 4, q4 u' x k = q4 u x k) →
      (∀ k < 4, ∀ j, rb u' d k j = (u.gpr r).extractLsb' (8 * j) 8) → WP isa (.block is) u' Q) :
    WP isa (.block (splat d r ++ is)) u Q :=
  wp_vmovq fun _ v₁ => wp_vbcast fun u₂ v₂ => k u₂ ((K.vupd _ v₁).trans (K.vupd _ v₂)) (v₂.gpr.trans v₁.gpr) (v₂.mem.trans v₁.mem)
    (fun x hx i hi => (v₂.other x hx i hi).trans (v₁.other x hx i hi))
    fun i hi j => by rw [rb, v₂.val i hi, v₁.val 0 (by decide), ite_eq_left rfl]

end

/-! ## The rows, written one after the other -/

theorem oRow_le {h r : Nat} (hh : h < 2) (hr : r < 25) : oRow h r + 32 ≤ 1600 := by unfold oRow; omega_using [hh, hr]

theorem row_sub {S : Addr} {h r : Nat} (hh : h < 2) (hr : r < 25) :
    ∀ q ∈ [(⟨at' S (oRow h r), 32⟩ : Region)], ∃ R ∈ [(⟨S, 1600⟩ : Region)], Region.Sub q R := fun q hq => by
  rw [List.mem_singleton.mp hq]
  exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (oRow_le hh hr)⟩

/-- A byte of the working space that a change of a range apart from it leaves. -/
theorem byte_keep {m m' : Mem} {S : Addr} {a l b : Nat} (hf : Frame [⟨at' S a, l⟩] m m') (h : b < a ∨ a + l ≤ b)
    (ha : a + l ≤ 65536) (hb : b < 65536) : m' (at' S b) = m (at' S b) := by
  have := hf.bytes (R := ⟨at' S b, 1⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact Entry.dscr (by omega_using [h]) hb ha)
    (by show 1 ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
  simpa using this

/-- After the rows `D` of the halves have been given the bytes `T`, from `u₀`. -/
structure FI (S : Addr) (T : Nat → Nat → Nat → Byte) (u₀ : State) (D : Nat → Nat → Prop) (u : State) : Prop where
  k : K [⟨S, 1600⟩] u₀ u
  new : ∀ h < 2, ∀ r < 25, D h r → ∀ k < 4, ∀ d < 8, u.mem (at' S (oRow h r + 8 * k + d)) = T h k (8 * r + d)
  old : ∀ h < 2, ∀ r < 25, ¬ D h r → ∀ k < 4, ∀ d < 8, u.mem (at' S (oRow h r + 8 * k + d)) = u₀.mem (at' S (oRow h r + 8 * k + d))

section
variable {S : Addr} {T : Nat → Nat → Nat → Byte} {u₀ u : State} {D : Nat → Nat → Prop} {is : List Instr} {Q : State → Prop}

theorem FI.congr (f : FI S T u₀ D u) {D' : Nat → Nat → Prop} (e : ∀ h < 2, ∀ r < 25, D' h r ↔ D h r) : FI S T u₀ D' u :=
  ⟨f.k, fun h hh r hr c => f.new h hh r hr ((e h hh r hr).mp c), fun h hh r hr c => f.old h hh r hr fun x => c ((e h hh r hr).mpr x)⟩

theorem FI.keep (f : FI S T u₀ D u) {u' : State} (k : K [] u u') (m : u'.mem = u.mem) : FI S T u₀ D u' :=
  ⟨f.k.trans (k.sub fun _ h => absurd h List.not_mem_nil), fun h hh r hr c => by rw [m]; exact f.new h hh r hr c,
    fun h hh r hr c => by rw [m]; exact f.old h hh r hr c⟩

/-- What the rows are not. -/
theorem FI.out (f : FI S T u₀ D u) {o : Nat} (h₁ : 1600 ≤ o) (h₂ : o < 65536) : u.mem (at' S o) = u₀.mem (at' S o) := by
  have := f.k.frame.bytes (R := ⟨at' S o, 1⟩) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base S h₁ (by omega_using [h₂])) (by show 1 ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
  simpa using this

theorem FI.sto (a : At S u₀) (f : FI S T u₀ D u) {h r : Nat} {x : XReg} (hh : h < 2) (hr : r < 25)
    (hx : ∀ k < 4, ∀ d < 8, rb u x k d = T h k (8 * r + d))
    (k : ∀ u', FI S T u₀ (fun h' r' => D h' r' ∨ (h' = h ∧ r' = r)) u' → (∀ y j, q4 u' y j = q4 u y j) → WP isa (.block is) u' Q) :
    WP isa (.block (sto (oRow h r) x :: is)) u Q := by
  have ho := oRow_le hh hr
  refine wp_sto (f.k.at a) (Nat.le_trans ho (by decide)) fun u' k' q m => k u' ⟨f.k.trans (k'.sub (row_sub hh hr)), fun h' hh' r' hr' c k hk d hd => ?_,
    fun h' hh' r' hr' c k hk d hd => ?_⟩ q
  · by_cases e : h' = h ∧ r' = r
    · rw [e.1, e.2, m k hk d hd, hx k hk d hd]
    · rw [byte_keep k'.frame (by unfold oRow; omega_using [e, hk, hd, hh, hh', hr, hr']) (Nat.le_trans ho (by decide))
        (by have := oRow_le hh' hr'; omega_using [this, hk, hd])]
      exact f.new h' hh' r' hr' (c.resolve_right e) k hk d hd
  · rw [byte_keep k'.frame (by have e : ¬ (h' = h ∧ r' = r) := fun e => c (Or.inr e)
                               unfold oRow; omega_using [e, hk, hd, hh, hh', hr, hr']) (Nat.le_trans ho (by decide))
        (by have := oRow_le hh' hr'; omega_using [this, hk, hd])]
    exact f.old h' hh' r' hr' (fun x => c (Or.inl x)) k hk d hd

theorem FI.both (a : At S u₀) (f : FI S T u₀ D u) {r : Nat} {x : XReg} (hr : r < 25)
    (hx : ∀ h < 2, ∀ k < 4, ∀ d < 8, rb u x k d = T h k (8 * r + d))
    (k : ∀ u', FI S T u₀ (fun h' r' => D h' r' ∨ r' = r) u' → (∀ y j, q4 u' y j = q4 u y j) → WP isa (.block is) u' Q) :
    WP isa (.block (both r x ++ is)) u Q := by
  refine f.sto a (by decide) hr (hx 0 (by decide)) fun u₁ f₁ q₁ => ?_
  refine f₁.sto a (by decide) hr (fun k hk d hd => by rw [rb, q₁]; exact hx 1 (by decide) k hk d hd) fun u₂ f₂ q₂ =>
    k u₂ (f₂.congr fun h hh r' _ => ?_) fun y j => (q₂ y j).trans (q₁ y j)
  constructor
  · rintro (h' | h')
    · exact Or.inl (Or.inl h')
    · rcases (by omega_using [hh] : h = 0 ∨ h = 1) with e | e
      · exact Or.inl (Or.inr ⟨e, h'⟩)
      · exact Or.inr ⟨e, h'⟩
  · rintro ((h' | h') | h')
    · exact Or.inl h'
    · exact Or.inr h'.2
    · exact Or.inr h'.2

end

/-! ## The states -/

/-- The bytes of the states of the messages. -/
def T (pk a16 : List Byte) (ty kp i η : Nat) (val : Nat → Nat → List Byte) (h k q : Nat) : Byte :=
  tb (pk ++ fld a16 ty (kp + k) (i + h) η ++ val h k) q

/-- What `fill` reads. -/
structure FP (S : Addr) (c : Nat) (pk a16 : List Byte) (ty kp i η : Nat) (val : Nat → Nat → List Byte) (u : State) : Prop where
  at_ : At S u
  c2 : 2 ≤ c
  c4 : c ≤ 4
  lpk : pk.length = 8 * c
  la16 : a16.length = 16
  vlen : ∀ h, ∀ k < 4, (val h k).length = 8 * c
  lane : ∀ j < 8 * c + 16, u.mem (at' S (3296 + j)) = if j < 8 * c then pk.getD j 0 else a16.getD (j - 8 * c) 0
  r9 : ∀ j < 8, (u.gpr .r9).extractLsb' (8 * j) 8 = if j < 4 then (toByte ty 4).getD j 0 else 0
  r10 : ∀ j < 8, (u.gpr .r10).extractLsb' (8 * j) 8 = if j < 4 then 0 else (toByte η 4).getD (j - 4) 0
  r13 : u.gpr .r13 = BitVec.ofNat 64 i
  i : i < 100
  kps : ∀ k < 4, ∀ j < 8, u.mem (at' S (oKp + 8 * k + j)) = if j < 4 then 0 else (toByte (kp + k) 4).getD (j - 4) 0
  vals : ∀ h < 2, ∀ w < c, ∀ k < 4, ∀ d < 8, u.mem (at' S (oRow h w + 8 * k + d)) = (val h k).getD (8 * w + d) 0

section
variable {S : Addr} {c : Nat} {pk a16 : List Byte} {ty kp i η : Nat} {val : Nat → Nat → List Byte} {u₀ u : State}
  {D : Nat → Nat → Prop} {is : List Instr} {Q : State → Prop} {Λ : Layout}

theorem FP.len (F : FP S c pk a16 ty kp i η val u₀) (h : Nat) {k : Nat} (hk : k < 4) :
    (pk ++ fld a16 ty (kp + k) (i + h) η ++ val h k).length = 16 * c + 32 := by
  rw [List.length_append, List.length_append, F.lpk, F.vlen h k hk, show (fld a16 ty (kp + k) (i + h) η).length = 32 by
    unfold fld; simp only [List.length_append, toByte_length, F.la16]]
  omega_using []

theorem FP.get (F : FP S c pk a16 ty kp i η val u₀) (h : Nat) {k : Nat} (hk : k < 4) {q : Nat} (hq : q < 16 * c + 32) :
    T pk a16 ty kp i η val h k q = if q < 8 * c then pk.getD q 0 else if q < 8 * c + 16 then a16.getD (q - 8 * c) 0 else
      if q < 8 * c + 20 then (toByte ty 4).getD (q - (8 * c + 16)) 0 else if q < 8 * c + 24 then (toByte (kp + k) 4).getD (q - (8 * c + 20)) 0 else
      if q < 8 * c + 28 then (toByte (i + h) 4).getD (q - (8 * c + 24)) 0 else if q < 8 * c + 32 then (toByte η 4).getD (q - (8 * c + 28)) 0 else
      (val h k).getD (q - (8 * c + 32)) 0 := by
  unfold T tb
  rw [ite_eq_left (by rw [F.len h hk]; exact hq)]
  exact msg_get F.lpk F.la16 q

theorem FP.pad (F : FP S c pk a16 ty kp i η val u₀) (h : Nat) {k : Nat} (hk : k < 4) {q : Nat} (hq : 16 * c + 32 ≤ q) :
    T pk a16 ty kp i η val h k q = if q = 16 * c + 32 then 0x1f else if q = 135 then 0x80 else 0 := by
  unfold T tb
  rw [ite_eq_right (by rw [F.len h hk]; omega_using [hq]), F.len h hk]

theorem moves_ok (F : FP S c pk a16 ty kp i η val u₀) (hc : nw Λ = c) :
    WP isa (.block ((List.range 2).flatMap fun h => (List.range (nw Λ)).flatMap fun w =>
      [ld .xmm0 (oRow h w), sto (oRow h (nw Λ + 4 + w)) .xmm0])) u₀
      (FI S (T pk a16 ty kp i η val) u₀ fun _ r => c + 4 ≤ r ∧ r < 2 * c + 4) := by
  have c4 := F.c4
  rw [hc]
  refine WP.mono (Wots4.wp_range_flatMap (P := fun n u => FI S (T pk a16 ty kp i η val) u₀ (fun h r => h < n ∧ c + 4 ≤ r ∧ r < 2 * c + 4) u) 2
    ⟨K.refl _ _, fun _ _ _ _ x => absurd x.1 (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ => rfl⟩ fun h hh u f => ?_)
    fun u f => f.congr fun h hh r _ => ⟨fun x => ⟨hh, x⟩, fun x => x.2⟩
  refine WP.mono (Wots4.wp_range_flatMap (P := fun n u => FI S (T pk a16 ty kp i η val) u₀
    (fun h' r => (h' < h ∧ c + 4 ≤ r ∧ r < 2 * c + 4) ∨ (h' = h ∧ c + 4 ≤ r ∧ r < c + 4 + n)) u) c
    (f.congr fun h' _ r _ => ⟨fun x => by omega_using [x], Or.inl⟩) fun w hw u f => ?_)
    fun u f => f.congr fun h' _ r _ => by constructor <;> intro x <;> omega_using [x]
  have ho := oRow_le (h := h) (r := w) hh (by omega_using [hw, c4])
  refine wp_ld (f.k.at F.at_) (Nat.le_trans ho (by decide)) fun u₁ k₁ m₁ _ v₁ => ?_
  refine (f.keep k₁ m₁).sto F.at_ hh (by omega_using [hw, c4]) (fun k hk d hd => ?_) fun u₂ f₂ _ => WP.block_nil
    (f₂.congr fun h' _ r _ => by constructor <;> intro x <;> omega_using [x])
  rw [v₁ k hk d hd, f.old h hh w (by omega_using [hw, c4]) (by omega_using [hw]) k hk d hd, F.vals h hh w hw k hk d hd,
    F.get h hk (by omega_using [hw, hd]), ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using []),
    ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using [])]
  exact congrArg (fun a => (val h k).getD a 0) (by omega_using [])

theorem shares_ok (F : FP S c pk a16 ty kp i η val u₀) (hc : nw Λ = c) (f : FI S (T pk a16 ty kp i η val) u₀ D u) :
    WP isa (.block ((List.range (nw Λ + 2)).flatMap fun w => share (Layout.laneA 0 + 8 * w) w)) u
      (FI S (T pk a16 ty kp i η val) u₀ fun h r => D h r ∨ r < c + 2) := by
  have c4 := F.c4
  rw [hc]
  refine Wots4.wp_range_flatMap (P := fun n u => FI S (T pk a16 ty kp i η val) u₀ (fun h r => D h r ∨ r < n) u) (c + 2)
    (f.congr fun h _ r _ => ⟨fun x => x.resolve_right (Nat.not_lt_zero _), Or.inl⟩) fun w hw u f => ?_
  rw [laneA_eq, Nat.mul_zero, Nat.add_zero]
  refine wp_bcst (f.k.at F.at_) (by omega_using [hw, c4]) fun u₁ k₁ m₁ _ v₁ => ?_
  rw [← List.append_nil (both w .xmm0)]
  refine (f.keep k₁ m₁).both F.at_ (by omega_using [hw, c4]) (fun h hh k hk d hd => ?_) fun u₂ f₂ _ => WP.block_nil
    (f₂.congr fun h _ r _ => ?_)
  · rw [v₁ k hk d hd, f.out (by omega_using []) (by omega_using [hw, c4, hd]), Nat.add_assoc, F.lane _ (by omega_using [hw, hd]),
      F.get h hk (by omega_using [hw, hd])]
    by_cases x : 8 * w + d < 8 * c
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x, ite_eq_left (by omega_using [hw, hd])]
  · constructor
    · rintro (x | x)
      · exact Or.inl (Or.inl x)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ x) with y | y
        · exact Or.inl (Or.inr y)
        · exact Or.inr y
    · rintro ((x | x) | x)
      · exact Or.inl x
      · exact Or.inr (Nat.lt_succ_of_lt x)
      · exact Or.inr (by omega_using [x])

theorem type_ok (F : FP S c pk a16 ty kp i η val u₀) (hc : nw Λ = c) (f : FI S (T pk a16 ty kp i η val) u₀ D u) :
    WP isa (.block (splat .xmm0 .r9 ++ [vbl .vpxor .xmm0 .xmm0 .rbx (oKp / 32)] ++ both (nw Λ + 2) .xmm0)) u
      (FI S (T pk a16 ty kp i η val) u₀ fun h r => D h r ∨ r = c + 2) := by
  have c4 := F.c4
  rw [hc, List.append_assoc]
  refine wp_splat fun u₁ k₁ _ m₁ _ v₁ => ?_
  have f₁ := f.keep k₁ m₁
  have a₁ := f₁.k.at F.at_
  refine wp_vxorLd (p := at' S oKp) (by rw [at_off, a₁.rbx]; rfl) (a₁.rw (by decide)) fun u₂ v₂ => ?_
  have f₂ := f₁.keep (K.vupd _ v₂) v₂.mem
  rw [← List.append_nil (both _ _)]
  refine f₂.both F.at_ (by omega_using [c4]) (fun h hh k hk d hd => ?_) fun u₃ f₃ _ => WP.block_nil f₃
  rw [rb, v₂.val k hk, BitVec.extractLsb'_xor, readW_ext _ _ hd, Offset.add_add, Offset.add_add, ← Nat.add_assoc,
    f₁.out (by unfold oKp; omega_using []) (by unfold oKp; omega_using [hk, hd]), F.kps k hk d hd]
  rw [show (q4 u₁ .xmm0 k).extractLsb' (8 * d) 8 = _ from v₁ k hk d, f.k.gpr _ (by decide) (by decide), F.r9 d hd]
  have g := F.get h hk (q := 8 * (c + 2) + d) (by omega_using [hd])
  rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using [])] at g
  rw [g]
  by_cases x : d < 4
  · rw [ite_eq_left x, ite_eq_left x, ite_eq_left (by omega_using [x])]
    refine (BitVec.xor_zero).trans (congrArg (fun a => (toByte ty 4).getD a 0) (by omega_using []))
  · rw [ite_eq_right x, ite_eq_right x, ite_eq_right (by omega_using [x]), ite_eq_left (by omega_using [hd])]
    exact (BitVec.zero_xor).trans (congrArg (fun a => (toByte (kp + k) 4).getD a 0) (by omega_using []))

theorem chain_byte : ∀ x < 102, ∀ j < 8,
    (BitVec.ofNat 64 x <<< 24).extractLsb' (8 * j) 8 = if j < 4 then (toByte x 4).getD j 0 else 0 := by decide +kernel

theorem hash_ok (F : FP S c pk a16 ty kp i η val u₀) (hc : nw Λ = c) (f : FI S (T pk a16 ty kp i η val) u₀ D u) :
    WP isa (.block ((List.range 2).flatMap fun h =>
      ([.mov .rax (.reg .r13), .alu .add .rax (.imm (BitVec.ofNat 32 h)), .shift .shl .rax 24, .alu .or .rax (.reg .r10)] : List Instr) ++
        splat .xmm0 .rax ++ [sto (oRow h (nw Λ + 3)) .xmm0])) u
      (FI S (T pk a16 ty kp i η val) u₀ fun h r => D h r ∨ r = c + 3) := by
  have c4 := F.c4
  rw [hc]
  refine WP.mono (Wots4.wp_range_flatMap (P := fun n u => FI S (T pk a16 ty kp i η val) u₀ (fun h r => D h r ∨ (h < n ∧ r = c + 3)) u) 2
    (f.congr fun h _ r _ => ⟨fun x => x.resolve_right fun y => Nat.not_lt_zero _ y.1, Or.inl⟩) fun h hh u f => ?_)
    fun u f => f.congr fun h hh r _ => ⟨fun x => x.imp_right fun y => ⟨hh, y⟩, fun x => x.imp_right fun y => y.2⟩
  rw [List.append_assoc]
  refine wp_mov fun u₁ w₁ => wp_addi fun u₂ w₂ => wp_shl (by decide) (by decide) fun u₃ w₃ => wp_or fun u₄ w₄ => ?_
  have k₄ := (((K.upd [] w₁ (.inl rfl)).trans (K.upd [] w₂ (.inl rfl))).trans (K.upd [] w₃ (.inl rfl))).trans (K.upd [] w₄ (.inl rfl))
  refine wp_splat fun u₅ k₅ _ m₅ _ v₅ => ?_
  refine (f.keep (k₄.trans k₅) (by rw [m₅, w₄.mem, w₃.mem, w₂.mem, w₁.mem])).sto F.at_ hh (by omega_using [c4]) (fun k hk d hd => ?_)
    fun u₆ f₆ _ => WP.block_nil (f₆.congr fun h' _ r _ => ?_)
  · have e : u₄.gpr .rax = BitVec.ofNat 64 (i + h) <<< 24 ||| u₀.gpr .r10 := by
      rw [w₄.gpr, w₃.gpr, w₂.gpr, w₁.gpr, w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide),
        f.k.gpr _ (by decide) (by decide), f.k.gpr _ (by decide) (by decide), F.r13, sext_ofNat (by omega_using [hh]), ← BitVec.ofNat_add]
    rw [v₅ k hk d, e, BitVec.extractLsb'_or, chain_byte _ (by have := F.i; omega_using [this, hh]) d hd, F.r10 d hd]
    have g := F.get h hk (q := 8 * (c + 3) + d) (by omega_using [hd])
    rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using [])] at g
    rw [g]
    by_cases x : d < 4
    · rw [ite_eq_left x, ite_eq_left x, ite_eq_left (by omega_using [x])]
      exact (BitVec.or_zero).trans (congrArg (fun a => (toByte (i + h) 4).getD a 0) (by omega_using []))
    · rw [ite_eq_right x, ite_eq_right x, ite_eq_right (by omega_using [x]), ite_eq_left (by omega_using [hd])]
      exact (BitVec.zero_or).trans (congrArg (fun a => (toByte η 4).getD a 0) (by omega_using []))
  · constructor
    · rintro (x | ⟨x, y⟩)
      · exact Or.inl (Or.inl x)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ x) with z | z
        · exact Or.inl (Or.inr ⟨z, y⟩)
        · exact Or.inr ⟨z, y⟩
    · rintro ((x | x) | x)
      · exact Or.inl x
      · exact Or.inr ⟨Nat.lt_succ_of_lt x.1, x.2⟩
      · exact Or.inr ⟨by omega_using [x.1], x.2⟩

/-- A register with the bytes `b` in every lane, to a row after the messages. -/
theorem padRow_ok (F : FP S c pk a16 ty kp i η val u₀) (f : FI S (T pk a16 ty kp i η val) u₀ D u) {r : Nat} (h₁ : 2 * c + 4 ≤ r) (h₂ : r < 25)
    (hx : ∀ k < 4, ∀ d < 8, rb u .xmm0 k d = if 8 * r + d = 16 * c + 32 then 0x1f else if 8 * r + d = 135 then 0x80 else 0)
    (k : ∀ u', FI S (T pk a16 ty kp i η val) u₀ (fun h' r' => D h' r' ∨ r' = r) u' → (∀ y j, q4 u' y j = q4 u y j) → WP isa (.block is) u' Q) :
    WP isa (.block (both r .xmm0 ++ is)) u Q :=
  f.both F.at_ h₂ (fun h _ k hk d hd => by rw [hx k hk d hd, F.pad h hk (by omega_using [h₁])]) k

theorem zeros_ok (F : FP S c pk a16 ty kp i η val u₀) (a n : Nat) (h₁ : 2 * c + 5 ≤ a) (h₂ : a + n ≤ 25) (h₃ : a + n ≤ 16 ∨ 17 ≤ a)
    (f : FI S (T pk a16 ty kp i η val) u₀ D u) (hz : ∀ k < 4, q4 u .xmm0 k = 0) :
    WP isa (.block ((List.range n).flatMap fun k => both (a + k) .xmm0)) u fun u' =>
      FI S (T pk a16 ty kp i η val) u₀ (fun h r => D h r ∨ (a ≤ r ∧ r < a + n)) u' ∧ ∀ k < 4, q4 u' .xmm0 k = 0 := by
  refine Wots4.wp_range_flatMap (P := fun n u => FI S (T pk a16 ty kp i η val) u₀ (fun h r => D h r ∨ (a ≤ r ∧ r < a + n)) u ∧
    ∀ k < 4, q4 u .xmm0 k = 0) n
    ⟨f.congr fun h _ r _ => ⟨fun x => x.resolve_right (by omega_using []), Or.inl⟩, hz⟩ fun w hw u ⟨f, z⟩ => ?_
  rw [← List.append_nil (both _ _)]
  refine padRow_ok F f (by omega_using [h₁]) (by omega_using [h₂, hw]) (fun k hk d hd => ?_) fun u₁ f₁ q₁ => WP.block_nil
    ⟨f₁.congr fun h _ r _ => ?_, fun k hk => (q₁ _ _).trans (z k hk)⟩
  · rw [rb, z k hk, ite_eq_right (by omega_using [h₁]), ite_eq_right (by omega_using [h₃, hw, hd])]; exact BitVec.extractLsb'_zero
  · constructor
    · rintro (x | x)
      · exact Or.inl (Or.inl x)
      · by_cases y : r = a + w
        · exact Or.inr y
        · exact Or.inl (Or.inr (by omega_using [x, y]))
    · rintro ((x | x) | x)
      · exact Or.inl x
      · exact Or.inr (by omega_using [x])
      · exact Or.inr (by omega_using [x])

theorem wp_movi64 {d : Reg} {v : BitVec 64} (k : ∀ u', Upd u u' d v → WP isa (.block is) u' Q) :
    WP isa (.block (.movImm64 d v :: is)) u Q := WP.cons rfl (k _ (Upd.setReg _ _ _))

/-- `fill` lays out the states of the messages. -/
theorem fill_ok (F : FP S c pk a16 ty kp i η val u₀) (hc : nw Λ = c) :
    WP isa (.block (fill Λ)) u₀ fun u => K [⟨S, 1600⟩] u₀ u ∧
      ∀ h < 2, ∀ k < 4, ∀ q < 200, u.mem (at' S (oRow h (q / 8) + 8 * k + q % 8)) = T pk a16 ty kp i η val h k q := by
  have c2 := F.c2
  have c4 := F.c4
  unfold fill
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (moves_ok F hc) fun u₁ f₁ => ?_)
  refine WP.block_append (WP.mono (shares_ok F hc f₁) fun u₂ f₂ => ?_)
  rw [← List.append_assoc, ← List.append_assoc]
  refine WP.block_append (WP.mono (by rw [List.append_assoc]; exact type_ok F hc f₂) fun u₃ f₃ => ?_)
  refine WP.block_append (WP.mono (hash_ok F hc f₃) fun u₄ f₄ => ?_)
  refine wp_mov32i fun u₅ w₅ => wp_splat fun u₆ k₆ _ m₆ _ v₆ => ?_
  have f₆ := f₄.keep ((K.upd [] w₅ (.inl rfl)).trans k₆) (m₆.trans w₅.mem)
  rw [hc]
  refine padRow_ok F f₆ (Nat.le_refl _) (by omega_using [c4]) (fun k hk d hd => ?_) fun u₇ f₇ _ => ?_
  · rw [v₆ k hk d, w₅.gpr, ite_eq_right (show ¬ 8 * (2 * c + 4) + d = 135 by omega_using [c4, hd])]
    have : ∀ d < 8, ((0x1f : BitVec 32).setWidth 64).extractLsb' (8 * d) 8 = if d = 0 then (0x1f : Byte) else 0 := by decide
    refine (this d hd).trans (ite_congr (propext (by constructor <;> intro x <;> omega_using [x])) (fun _ => rfl) fun _ => rfl)
  refine wp_vxor fun u₈ v₈ => ?_
  have z₈ : ∀ k < 4, q4 u₈ .xmm0 k = 0 := fun k hk => (v₈.val k hk).trans BitVec.xor_self
  have z := zeros_ok F (2 * c + 5) (11 - 2 * c) (Nat.le_refl _) (by omega_using [c4]) (Or.inl (by omega_using [c4]))
    (f₇.keep (K.vupd _ v₈) v₈.mem) z₈
  refine WP.block_append (M := isa) (l₁ := (List.range (11 - 2 * c)).flatMap fun k => both (2 * c + 5 + k) .xmm0)
    (WP.mono z fun u₉ ⟨f₉, z₉⟩ => ?_)
  refine WP.block_append (WP.mono (zeros_ok F 17 8 (by omega_using [c4]) (by decide) (Or.inr (by decide)) f₉ z₉) fun u₁₀ ⟨f₁₀, _⟩ => ?_)
  refine wp_movi64 fun u₁₁ w₁₁ => wp_splat fun u₁₂ k₁₂ _ m₁₂ _ v₁₂ => ?_
  have f₁₂ := f₁₀.keep ((K.upd [] w₁₁ (.inl rfl)).trans k₁₂) (m₁₂.trans w₁₁.mem)
  rw [← List.append_nil (both _ _)]
  refine padRow_ok F f₁₂ (by omega_using [c4]) (by decide) (fun k hk d hd => ?_) fun u₁₃ f₁₃ _ => WP.block_nil ⟨f₁₃.k, fun h hh k hk q hq => ?_⟩
  · rw [v₁₂ k hk d, w₁₁.gpr, ite_eq_right (show ¬ 8 * 16 + d = 16 * c + 32 by omega_using [c4])]
    have : ∀ d < 8, (0x8000000000000000 : BitVec 64).extractLsb' (8 * d) 8 = if d = 7 then (0x80 : Byte) else 0 := by decide
    refine (this d hd).trans (ite_congr (propext (by constructor <;> intro x <;> omega_using [x])) (fun _ => rfl) fun _ => rfl)
  · rw [f₁₃.new h hh (q / 8) (by omega_using [hq]) (by omega_using [hq, c2, c4]) k hk (q % 8) (by omega_using [])]
    exact congrArg _ (by omega_using [])

end

end VG.Proof.SlhDsa.X86_64.WotsShake
