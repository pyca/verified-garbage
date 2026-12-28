module

public import VerifiedGarbage.Impl.Mont.X86_64
public import VerifiedGarbage.Proof.X25519.X86_64.Step
public import VerifiedGarbage.Proof.Mont.Words
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Montgomery arithmetic on x86-64: words in registers and in the working space

Numbers of several words: in registers (`regsVal`, little-endian over a list
of registers) and in the working space (`wordsVal`), which is `size` bytes at
`base`, the value of `rdi` (`Scr`). The loads and stores of the arithmetic,
and what they leave unchanged.
-/

@[expose] public section

namespace VG.Proof.Mont.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- The registers `rs` read as a little-endian number. -/
def regsVal (s : State) : List Reg → Nat
  | [] => 0
  | r :: rs => (s.gpr r).toNat + 2 ^ 64 * regsVal s rs

theorem regsVal_lt (s : State) (rs : List Reg) : regsVal s rs < 2 ^ (64 * rs.length) := by
  induction rs with
  | nil => exact Nat.one_pos
  | cons r rs ih =>
    rw [List.length_cons, pow64_succ]
    exact word_add_lt (s.gpr r).isLt ih

theorem regsVal_append (s : State) (rs qs : List Reg) :
    regsVal s (rs ++ qs) = regsVal s rs + 2 ^ (64 * rs.length) * regsVal s qs := by
  induction rs with
  | nil => simp only [List.nil_append, regsVal, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul, Nat.zero_add]
  | cons r rs ih =>
    rw [List.cons_append, regsVal, ih, regsVal, List.length_cons, pow64_succ, Nat.mul_add,
      Nat.mul_assoc]
    omega_using []

theorem regsVal_congr {s s' : State} {rs : List Reg} (h : ∀ r ∈ rs, s'.gpr r = s.gpr r) :
    regsVal s' rs = regsVal s rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [regsVal, h r (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- `size` bytes at `base` are in a region of `rs` that begins there. -/
def Begins (rs : List Region) (base : Addr) (size : Nat) : Prop := ∃ n, size ≤ n ∧ (⟨base, n⟩ : Region) ∈ rs

theorem Begins.of_mem {rs : List Region} {base : Addr} {size : Nat} (h : (⟨base, size⟩ : Region) ∈ rs) : Begins rs base size :=
  ⟨size, Nat.le_refl _, h⟩

theorem Begins.mono {rs : List Region} {base : Addr} {a b : Nat} (h : Begins rs base b) (hab : a ≤ b) : Begins rs base a :=
  h.imp fun _ h => ⟨Nat.le_trans hab h.1, h.2⟩

theorem Begins.append {rs : List Region} {base : Addr} {size : Nat} (h : Begins rs base size) (l : List Region) :
    Begins (l ++ rs) base size :=
  h.imp fun _ h => ⟨h.1, List.mem_append_right _ h.2⟩

theorem Begins.inRegions {rs : List Region} {base a : Addr} {size n : Nat} (h : Begins rs base size)
    (hc : (⟨base, size⟩ : Region).Contains a n) : InRegions rs a n :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h2, Nat.le_trans hc h1⟩

/-- A region that has all of the `size` bytes. -/
theorem Begins.region {rs : List Region} {base : Addr} {size : Nat} (h : Begins rs base size) (l : List Region) :
    ∃ R ∈ l ++ rs, ∀ {a n}, (⟨base, size⟩ : Region).Contains a n → R.Contains a n :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, List.mem_append_right _ h2, fun hc => Nat.le_trans hc h1⟩

/-- The working space: `rdi` holds its base `base`, its first `size` bytes are writable and it
does not wrap around. -/
structure Scr (s : State) (base : Addr) (size : Nat) : Prop where
  rdi : s.gpr .rdi = base
  wr : Begins s.wr base size
  nowrap : base.toNat + size ≤ 2 ^ 64

/-- Less of the working space. -/
theorem Scr.mono {s : State} {base : Addr} {a b : Nat} (h : Scr s base b) (hab : a ≤ b) : Scr s base a :=
  ⟨h.rdi, h.wr.mono hab, Nat.le_trans (Nat.add_le_add_left hab _) h.nowrap⟩

/-- `Scr` after code that is proven to keep it for fewer bytes. -/
theorem Scr.regrow {s s' : State} {base : Addr} {a b : Nat} (h : Scr s base b) (h' : Scr s' base a) (hw : s'.wr = s.wr) :
    Scr s' base b := ⟨h'.rdi, hw ▸ h.wr, h.nowrap⟩

theorem ea_sc (s : State) (d : Nat) : s.ea (sc d) = off (s.gpr .rdi) d := by
  simp only [State.ea, sc, BitVec.ofInt_natCast]

theorem Scr.contains {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d n : Nat}
    (h : d + n ≤ size) (hn : 0 < n) : (⟨base, size⟩ : Region).Contains (off base d) n :=
  Offset.contains_base base h (by have := hs.nowrap; omega_using [h, hn, this])

theorem load_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) : s.load64 (s.ea (sc d)) = some (word s.mem base d) := by
  rw [ea_sc, hs.rdi, State.load64, ite_eq_left ((hs.wr.append _).inRegions (hs.contains hd (by decide)))]

theorem readSrc_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) : readSrc s (.mem (sc d)) = some (word s.mem base d) := load_sc hs hd

theorem store_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) (v : BitVec 64) :
    s.store64 (s.ea (sc d)) v = some { s with mem := s.mem.writeW (off base d) v } := by
  rw [ea_sc, hs.rdi, State.store64, ite_eq_left (hs.wr.inRegions (hs.contains hd (by decide)))]

theorem ld_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) : InRegions (s.rd ++ s.wr) (off base d) 8 :=
  (hs.wr.append _).inRegions (hs.contains hd (by decide))

theorem st_sc {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) : InRegions s.wr (off base d) 8 :=
  hs.wr.inRegions (hs.contains hd (by decide))

theorem Scr.of_keeps {rs : List Reg} {s s' : State} {base : Addr} {size : Nat}
    (hs : Scr s base size) (h : Keeps rs s s') (hr : .rdi ∉ rs) : Scr s' base size :=
  ⟨(h.1 _ hr).trans hs.rdi, h.2.2.2 ▸ hs.wr, hs.nowrap⟩

/-- The modulus's `n` words at `M.mo`, unless it is P-384's `p` (`M.sparse`),
whose reductions never read them. -/
def MoVal (M : Mod) (m : Nat) (mem : Mem) (base : Addr) : Prop :=
  M.sparse = false → wordsVal mem base M.mo M.n = m

theorem MoVal.lt {M : Mod} {m : Nat} {mem : Mem} {base : Addr} (hok : M.ok m = true)
    (h : MoVal M m mem base) : m < 2 ^ (64 * M.n) := by
  cases hs : M.sparse
  · exact (h hs) ▸ wordsVal_lt _ _ _ _
  · obtain ⟨hn, rfl⟩ := Mod.ok_sparse hok hs
    rw [hn]; decide +kernel

theorem MoVal.of_val {M : Mod} {m : Nat} {mem : Mem} {base : Addr}
    (h : wordsVal mem base M.mo M.n = m) : MoVal M m mem base := fun _ => h

/-- `ModOk` for the products' rounds: the modulus's words in memory only if
the reduction reads them (`MoVal`). -/
structure ModOkR (M : Mod) (size m : Nat) (mem : Mem) (base : Addr) : Prop where
  n0 : 0 < M.n
  n7 : M.n < 7
  mo : M.mo + 8 * M.n ≤ size
  val : MoVal M m mem base
  inv : (m * M.minv.toNat + 1) % 2 ^ 64 = 0
  red : M.ok m = true

theorem _root_.VG.Proof.Mont.ModOk.toR {M : Mod} {size m : Nat} {mem : Mem} {base : Addr}
    (h : ModOk M size m mem base) : ModOkR M size m mem base :=
  ⟨h.n0, h.n7, h.mo, .of_val h.val, h.inv, h.red⟩

end VG.Proof.Mont.X86_64
