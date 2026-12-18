module

public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Impl.SlhDsa.X86.Verify
public import VerifiedGarbage.Proof.SlhDsa.X86.TabWitness
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), verification: tools

What the proofs of `forsPk` and `xmssPk` (`Impl/SlhDsa/X86/Verify.lean`)
share:

* pieces (`Piece`, `Proof/MlKem/X86/Piece.lean`) split on a public function
  of the entry state (`Piece.cases`), and a block as two (`Piece.blockApp`);
* the taint analysis of blocks whose repeated parts (`copyWords`, a range of
  indices) leave the taint as they found it (`checkBlock_flatMap`);
* the bytes a word store writes, a field of an address stored big-endian
  (`setField_ok`, `setFieldR_ok`, `setFieldM_ok`), and a copy of words
  (`copyWords_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Spec.SlhDsa (Params)

/-! ## Pieces -/

theorem exec_blockApp {a b : List Instr} {s s' : State} {t : List Leak} :
    Exec isa (.block (a ++ b)) s t s' ↔ Exec isa (.seq (.block a) (.block b)) s t s' := by
  constructor
  · intro h
    rw [Exec.block_iff, execBlock_append] at h
    cases ha : execBlock isa a s with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha, Option.bind_some] at h
      cases hb : execBlock isa b p.1 with
      | none => rw [hb] at h; cases h
      | some q =>
        rw [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .seq (.block ha) (.block hb)
  · intro h
    cases h with
    | seq h₁ h₂ =>
      rw [Exec.block_iff] at h₁ h₂ ⊢
      rw [execBlock_append, h₁, Option.bind_some, h₂, Option.map_some]

namespace Piece

variable {Pre : State → Prop} {Pub : State → State → Prop}

/-- A block, as two. -/
theorem blockApp {A B : State → State → Prop} {a b : List Instr}
    (h : Piece Pre Pub A B (.seq (.block a) (.block b))) : Piece Pre Pub A B (.block (a ++ b)) where
  wp s₀ s h₀ ha := by
    obtain ⟨t, s', e, hb⟩ := h.wp s₀ s h₀ ha
    exact ⟨t, s', exec_blockApp.mpr e, hb⟩
  ct s₀ s₀' h₀ h₀' hp := fun s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂ =>
    h.ct s₀ s₀' h₀ h₀' hp s₁ s₂ t₁ t₂ s₁' s₂' hr (exec_blockApp.mp e₁) (exec_blockApp.mp e₂)

/-- A piece proven for each value of a public function of the entry state. -/
theorem cases {A B : State → State → Prop} {c : Prog isa} {α : Sort _} (f : State → α)
    (hf : ∀ s₀ s₀', Pre s₀ → Pre s₀' → Pub s₀ s₀' → f s₀ = f s₀')
    (h : ∀ v, Piece (fun s₀ => Pre s₀ ∧ f s₀ = v) Pub A B c) : Piece Pre Pub A B c where
  wp s₀ s h₀ ha := (h (f s₀)).wp s₀ s ⟨h₀, rfl⟩ ha
  ct s₀ s₀' h₀ h₀' hp := (h (f s₀)).ct s₀ s₀' ⟨h₀, rfl⟩ ⟨h₀', (hf _ _ h₀ h₀' hp).symm⟩ hp

/-- Nothing to run. -/
theorem skip {A B : State → State → Prop} (h : ∀ s₀ s, Pre s₀ → A s₀ s → B s₀ s) :
    Piece Pre Pub A B (.block []) :=
  Piece.taint [] (fun s₀ s h₀ ha => WP.block_nil (h s₀ s h₀ ha)) (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr)
    (hc := .block [] 1) rfl

end Piece

/-! ## The taint analysis of blocks -/

/-- A block's check, with no intermediate taints. -/
theorem check_block (τ : VG.X86.Taint.T) (is : List Instr) (cs : Nat) :
    VG.X86.taint.check τ (.block is) (.block [] cs) = VG.X86.taint.checkBlock τ is := rfl

theorem checkBlock_app {M : ISA} {A : Taint M} {τ τ' : A.T} {a : List M.Instr} (h : A.checkBlock τ a = some τ')
    (b : List M.Instr) : A.checkBlock τ (a ++ b) = A.checkBlock τ' b := by
  induction a generalizing τ with
  | nil => cases Option.some.inj h; rfl
  | cons i a ih =>
    rw [List.cons_append, Taint.checkBlock_cons]
    rw [Taint.checkBlock_cons] at h
    cases hs : A.step τ i with
    | none => rw [hs] at h; cases h
    | some σ => rw [hs] at h; rw [Option.bind_some]; exact ih h

/-- Repeated parts that leave the taint as they found it. -/
theorem checkBlock_flatMap {M : ISA} {A : Taint M} {τ : A.T} {f : Nat → List M.Instr}
    (h : ∀ i, A.checkBlock τ (f i) = some τ) (w : Nat) (rest : List M.Instr) :
    A.checkBlock τ ((List.range w).flatMap f ++ rest) = A.checkBlock τ rest := by
  induction w generalizing rest with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, ih, checkBlock_app (h w)]

/-- A copy of words keeps the taint, when `eax` is secret and the pointers
are public. -/
theorem checkBlock_copy {τ : VG.X86.taint.T} {t s : Reg}
    (h : ∀ d₁ d₂, VG.X86.taint.checkBlock τ
      [.mov .eax (.mem (Impl.MlKem.X86.at_ s d₁)), .store (Impl.MlKem.X86.at_ t d₂) .eax] = some τ)
    (d₂ d₁ w : Nat) (rest : List Instr) :
    VG.X86.taint.checkBlock τ (Impl.SlhDsa.X86.copyWords t d₂ s d₁ w ++ rest) =
      VG.X86.taint.checkBlock τ rest :=
  checkBlock_flatMap (fun _ => h _ _) w rest

/-! ## Single instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movzx d, byte [b + o]` -/
theorem wp_movzx8 {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 1)
    (k : ∀ s', Upd s s' d ((s.mem (addr B o)).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setReg d _) (by simp only [exec, State.load8, ea_mk, hb, hin, ite_true, Option.map_some])
    (k _ (Upd.setReg _ _ _))

/-- `mov byte [b + o], r8` -/
theorem wp_store8 {b : Reg} {r : Reg8} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hout : InRegions s.wr (addr B o) 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store8 ⟨b, o⟩ r :: is)) s Q := by
  refine cons (s' := { s with mem := s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [exec, State.store8, ea_mk, hb, hout, ite_true]

/-- `cmp d, [b + o]`: CF is `d < [b + o]` (unsigned), ZF is `d = [b + o]`. -/
theorem wp_cmpm {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 4)
    (k : ∀ s', Fupd s s' → s'.cf = some (decide ((s.gpr d).toNat < (s.mem.readW (addr B o) 32).toNat)) →
      s'.zf = some (s.gpr d - s.mem.readW (addr B o) 32 == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp d (.mem ⟨b, o⟩) :: is)) s Q :=
  cons (s' := arithFlags s (s.gpr d - s.mem.readW (addr B o) 32)
      (decide ((s.gpr d).toNat < (s.mem.readW (addr B o) 32).toNat))
      (subOverflow (s.gpr d) (s.mem.readW (addr B o) 32) (s.gpr d - s.mem.readW (addr B o) 32)))
    (by simp only [exec, execAlu, readSrc_mem hb hin, Option.bind_some])
    (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl)

/-- `and d, imm`, with ZF. -/
theorem wp_andiZ {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d &&& v) → s'.zf = some (s.gpr d &&& v == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q :=
  cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

/-- `add d, imm`, with CF. -/
theorem wp_addiC {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d + v) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q :=
  wp_addi k

end

/-! ## Bytes of memory -/

theorem bytesAt_length' (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem bytesAt_getD (m : Mem) (a : Addr) {n i : Nat} (hi : i < n) :
    (bytesAt m a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem bytesAt_eq_of {m : Mem} {a : Addr} {n : Nat} {L : List Byte} (hl : L.length = n)
    (h : ∀ i < n, m (a + BitVec.ofNat 64 i) = L.getD i 0) : bytesAt m a n = L := by
  apply List.ext_getElem (by rw [bytesAt_length', hl])
  intro i h₁ h₂
  rw [bytesAt_length'] at h₁
  have e := h i h₁
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

/-- A word a frame does not meet is unchanged. -/
theorem readW_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (Region.contains_self a 4) hd (by decide)

/-- Byte `i < 4` of a word store. -/
theorem writeW_byte (m : Mem) (a : Addr) (v : BitVec 32) {i : Nat} (hi : i < 4) :
    m.writeW a v (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  rw [Mem.readW_byte (m.writeW a v) a hi, Mem.readW_writeW_self32]

/-- A byte outside a word store. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 32) {x : Addr} (hx : ¬ (x - a).toNat < 4) :
    m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  exact ite_eq_right hx

/-- A byte store. -/
theorem writeB_self (m : Mem) (a : Addr) (v : Byte) : m.writeW a v a = v := by
  simp [Mem.writeW, Mem.write]

theorem writeB_out (m : Mem) (a : Addr) (v : Byte) {x : Addr} (hx : x ≠ a) : m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  refine ite_eq_right fun h => hx ?_
  have : (x - a).toNat = 0 := by omega_using [h]
  have e : x - a = 0 := BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  have := BitVec.sub_add_cancel x a
  rw [e] at this
  rw [← this]; exact BitVec.zero_add a

/-- The frame of a word store. -/
theorem frame_writeW (m : Mem) (a : Addr) {w : Nat} (v : BitVec w) : Frame [⟨a, w / 8⟩] m (m.writeW a v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith)

/-- The four bytes a word store writes. -/
theorem bytesAt_writeW (m : Mem) (a : Addr) (v : BitVec 32) :
    bytesAt (m.writeW a v) a 4 = (List.range 4).map fun d => v.extractLsb' (8 * d) 8 := by
  simp only [bytesAt]
  exact List.map_congr_left fun d hd => writeW_byte _ _ _ (List.mem_range.mp hd)

/-! ## Fields of an address -/

theorem bswap_byte (x : BitVec 32) : ∀ d < 4, (bswap x).extractLsb' (8 * d) 8 = x.extractLsb' (8 * (3 - d)) 8 := by
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega_using [hd]
  rcases this with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem toByte4_getD (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (Spec.SlhDsa.toByte x.toNat 4).getD d 0 = x.extractLsb' (8 * (3 - d)) 8 := by
  simp only [Spec.SlhDsa.toByte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ (4 - 1 - d) = 2 ^ (8 * (3 - d)) by rw [Nat.pow_mul]]

/-- A word stored byte-reversed holds its value's bytes most significant first. -/
theorem bytesAt_bswap (m : Mem) (a : Addr) (x : BitVec 32) :
    bytesAt (m.writeW a (bswap x)) a 4 = Spec.SlhDsa.toByte x.toNat 4 := by
  rw [bytesAt_writeW]
  apply List.ext_getElem (by simp [Spec.SlhDsa.toByte])
  intro d h₁ _
  simp only [List.length_map, List.length_range] at h₁
  rw [List.getElem_map, List.getElem_range, bswap_byte _ _ h₁, ← toByte4_getD x h₁,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Spec.SlhDsa.toByte]; omega_using [h₁]),
    Option.getD_some]

/-- What a field's store does: `toByte v 4` at `a`, nothing else. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `setField b d v`: the field at `[b + d]` set to `v`. -/
theorem setField_ok {b : Reg} (hb : b ≠ .eax) {d v : Nat} {a : Addr} (hv : v < 2 ^ 32)
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (k : ∀ s', FieldPost s s' a v → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setField b d v ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setField, List.cons_append, List.nil_append]
  refine wp_movi fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap, toNat_ofNat_lt hv]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

/-- `setFieldR b d r`: the field at `[b + d]` set to the register `r`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .eax) {d : Nat} {a : Addr}
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (k : ∀ s', FieldPost s s' a (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldR b d r ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setFieldR, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

/-- `setFieldM b d sr e`: the field at `[b + d]` set to the word at `[sr + e]`. -/
theorem setFieldM_ok {b sr : Reg} (hb : b ≠ .eax) {d e : Nat} {a : Addr}
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (hsrc : InRegions (s.rd ++ s.wr) (addr (s.gpr sr) e) 4)
    (k : ∀ s', FieldPost s s' a (s.mem.readW (addr (s.gpr sr) e) 32).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldM b d sr e ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setFieldM, List.cons_append, List.nil_append]
  refine wp_ldm rfl hsrc fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

end

/-! ## Copies -/

/-- What `copyWords` from `src` to `dst` does, for `len` bytes. -/
structure CopyPost (s s' : State) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem dst len = bytesAt s.mem src len
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

theorem copyWords_succ (t : Reg) (d₂ : Nat) (src : Reg) (d₁ j : Nat) :
    Impl.SlhDsa.X86.copyWords t d₂ src d₁ (j + 1) = Impl.SlhDsa.X86.copyWords t d₂ src d₁ j ++
      ([.mov .eax (.mem (Impl.MlKem.X86.at_ src (d₁ + 4 * j))),
        .store (Impl.MlKem.X86.at_ t (d₂ + 4 * j)) .eax] : List Instr) := by
  simp [Impl.SlhDsa.X86.copyWords, List.range_succ, List.flatMap_append]

theorem ofNat_add' (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `copyWords t d₂ src d₁ w`: the `4w` bytes at `[src + d₁]` (at `S`) copied
to `[t + d₂]` (at `D`), the two ranges apart. -/
theorem copyWords_ok {t src : Reg} (ht : t ≠ .eax) (hs : src ≠ .eax) {d₂ d₁ w : Nat} {s : State} {D S : Addr}
    (hD : ∀ j < w, addr (s.gpr t) (d₂ + 4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hS : ∀ j < w, addr (s.gpr src) (d₁ + 4 * j) = S + BitVec.ofNat 64 (4 * j))
    (hdst : ∀ j < w, InRegions s.wr (D + BitVec.ofNat 64 (4 * j)) 4)
    (hsrc : ∀ j < w, InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 (4 * j)) 4)
    (hdis : Region.Disjoint ⟨D, 4 * w⟩ ⟨S, 4 * w⟩) (hw : 4 * w < 2 ^ 32) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords t d₂ src d₁ w)) s (fun s' => CopyPost s s' D S (4 * w)) := by
  suffices h : ∀ j ≤ w, WP isa (.block (Impl.SlhDsa.X86.copyWords t d₂ src d₁ j)) s
      (fun s' => CopyPost s s' D S (4 * j) ∧ ∀ q < 4 * j, s'.mem (D + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q)) from
    (h w (Nat.le_refl _)).mono fun _ h => h.1
  intro j
  induction j with
  | zero =>
    intro _
    exact WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, by simpa using Frame.refl [⟨D, 0⟩] s.mem⟩,
      fun q hq => absurd hq (by omega_using [])⟩
  | succ j ih =>
    intro hj
    rw [copyWords_succ]
    refine WP.block_append (WP.mono (ih (by omega_using [hj])) fun s₁ ⟨c₁, b₁⟩ => ?_)
    refine wp_ldm (B := s.gpr src) (c₁.gpr _ hs) (by rw [c₁.rd, c₁.wr, hS j (by omega_using [hj])]; exact hsrc j (by omega_using [hj]))
      fun s₂ u₂ => ?_
    refine wp_stm (B := s.gpr t) (by rw [u₂.other _ ht, c₁.gpr _ ht])
      (by rw [u₂.wr, c₁.wr, hD j (by omega_using [hj])]; exact hdst j (by omega_using [hj])) fun s₃ u₃ => WP.block_nil ?_
    rw [hS j (by omega_using [hj])] at u₂
    rw [hD j (by omega_using [hj])] at u₃
    have hsrcb : ∀ q < 4 * w, s₁.mem (S + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q) := fun q hq =>
      c₁.frame.bytes (R := ⟨S, 4 * w⟩) (by
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.symm).sub_right (Region.sub_prefix (by omega_using [hj]))) (by show 4 * w ≤ 2 ^ 64; omega_using [hw])
        (by show q < 4 * w; omega_using [hq, hj])
    have hb : ∀ q < 4 * (j + 1), s₃.mem (D + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q) := by
      intro q hq
      rw [u₃.mem, u₂.gpr, u₂.mem]
      by_cases c : q < 4 * j
      · rw [writeW_out _ _ _ (by
            rw [Offset.sub_toNat' _ (by omega_using [hw, hj]) (by omega_using [hw, hj, hq])]
            split <;> rename_i hh <;> omega_using [c, hh, hw, hj, hq]), b₁ q c]
      · rw [show D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (q - 4 * j) by
            rw [ofNat_add', show 4 * j + (q - 4 * j) = q by omega_using [c]],
          writeW_byte _ _ _ (by omega_using [hq, c]), ← Mem.readW_byte _ _ (by omega_using [hq, c]),
          ofNat_add', show 4 * j + (q - 4 * j) = q by omega_using [c], hsrcb q (by omega_using [hq, hj])]
    refine ⟨⟨fun r h => by rw [u₃.gpr, u₂.other _ h, c₁.gpr _ h], by rw [u₃.rd, u₂.rd, c₁.rd],
      by rw [u₃.wr, u₂.wr, c₁.wr], bytesAt_ext hb, ?_⟩, hb⟩
    rw [u₃.mem, u₂.mem]
    refine Frame.writeW (c₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_using [])⟩)
      (List.mem_singleton_self _) _ ?_
    exact Offset.contains_base _ (by omega_using []) (by omega_using [hw, hj])

/-! ## The precondition, and the body of the leaf -/


section Ctx
variable (p : Params) (stk4 SL : Nat)

/-- What the preconditions of `forsPk` and `xmssPk` say of the regions and
of `scratch`, for the signature of `SL` bytes. -/
structure Base (s₀ : State) : Prop where
  R : Regions 2 (stk4 + 36) s₀ [⟨(arg s₀ 0).setWidth 64, SL⟩] ⟨scrA s₀, 0⟩
  env : ∃ pkSeed a16, Env p s₀.mem (scrA s₀) pkSeed a16

/-- What the body may change. -/
def W (s₀ : State) : List Region := changes p (scrA s₀) ++ [below (E0 s₀ - 16) (20 + stk4)]

/-- What holds throughout the body of the leaf. -/
structure Body (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = frameR s₀ :: s₀.wr
  esp : s.gpr .esp = E0 s₀ - 16
  ebx : s.gpr .ebx = s₀.gpr .ebx
  frame : Frame (W p stk4 s₀) (P0 s₀).mem s.mem

end Ctx

/-- The facts of the parameter sets `forsPk` and `xmssPk` are proven for
(SLH-DSA-SHAKE-128s, -128f and -256s, and SLH-DSA-SHA2-128s). -/
structure FP (p : Params) : Prop where
  n : p.n = 16 ∨ p.n = 32
  fam : FamOk p
  a1 : 1 ≤ p.a
  a : p.a ≤ 14
  k1 : 1 ≤ p.k
  k : p.k ≤ 35
  md : p.mdLen + 3 ≤ 64

theorem FP.n32 {p : Params} (h : FP p) : p.n ≤ 32 := by have := h.n; omega

section
variable (p : Params) (s₀ : State)

/-- `PK.seed` and the tree's 16 bytes, as lane 0 of `A` holds them. -/
def pkS : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0)) p.n
def a16S : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0 + p.n)) 16

end

theorem bytesAt_add (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp, ofNat_add']

theorem pkS_length (p : Params) (s₀ : State) : (pkS p s₀).length = p.n := bytesAt_length' _ _ _
theorem a16S_length (p : Params) (s₀ : State) : (a16S p s₀).length = 16 := bytesAt_length' _ _ _

/-- `Env` with the bytes of lane 0 of `A`. -/
theorem Base.envS {p : Params} {stk4 SL : Nat} {s₀ : State} (h : Base p stk4 SL s₀) :
    Env p s₀.mem (scrA s₀) (pkS p s₀) (a16S p s₀) := by
  obtain ⟨pk, a, he⟩ := h.env
  have e₁ : pkS p s₀ = pk := he.seedA 0 (by decide)
  have e₂ : a16S p s₀ = a := he.adrsA 0 (by decide)
  rw [e₁, e₂]; exact he

/-- A lane's message, `PK.seed`, the address (the tree's 16 bytes, then the
fields) and the rest, as the family's `th` of it. -/
theorem lane_th {p : Params} {m : Mem} {S : Addr} {pk a16 f16 M : List Byte} {o L : Nat}
    (hpk : bytesAt m (at' S o) p.n = pk) (ha : bytesAt m (at' S (o + p.n)) 16 = a16)
    (hf : bytesAt m (at' S (o + p.n + 16)) 16 = f16) (hM : bytesAt m (at' S (o + p.n + 32)) L = M) :
    bytesAt m (at' S o) (p.n + 32 + L) = pk ++ (a16 ++ f16) ++ M := by
  rw [show p.n + 32 + L = p.n + (16 + (16 + L)) by omega, bytesAt_add, bytesAt_add, bytesAt_add]
  simp only [at', ofNat_add'] at hpk ha hf hM ⊢
  rw [hpk, ha, show o + p.n + 16 = o + (p.n + 16) by omega] at *
  rw [hf, show o + (p.n + 16) + 16 = o + p.n + 32 by omega, hM]
  simp only [List.append_assoc]

theorem oN_eq : Layout.oN = 12640 := rfl
theorem oDigest_eq : Layout.oDigest = 30304 := rfl
theorem oDigits_eq : Layout.oDigits = 30368 := rfl
theorem oStream_eq : Layout.oStream = 30560 := rfl
theorem oFidx_eq : Layout.oFidx = 31328 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 32160 := rfl
theorem oRoots_eq : Layout.oRoots = 29280 := rfl
theorem oMsg_eq : Layout.oMsg = 30496 := rfl
theorem oKeccak_eq : Layout.oKeccak = 31648 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem oVars_eq : Layout.oVars = 2400 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem laneA_eq (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3808 + 2208 * k := rfl
theorem oFrame_eq (f : Nat) : Layout.oFrame f = 2400 + 128 * f := rfl
theorem oVar_eq (f i : Nat) : Layout.oVar f i = 2400 + 128 * f + 8 * i := rfl

/-- Offsets of `scratch`, unfolded, then `omega`. -/
macro "lo" : tactic => `(tactic| ((try simp only [oVar_eq, laneA_eq, laneB_eq, oFidx_eq, oDigits_eq, oMsg_eq,
  oKeccak_eq, oN_eq, oRoots_eq, oDigest_eq, strideA_eq, strideB_eq, oVars_eq, scratchLen, oFrame_eq]) <;> omega))

/-- The regions of `scratch` `changes` lists, apart from `[o, o + l)`. -/
theorem changes_disj {p : Params} (hn : p.n ≤ 32) (S : Addr) {o l : Nat} (hl : o + l ≤ 65536)
    (h₀ : 1600 ≤ o) (h₁ : o + l ≤ 2368 ∨ 3168 ≤ o)
    (hA : ∀ k < 4, o + l ≤ Layout.laneA k + p.n + 16 ∨ Layout.laneA k + Layout.strideA ≤ o)
    (hB : ∀ k < 4, o + l ≤ Layout.laneB k + p.n + 16 ∨ Layout.laneB k + Layout.strideB ≤ o)
    (h₂ : o + l ≤ Layout.oN ∨ Layout.oDigest ≤ o) (h₃ : o + l ≤ Layout.oDigits ∨ Layout.oStream ≤ o)
    (h₄ : o + l ≤ Layout.oFidx ∨ Layout.oSigTmp ≤ o) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rw [oN_eq, oDigest_eq] at h₂; rw [oDigits_eq, oStream_eq] at h₃; rw [oFidx_eq, oSigTmp_eq] at h₄
  simp only [laneA_eq, laneB_eq, strideA_eq, strideB_eq] at hA hB
  simp only [laneA_eq, laneB_eq, strideA_eq, strideB_eq, oN_eq, oDigits_eq, oFidx_eq, oRoots_eq, oMsg_eq,
    oKeccak_eq, nodeSlots_eq, oVars_eq, oFrame_eq] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Offset.disjoint_base S h₀ (by omega)
  · exact Offset.disjoint S (by omega) (by omega) (by omega)
  · exact Offset.disjoint S (by omega) (by omega) (by omega)
  · exact Offset.disjoint S (by omega) (by omega) (by omega)
  · have := hA k hk; exact Offset.disjoint S (by omega) (by omega) (by omega)
  · have := hB k hk; exact Offset.disjoint S (by omega) (by omega) (by omega)
  all_goals exact Offset.disjoint S (by omega) (by omega) (by omega)

/-- A region of `changes` is within `scratch`. -/
theorem changes_sub {p : Params} (hn : p.n ≤ 32) (S : Addr) :
    ∀ r ∈ changes p S, Region.Sub r ⟨S, scratchLen⟩ := by
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  simp only [laneA_eq, laneB_eq, strideA_eq, strideB_eq, oN_eq, oDigits_eq, oFidx_eq, oRoots_eq, oMsg_eq,
    oKeccak_eq, nodeSlots_eq, oVars_eq, oFrame_eq] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Region.sub_prefix (by simp only [scratchLen]; omega)
  all_goals exact Offset.sub_base S (by simp only [scratchLen]; omega)

namespace Base

variable {p : Params} {stk4 SL : Nat} {s₀ : State} (h : Base p stk4 SL s₀)
include h

theorem sp16 : 16 ≤ (E0 s₀).toNat := by have := h.R.sp; simp only [E0]; omega
theorem room : stk4 + 36 ≤ (E0 s₀).toNat := h.R.sp
theorem sp' : (E0 s₀).toNat + 12 ≤ 2 ^ 32 := by have := h.R.sp'; simp only [E0]; omega
theorem fit : (s₀.gpr .ebx).toNat + 65536 ≤ 2 ^ 32 := h.R.scr_fit

theorem hE : 16 ≤ (E0 s₀).toNat ∧ (E0 s₀).toNat + 4 ≤ 2 ^ 32 := ⟨h.sp16, by have := h.sp'; omega⟩

/-- The leaf's frame, the stack the body uses, within the stack the contract gives. -/
theorem frame_sub : Region.Sub (frameR s₀) (below (E0 s₀) (stk4 + 36)) :=
  below_sub (by omega) h.room

theorem stk_sub : Region.Sub (below (E0 s₀ - 16) (20 + stk4)) (below (E0 s₀) (stk4 + 36)) :=
  below_inner (by omega) h.room

theorem sig_mem : (⟨(arg s₀ 0).setWidth 64, SL⟩ : Region) ∈ s₀.rd := by
  rw [h.R.rd_eq]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem scr_mem : (⟨scrA s₀, scratchLen⟩ : Region) ∈ s₀.wr := by
  rw [h.R.wr_eq]; exact List.mem_cons_self ..

/-- The entry's memory and the body's, but the leaf's frame. -/
theorem P0_frame : Frame [frameR s₀] s₀.mem (P0 s₀).mem := by
  have := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide) (by
    rw [Proof.MlKem.X86.saveRegs_len]; exact h.sp16)
  rwa [Proof.MlKem.X86.saveRegs_len] at this

/-- A region apart from the leaf's frame, `changes` and the body's stack keeps
its bytes. -/
theorem keep {s : State} (hb : Body p stk4 s₀ s) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (hf : (frameR s₀).Disjoint ⟨a, l⟩) (hc : ∀ r ∈ changes p (scrA s₀), Region.Disjoint ⟨a, l⟩ r)
    (hs : (below (E0 s₀ - 16) (20 + stk4)).Disjoint ⟨a, l⟩) :
    bytesAt s.mem a l = bytesAt s₀.mem a l := by
  rw [bytesAt_frame hb.frame (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hc r hr
      · rw [List.mem_singleton] at hr; subst hr; exact hs.symm) hl,
    bytesAt_frame h.P0_frame (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hf.symm) hl]

/-- A region of `scratch` apart from `changes`. -/
theorem keepS {s : State} (hb : Body p stk4 s₀ s) {o l : Nat} (hl : o + l ≤ 65536)
    (hc : ∀ r ∈ changes p (scrA s₀), Region.Disjoint ⟨at' (scrA s₀) o, l⟩ r) :
    bytesAt s.mem (at' (scrA s₀) o) l = bytesAt s₀.mem (at' (scrA s₀) o) l := by
  have hsub : Region.Sub ⟨at' (scrA s₀) o, l⟩ ⟨scrA s₀, scratchLen⟩ := Offset.sub_base _ (by simp only [scratchLen]; omega)
  exact h.keep hb (by omega) ((h.R.stk_scr.sub_left h.frame_sub).sub_right hsub) hc
    ((h.R.stk_scr.sub_left h.stk_sub).sub_right hsub)

/-- The signature keeps its bytes. -/
theorem keepSig (hn : p.n ≤ 32) {s : State} (hb : Body p stk4 s₀ s) :
    bytesAt s.mem ((arg s₀ 0).setWidth 64) SL = bytesAt s₀.mem ((arg s₀ 0).setWidth 64) SL := by
  have hm : (⟨(arg s₀ 0).setWidth 64, SL⟩ : Region) ∈ [(⟨(arg s₀ 0).setWidth 64, SL⟩ : Region)] := List.mem_singleton_self _
  have hfit : ((arg s₀ 0).setWidth 64).toNat + SL ≤ 2 ^ 32 := h.R.rd_fit _ hm
  have hscr := h.R.rd_scr _ hm
  have hstk := h.R.stk_rd _ hm
  exact h.keep hb (by omega) (hstk.sub_left h.frame_sub) (fun r hr => hscr.sub_right (changes_sub hn _ r hr))
    (hstk.sub_left h.stk_sub)

/-- The arguments keep their words. -/
theorem keepArg (hn : p.n ≤ 32) {s : State} (hb : Body p stk4 s₀ s) {i : Nat} (hi : i < 2) :
    s.mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  have hfit : (E0 s₀).toNat + 4 + 4 * 2 ≤ 2 ^ 32 := h.R.sp'
  have hc := Proof.MlKem.X86.arg_contains (s₀ := s₀) hi hfit
  rw [hb.frame.readW hc (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact (h.R.args_scr).sub_right (changes_sub hn _ r hr)
      · rw [List.mem_singleton] at hr; subst hr
        exact (h.R.stk_args.sub_left h.stk_sub).symm) (by decide),
    h.P0_frame.readW hc (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact (h.R.stk_args.sub_left h.frame_sub).symm) (by decide)]
  rfl

omit h in
theorem P0_body : Body p stk4 s₀ (P0 s₀) :=
  ⟨by rw [pushed_rd], by rw [P0_wr], P0_esp s₀, by rw [pushed_gpr _ _ (by decide)], Frame.refl _ _⟩

omit h in
theorem byte_of_bytesAt {m m' : Mem} {a : Addr} {n : Nat} (e : bytesAt m' a n = bytesAt m a n) {i : Nat} (hi : i < n) :
    m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := by
  have := congrArg (fun l => l.getD i 0) e
  simp only [bytesAt_getD _ _ hi] at this
  exact this

/-- `Env` throughout the body. -/
theorem env_body (hn : p.n ≤ 32) {s : State} (hb : Body p stk4 s₀ s) {pk a16 : List Byte}
    (he : Env p s₀.mem (scrA s₀) pk a16) : Env p s.mem (scrA s₀) pk a16 := by
  have eA : ∀ k, Layout.laneA k = 3296 + 128 * k := laneA_eq
  have eB : ∀ k, Layout.laneB k = 3808 + 2208 * k := laneB_eq
  refine ⟨(famOf p).tab_congr he.rc fun q h₁ h₂ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · have e := h.keepS hb (o := 1600) (l := 768) (by decide) (changes_disj hn _ (by decide) (by decide)
      (by decide) (fun k hk => by rw [eA]; omega) (fun k hk => by rw [eB]; omega) (by decide) (by decide)
      (by decide))
    have := byte_of_bytesAt e (i := q - 1600) (by omega)
    rwa [at', ofNat_add', show 1600 + (q - 1600) = q by omega] at this
  · rw [h.keepS hb (by rw [eA]; omega) (changes_disj hn _ (by rw [eA]; omega) (by rw [eA]; omega)
      (by rw [eA]; omega) (fun k' _ => by rw [eA, eA, strideA_eq]; omega) (fun k' _ => by rw [eA, eB, strideB_eq]; omega)
      (by rw [eA, oN_eq]; omega) (by rw [eA, oDigits_eq]; omega) (by rw [eA, oFidx_eq]; omega))]
    exact he.seedA k hk
  · rw [h.keepS hb (by rw [eB]; omega) (changes_disj hn _ (by rw [eB]; omega) (by rw [eB]; omega)
      (by rw [eB]; omega) (fun k' _ => by rw [eB, eA, strideA_eq]; omega) (fun k' _ => by rw [eB, eB, strideB_eq]; omega)
      (by rw [eB, oN_eq]; omega) (by rw [eB, oDigits_eq]; omega) (by rw [eB, oFidx_eq]; omega))]
    exact he.seedB k hk
  · rw [h.keepS hb (by rw [eA]; omega) (changes_disj hn _ (by rw [eA]; omega) (by rw [eA]; omega)
      (by rw [eA]; omega) (fun k' _ => by rw [eA, eA, strideA_eq]; omega) (fun k' _ => by rw [eA, eB, strideB_eq]; omega)
      (by rw [eA, oN_eq]; omega) (by rw [eA, oDigits_eq]; omega) (by rw [eA, oFidx_eq]; omega))]
    exact he.adrsA k hk
  · rw [h.keepS hb (by rw [eB]; omega) (changes_disj hn _ (by rw [eB]; omega) (by rw [eB]; omega)
      (by rw [eB]; omega) (fun k' _ => by rw [eB, eA, strideA_eq]; omega) (fun k' _ => by rw [eB, eB, strideB_eq]; omega)
      (by rw [eB, oN_eq]; omega) (by rw [eB, oDigits_eq]; omega) (by rw [eB, oFidx_eq]; omega))]
    exact he.adrsB k hk

/-- A call of `thash4` can be made from the body. -/
theorem tc (hn : p.n ≤ 32) {s : State} (hb : Body p stk4 s₀ s) : TC (famOf p) stk4 s where
  scr := by rw [hb.wr, hb.ebx]; exact List.mem_cons_of_mem _ h.scr_mem
  fit := by rw [hb.ebx]; exact h.fit
  room := by
    rw [hb.esp, show E0 s₀ - 16 = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat h.sp16]; have := h.room; omega
  stk := by rw [hb.esp, hb.ebx]; exact h.R.stk_scr.sub_left h.stk_sub
  tab := by
    rw [hb.ebx]
    obtain ⟨pk, a, he⟩ := h.env
    exact ⟨pk, (h.env_body hn hb he).rc⟩

end Base

/-! ## Updates of the body -/

section
variable {p : Params} {stk4 : Nat} {s₀ s s' : State}

theorem Body.regs (hb : Body p stk4 s₀ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) : Body p stk4 s₀ s' :=
  ⟨hrd.trans hb.rd, hwr.trans hb.wr, hsp.trans hb.esp, hbx.trans hb.ebx, by rw [hm]; exact hb.frame⟩

theorem Body.write (hb : Body p stk4 s₀ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hrs : ∀ r ∈ rs, ∃ r' ∈ changes p (scrA s₀), Region.Sub r r') :
    Body p stk4 s₀ s' :=
  ⟨hrd.trans hb.rd, hwr.trans hb.wr, hsp.trans hb.esp, hbx.trans hb.ebx,
    hb.frame.trans (hf.sub fun r hr => by
      obtain ⟨r', h₁, h₂⟩ := hrs r hr
      exact ⟨r', List.mem_append_left _ h₁, h₂⟩)⟩

end

/-! ## The regions of `changes` -/

section
variable {p : Params} (S : Addr)

theorem mem_ch_vars : (⟨at' S Layout.oVars, 384⟩ : Region) ∈ changes p S := by simp [changes]
theorem mem_ch_f45 : (⟨at' S (Layout.oFrame 4), 256⟩ : Region) ∈ changes p S := by simp [changes]
theorem mem_ch_digits : (⟨at' S Layout.oDigits, 128⟩ : Region) ∈ changes p S := by simp [changes]
theorem mem_ch_msg : (⟨at' S Layout.oMsg, 64⟩ : Region) ∈ changes p S := by simp [changes]
theorem mem_ch_fidx : (⟨at' S Layout.oFidx, 320⟩ : Region) ∈ changes p S := by simp [changes]
theorem mem_ch_laneA {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self ..⟩))
theorem mem_ch_laneB {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
    List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))

/-- `[o, o + l)` within the variables. -/
theorem sub_vars {o l : Nat} (h₁ : Layout.oVars ≤ o) (h₂ : o + l ≤ Layout.oVars + 384) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_vars S, Offset.sub S h₁ h₂⟩

/-- `[o, o + l)` within frames 4 and 5. -/
theorem sub_f45 {o l : Nat} (h₁ : Layout.oFrame 4 ≤ o) (h₂ : o + l ≤ Layout.oFrame 4 + 256) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_f45 S, Offset.sub S h₁ h₂⟩

theorem sub_laneA {k o l : Nat} (hk : k < 4) (h₁ : Layout.laneA k + p.n + 16 ≤ o)
    (h₂ : o + l ≤ Layout.laneA k + p.n + 16 + (Layout.strideA - p.n - 16)) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_laneA S hk, Offset.sub S h₁ h₂⟩

theorem sub_laneB {k o l : Nat} (hk : k < 4) (h₁ : Layout.laneB k + p.n + 16 ≤ o)
    (h₂ : o + l ≤ Layout.laneB k + p.n + 16 + (Layout.strideB - p.n - 16)) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_laneB S hk, Offset.sub S h₁ h₂⟩

theorem sub_msg {o l : Nat} (h₁ : Layout.oMsg ≤ o) (h₂ : o + l ≤ Layout.oMsg + 64) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_msg S, Offset.sub S h₁ h₂⟩

theorem sub_fidx {o l : Nat} (h₁ : Layout.oFidx ≤ o) (h₂ : o + l ≤ Layout.oFidx + 320) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_fidx S, Offset.sub S h₁ h₂⟩

theorem sub_digits {o l : Nat} (h₁ : Layout.oDigits ≤ o) (h₂ : o + l ≤ Layout.oDigits + 128) :
    ∃ r' ∈ changes p S, Region.Sub ⟨at' S o, l⟩ r' := ⟨_, mem_ch_digits S, Offset.sub S h₁ h₂⟩

end

/-! ## After a call of `thash4` -/

/-- What a call on the lanes `A` or `B` changes is within what the body may. -/
theorem thash_sub {p : Params} (hn : p.n ≤ 32) {stk4 : Nat} {s₀ : State} {o stride : Nat}
    (hl : (o = Layout.oA ∧ stride = Layout.strideA) ∨ (o = Layout.oB ∧ stride = Layout.strideB)) :
    ∀ r ∈ thashChanges (s₀.gpr .ebx) p.n o stride stk4 (E0 s₀ - 16), ∃ r' ∈ W p stk4 s₀, Region.Sub r r' := by
  intro r hr
  simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  have hS : sAt (s₀.gpr .ebx) = at' (scrA s₀) := rfl
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨r', h₁, h₂⟩ := sub_laneA (p := p) (scrA s₀) (k := k) (o := Layout.oA + k * Layout.strideA + p.n + 32)
        (l := p.n) hk (by rw [laneA_eq, show Layout.oA = 3296 from rfl, strideA_eq]; omega)
        (by rw [laneA_eq, show Layout.oA = 3296 from rfl, strideA_eq]; omega)
      exact ⟨r', List.mem_append_left _ h₁, by rw [hS]; exact h₂⟩
    · obtain ⟨r', h₁, h₂⟩ := sub_laneB (p := p) (scrA s₀) (k := k) (o := Layout.oB + k * Layout.strideB + p.n + 32)
        (l := p.n) hk (by rw [laneB_eq, show Layout.oB = 3808 from rfl, strideB_eq]; omega)
        (by rw [laneB_eq, show Layout.oB = 3808 from rfl, strideB_eq]; omega)
      exact ⟨r', List.mem_append_left _ h₁, by rw [hS]; exact h₂⟩
  · exact ⟨⟨scrA s₀, 1600⟩, List.mem_append_left _ (by simp [changes]), Offset.sub_base _ (by decide)⟩
  · exact ⟨⟨at' (scrA s₀) 2368, 32⟩, List.mem_append_left _ (by simp [changes]), fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oKeccak, 512⟩, List.mem_append_left _ (by simp [changes]), fun _ h => h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩

/-- The body after a call of `thash4` on the lanes `A` or `B`. -/
theorem Body.thash {p : Params} (hn : p.n ≤ 32) {stk4 : Nat} {s₀ s s' : State} (hb : Body p stk4 s₀ s)
    {F : Thash4Fam} {o stride len count : Nat}
    (hl : (o = Layout.oA ∧ stride = Layout.strideA) ∨ (o = Layout.oB ∧ stride = Layout.strideB))
    (ht : TPost F p.n o stride len stk4 s s' count) : Body p stk4 s₀ s' := by
  have fr := ht.frame
  rw [hb.ebx, hb.esp] at fr
  exact ⟨ht.rd.trans hb.rd, ht.wr.trans hb.wr,
    (ht.cs .esp (by simp [calleeSaved])).trans hb.esp, (ht.cs .ebx (by simp [calleeSaved])).trans hb.ebx,
    hb.frame.trans (fr.sub (thash_sub hn hl))⟩

/-! ## Accesses -/

section
variable {p : Params} {stk4 SL : Nat} {s₀ s : State} (h : Base p stk4 SL s₀) (hb : Body p stk4 s₀ s)
include h hb

theorem inS {o l : Nat} (hl : o + l ≤ 65536) : InRegions s.wr (at' (scrA s₀) o) l :=
  ⟨_, by rw [hb.wr]; exact List.mem_cons_of_mem _ h.scr_mem, Offset.contains_base _ (by simp only [scratchLen]; omega)
    (by omega)⟩

theorem inS' {o l : Nat} (hl : o + l ≤ 65536) : InRegions (s.rd ++ s.wr) (at' (scrA s₀) o) l := by
  obtain ⟨r, hr, hc⟩ := inS h hb hl
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem inSig {o l : Nat} (hl : o + l ≤ SL) :
    InRegions (s.rd ++ s.wr) ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 o) l := by
  have hm : (⟨(arg s₀ 0).setWidth 64, SL⟩ : Region) ∈ [(⟨(arg s₀ 0).setWidth 64, SL⟩ : Region)] := List.mem_singleton_self _
  have hfit : ((arg s₀ 0).setWidth 64).toNat + SL ≤ 2 ^ 32 := h.R.rd_fit _ hm
  exact ⟨_, List.mem_append_left _ (by rw [hb.rd]; exact h.sig_mem), Offset.contains_base _ hl (by omega)⟩

theorem inArg {i : Nat} (hi : i < 2) : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := by
  rw [hb.rd, hb.wr]
  have := Proof.MlKem.X86.P0_argIn (s₀ := s₀) hi h.R.sp' (by rw [h.R.rd_eq]; exact List.mem_append_left _ (List.mem_cons_self ..))
  rwa [pushed_rd, P0_wr] at this

theorem addr_ebx {o : Nat} (ho : o < 65536) : addr (s.gpr .ebx) o = at' (scrA s₀) o := by
  rw [hb.ebx, addr_eq (by have := h.fit; omega)]

omit hb in
theorem addr_scr {B : BitVec 32} {x o : Nat} (hB : B = s₀.gpr .ebx + BitVec.ofNat 32 x) (ho : x + o < 65536) :
    addr B o = at' (scrA s₀) (x + o) := by
  rw [hB, Proof.MlKem.X86.addr_add (by have := h.fit; omega)]

omit h in
theorem addr_arg {i : Nat} : addr (s.gpr .esp) (20 + 4 * i) = argAddr s₀ i := by
  rw [hb.esp, ← P0_esp]; exact Proof.MlKem.X86.P0_argAddr s₀ i

omit hb in
theorem addr_sig {B : BitVec 32} {x o : Nat} (hB : B = arg s₀ 0 + BitVec.ofNat 32 x) (ho : x + o < SL) :
    addr B o = (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (x + o) := by
  have hm : (⟨(arg s₀ 0).setWidth 64, SL⟩ : Region) ∈ [(⟨(arg s₀ 0).setWidth 64, SL⟩ : Region)] := List.mem_singleton_self _
  have hfit : ((arg s₀ 0).setWidth 64).toNat + SL ≤ 2 ^ 32 := h.R.rd_fit _ hm
  rw [Proof.MlKem.X86.toNat_setWidth64] at hfit
  rw [hB, Proof.MlKem.X86.addr_add (by omega)]

end

/-! ## Bytes of `scratch` two memories agree on -/

/-- `m'` and `m` agree on the bytes of `scratch` at `S` whose offsets `P` holds of. -/
def SAgree (S : Addr) (m m' : Mem) (P : Nat → Prop) : Prop := ∀ x, P x → m' (at' S x) = m (at' S x)

namespace SAgree

variable {S : Addr} {m m' m'' : Mem} {P Q : Nat → Prop}

theorem trans (h₁ : SAgree S m m' P) (h₂ : SAgree S m' m'' Q) : SAgree S m m'' fun x => P x ∧ Q x :=
  fun x ⟨hp, hq⟩ => (h₂ x hq).trans (h₁ x hp)

theorem mono (h : SAgree S m m' P) (hq : ∀ x, Q x → P x) : SAgree S m m' Q := fun x hx => h x (hq x hx)

theorem bytes (h : SAgree S m m' P) {o l : Nat} (hp : ∀ i < l, P (o + i)) :
    bytesAt m' (at' S o) l = bytesAt m (at' S o) l :=
  bytesAt_ext fun i hi => by rw [at', ofNat_add']; exact h _ (hp i hi)

theorem word (h : SAgree S m m' P) {o : Nat} (hp : ∀ i < 4, P (o + i)) :
    m'.readW (at' S o) 32 = m.readW (at' S o) 32 :=
  (Mem.readW_congr fun i hi => by rw [at', ofNat_add']; exact (h _ (hp i hi)).symm).symm

theorem refl (S : Addr) (m : Mem) (P : Nat → Prop) : SAgree S m m P := fun _ _ => rfl

end SAgree

/-- The bytes a frame of one region of `scratch` does not meet. -/
theorem agree_frame1 {S : Addr} {m m' : Mem} {o l : Nat} (hf : Frame [⟨at' S o, l⟩] m m') (hl : o + l ≤ 2 ^ 32) :
    SAgree S m m' fun x => x < 2 ^ 32 ∧ (x + 1 ≤ o ∨ o + l ≤ x) := fun x ⟨hx, ho⟩ =>
  hf _ fun r hr hc => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint S (n := 1) ho (by omega) (by omega) _ (Region.contains_self _ _) hc

/-- The bytes a frame of two regions of `scratch` does not meet. -/
theorem agree_frame2 {S : Addr} {m m' : Mem} {o l o' l' : Nat} (hf : Frame [⟨at' S o, l⟩, ⟨at' S o', l'⟩] m m')
    (hl : o + l ≤ 2 ^ 32) (hl' : o' + l' ≤ 2 ^ 32) :
    SAgree S m m' fun x => x < 2 ^ 32 ∧ (x + 1 ≤ o ∨ o + l ≤ x) ∧ (x + 1 ≤ o' ∨ o' + l' ≤ x) :=
  fun x ⟨hx, ho, ho'⟩ => hf _ fun r hr hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint S (n := 1) ho (by omega) (by omega) _ (Region.contains_self _ _) hc
    · exact Offset.disjoint S (n := 1) ho' (by omega) (by omega) _ (Region.contains_self _ _) hc

/-- The bytes of `scratch` a call of `thash4` on the lanes at `o`, `stride`
apart, keeps. -/
def ThashKeeps (n o stride : Nat) (x : Nat) : Prop :=
  x < 65536 ∧ 1600 ≤ x ∧ (x < 2368 ∨ 2400 ≤ x) ∧ (x < Layout.oKeccak ∨ Layout.oKeccak + 512 ≤ x) ∧
    ∀ k < 4, x < o + k * stride + n + 32 ∨ o + k * stride + n + 32 + n ≤ x

theorem agree_thash {F : Thash4Fam} {n o stride len stack count : Nat} {s s' : State}
    (ht : TPost F n o stride len stack s s' count)
    (hc : TC F stack s) (ho : o + 4 * stride ≤ 65536) (hn : n + 32 + n ≤ stride) :
    SAgree (scrA s) s.mem s'.mem (ThashKeeps n o stride) := fun x ⟨hx, h₁, h₂, h₃, h₄⟩ =>
  ht.frame _ fun r hr hcont => by
    have hS : (s.gpr .ebx).toNat + scratchLen ≤ 2 ^ 32 := hc.fit
    simp only [scratchLen] at hS
    have hc1 : (⟨at' (scrA s) x, 1⟩ : Region).Contains (at' (scrA s) x) 1 := Region.contains_self _ _
    simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
    · have := h₄ k hk
      have hks : k * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega)
      exact Offset.disjoint (scrA s) (by omega) (by omega) (by omega) _ hc1 hcont
    · exact Offset.disjoint (scrA s) (n := 1) (by omega) (by omega) (by omega) _ hc1 hcont
    · exact Offset.disjoint (scrA s) (n := 1) (by simp only [workLen]; omega) (by omega)
        (by simp only [workLen]; omega) _ hc1 hcont
    · exact Offset.disjoint (scrA s) (n := 1) (by rw [oKeccak_eq] at h₃ ⊢; omega) (by omega)
        (by rw [oKeccak_eq]; omega) _ hc1 hcont
    · exact (hc.stk.sub_right (Offset.sub_base _ (by simp only [scratchLen]; omega))) _ hcont hc1

/-! ## The postcondition, from the leaf's -/

/-- `Env` through a frame of regions apart from `scratch`. -/
theorem Env.frame_out {p : Params} (hn : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a16 : List Byte} (he : Env p m S pk a16)
    {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨S, scratchLen⟩ r) : Env p m' S pk a16 := by
  have hs : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ rs, Region.Disjoint ⟨S + BitVec.ofNat 64 o, l⟩ r := fun hol r hr =>
    (hd r hr).sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
  refine ⟨(famOf p).tab_frame he.rc hf fun q h₁ h₂ r hr => hs (by omega) r hr, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · rw [bytesAt_frame hf (hs (by lo)) (by omega)]; exact he.seedA k hk
  · rw [bytesAt_frame hf (hs (by lo)) (by omega)]; exact he.seedB k hk
  · rw [bytesAt_frame hf (hs (by lo)) (by omega)]; exact he.adrsA k hk
  · rw [bytesAt_frame hf (hs (by lo)) (by omega)]; exact he.adrsB k hk

/-- What the contracts' postconditions ask, from the leaf's, whose body ends
with `V` at `oMsg`. -/
theorem Base.post {p : Params} {stk4 SL : Nat} {s₀ s' : State} (h : Base p stk4 SL s₀) (hn : p.n ≤ 32) {V : List Byte}
    (hl : Proof.MlKem.X86.LeafPost (fun s => Body p stk4 s₀ s ∧ bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n = V) s₀ s') :
    abiPreserved s₀ s' ∧ (∀ pk a16, Env p s₀.mem (scrA s₀) pk a16 → Env p s'.mem (scrA s₀) pk a16) ∧
      bytesAt s'.mem (at' (scrA s₀) Layout.oMsg) p.n = V ∧
      Frame (changes p (scrA s₀) ++ [below (s₀.gpr .esp) (stk4 + 36)]) s₀.mem s'.mem := by
  obtain ⟨habi, _, _, s, ⟨hb, hv⟩, fr, _⟩ := hl
  have hfs : ∀ r ∈ [frameR s₀], Region.Disjoint ⟨scrA s₀, scratchLen⟩ r := fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact (h.R.stk_scr.sub_left h.frame_sub).symm
  refine ⟨habi, fun pk a16 he => Env.frame_out hn (h.env_body hn hb he) fr hfs, ?_, ?_⟩
  · rw [bytesAt_frame fr (fun r hr => (hfs r hr).sub_left (Offset.sub_base _ (by lo))) (by omega)]; exact hv
  · have hsub : ∀ r ∈ [frameR s₀], ∃ r' ∈ changes p (scrA s₀) ++ [below (s₀.gpr .esp) (stk4 + 36)], Region.Sub r r' :=
      fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h.frame_sub⟩
    refine (h.P0_frame.sub hsub).trans ((hb.frame.sub fun r hr => ?_).trans (fr.sub hsub))
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h.stk_sub⟩

/-- The leaf's frame, its body's regions. -/
theorem Base.leafW {p : Params} {stk4 SL : Nat} {s₀ : State} (h : Base p stk4 SL s₀) (hn : p.n ≤ 32) :
    ∀ r ∈ W p stk4 s₀, (frameR s₀).Disjoint r ∧ (Proof.MlKem.X86.retR s₀).Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨(h.R.stk_scr.sub_left h.frame_sub).sub_right (changes_sub hn _ r hr),
      h.R.ret_scr.sub_right (changes_sub hn _ r hr)⟩
  · rw [List.mem_singleton] at hr; subst hr
    have h16 := h.sp16; have hr := h.room
    have e₁ : ((E0 s₀ - 16 - BitVec.ofNat 32 (20 + stk4)).setWidth 64).toNat = (E0 s₀).toNat - 16 - (20 + stk4) := by
      rw [Proof.MlKem.X86.toNat_setWidth64, sub_toNat (by
        rw [show E0 s₀ - 16 = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat h16]; omega),
        show E0 s₀ - 16 = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat h16]
    have e₂ : ((E0 s₀ - BitVec.ofNat 32 16).setWidth 64).toNat = (E0 s₀).toNat - 16 := by
      rw [Proof.MlKem.X86.toNat_setWidth64, sub_toNat h16]
    have hE := h.sp'
    refine ⟨(Offset.disjoint_of_le (r₁ := below (E0 s₀ - 16) (20 + stk4)) (r₂ := frameR s₀)
      (by dsimp only; rw [e₁, e₂]; omega) (by dsimp only; rw [e₂]; omega)).symm,
      (Offset.disjoint_of_le (r₁ := below (E0 s₀ - 16) (20 + stk4)) (r₂ := Proof.MlKem.X86.retR s₀)
      (by dsimp only; rw [e₁, Proof.MlKem.X86.toNat_setWidth64]; omega)
      (by dsimp only; rw [Proof.MlKem.X86.toNat_setWidth64]; omega)).symm⟩

/-! ## A state that meets the preconditions -/

/-- The stack pointer at `0x8000`, `scratch` at `0x100000`, memory zero but
for the table of `thash4`, so that the signature is at 0 and the second
argument 0. -/
def vsat (SL : Nat) : State where
  gpr r := match r with
    | .esp => 0x8000 | .ebx => 0x100000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := withTab 0x100000 fun _ => 0
  rd := [⟨0x8004, 8⟩, ⟨0, SL⟩]
  wr := [⟨0x100000, 65536⟩, ⟨0x100000, 0⟩]

theorem empty_disj (a : Addr) (R : Region) : Region.Disjoint ⟨a, 0⟩ R := fun x h _ => by
  simp only [Region.Contains] at h; omega

theorem vsat_argAddr0 (SL : Nat) : argAddr (vsat SL) 0 = 0x8004 := by
  show ((0x8000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64 = 0x8004; decide
theorem vsat_argAddr1 (SL : Nat) : argAddr (vsat SL) 1 = 0x8008 := by
  show ((0x8000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 1)).setWidth 64 = 0x8008; decide
theorem vsat_arg0 (SL : Nat) : arg (vsat SL) 0 = 0 := by
  rw [arg, vsat_argAddr0]; show Mem.readW (withTab 0x100000 fun _ => (0 : Byte)) 0x8004 32 = 0; decide
theorem vsat_arg1 (SL : Nat) : arg (vsat SL) 1 = 0 := by
  rw [arg, vsat_argAddr1]; show Mem.readW (withTab 0x100000 fun _ => (0 : Byte)) 0x8008 32 = 0; decide
theorem vsat_scrA (SL : Nat) : scrA (vsat SL) = 0x100000 := by
  show (0x100000 : BitVec 32).setWidth 64 = 0x100000; decide

theorem vsat_regions {stk4 SL : Nat} (hs : stk4 ≤ 4096) (hSL : SL ≤ 16800) :
    Regions 2 (stk4 + 36) (vsat SL) [⟨(arg (vsat SL) 0).setWidth 64, SL⟩] ⟨scrA (vsat SL), 0⟩ := by
  have a0 := vsat_argAddr0 SL
  have eS := vsat_scrA SL
  have e0 : (arg (vsat SL) 0).setWidth 64 = 0 := by rw [vsat_arg0]; rfl
  have esp : (vsat SL).gpr .esp = 0x8000 := rfl
  have eb : ((0x8000 : BitVec 32) - BitVec.ofNat 32 (stk4 + 36)).setWidth 64 =
      BitVec.ofNat 64 (0x8000 - (stk4 + 36)) := by
    apply BitVec.eq_of_toNat_eq
    rw [Proof.MlKem.X86.toNat_setWidth64, sub_toNat (by rw [show (0x8000 : BitVec 32).toNat = 0x8000 from rfl]; omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hstk : below ((vsat SL).gpr .esp) (stk4 + 36) = ⟨BitVec.ofNat 64 (0x8000 - (stk4 + 36)), stk4 + 36⟩ := by
    simp only [below, esp, eb]
  have tn : ∀ x : Nat, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have dl : ∀ {a b l k : Nat}, a < 2 ^ 32 → b < 2 ^ 32 → a + l ≤ b → b + k ≤ 2 ^ 32 →
      Region.Disjoint ⟨BitVec.ofNat 64 a, l⟩ ⟨BitVec.ofNat 64 b, k⟩ := fun ha hb h₁ h₂ =>
    Offset.disjoint_of_le (by dsimp only; rw [tn _ (by omega), tn _ (by omega)]; omega)
      (by dsimp only; rw [tn _ (by omega)]; omega)
  have hscr : scrR (vsat SL) = ⟨BitVec.ofNat 64 0x100000, 65536⟩ := by
    show (⟨scrA (vsat SL), scratchLen⟩ : Region) = _; rw [eS]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, empty_disj _ _, ?_, ?_, ?_, (empty_disj _ _).symm, ?_, (empty_disj _ _).symm,
    ?_, ?_, (empty_disj _ _).symm, ?_, ?_⟩
  · show [_, _] = [(⟨argAddr (vsat SL) 0, 4 * 2⟩ : Region), (⟨(arg (vsat SL) 0).setWidth 64, SL⟩ : Region)]
    rw [a0, e0]
  · show [_, _] = [(⟨scrA (vsat SL), scratchLen⟩ : Region), (⟨scrA (vsat SL), 0⟩ : Region)]; rw [eS]; rfl
  · show stk4 + 36 ≤ (0x8000 : BitVec 32).toNat; rw [show (0x8000 : BitVec 32).toNat = 0x8000 from rfl]; omega
  · show (0x8000 : BitVec 32).toNat + 4 + 4 * 2 ≤ 2 ^ 32; decide
  · show (0x100000 : BitVec 32).toNat + scratchLen ≤ 2 ^ 32; decide
  · rw [eS]; decide
  · intro r hr; rw [List.mem_singleton] at hr; subst hr; rw [e0]; show (0 : Addr).toNat + SL ≤ _
    rw [show (0 : Addr).toNat = 0 from rfl]; omega
  · intro r hr; rw [List.mem_singleton] at hr; subst hr; rw [e0, hscr]
    exact dl (a := 0) (b := 0x100000) (by decide) (by decide) (by omega) (by decide)
  · show Region.Disjoint (⟨argAddr (vsat SL) 0, 4 * 2⟩ : Region) _; rw [a0, hscr]
    exact dl (a := 0x8004) (b := 0x100000) (by decide) (by decide) (by decide) (by decide)
  · show Region.Disjoint (⟨((vsat SL).gpr .esp).setWidth 64, 4⟩ : Region) _; rw [esp, hscr]
    exact dl (a := 0x8000) (b := 0x100000) (by decide) (by decide) (by decide) (by decide)
  · intro r hr; rw [List.mem_singleton] at hr; subst hr
    show Region.Disjoint (⟨((vsat SL).gpr .esp).setWidth 64, 4⟩ : Region) _; rw [esp, e0]
    exact (dl (a := 0) (b := 0x8000) (by decide) (by decide) (by omega) (by decide)).symm
  · rw [hstk, hscr]; exact dl (by omega) (by decide) (by omega) (by decide)
  · intro r hr; rw [List.mem_singleton] at hr; subst hr; rw [hstk, e0]
    exact (dl (a := 0) (by decide) (by omega) (by omega) (by omega)).symm
  · rw [hstk, show (argsR (vsat SL) 2) = ⟨argAddr (vsat SL) 0, 4 * 2⟩ from rfl, a0]
    exact dl (b := 0x8004) (by omega) (by decide) (by omega) (by decide)

theorem vsat_env {p : Params} (hf : Proof.SlhDsa.Fam7 p) (hn : p.n ≤ 32) (SL : Nat) :
    Env p (vsat SL).mem (scrA (vsat SL)) (bytesAt (fun _ => 0) 0 p.n) (bytesAt (fun _ => 0) 0 16) := by
  rw [vsat_scrA, show (vsat SL).mem = withTab 0x100000 fun _ => 0 from rfl,
    show bytesAt (fun _ => (0 : Byte)) 0 p.n = List.replicate p.n 0 by
      simp only [bytesAt]; rw [List.map_const', List.length_range]]
  refine ⟨withTab_tab hf _ _, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [bytesAt_withTab _ _ (.inr (by rw [laneA_eq]; omega)) (by rw [laneA_eq]; omega)]
    simp only [bytesAt]; rw [List.map_const', List.length_range]
  · rw [bytesAt_withTab _ _ (.inr (by rw [laneB_eq]; omega)) (by rw [laneB_eq]; omega)]
    simp only [bytesAt]; rw [List.map_const', List.length_range]
  · exact (bytesAt_withTab _ _ (.inr (by rw [laneA_eq]; omega)) (by rw [laneA_eq]; omega)).trans rfl
  · exact (bytesAt_withTab _ _ (.inr (by rw [laneB_eq]; omega)) (by rw [laneB_eq]; omega)).trans rfl

/-! ## A counter in the variables -/

/-- `eax ← [ebx + o] + d`, stored back, compared with `N`. -/
theorem counter_ok {p : Params} {stk4 SL : Nat} {s₀ s : State} (h : Base p stk4 SL s₀) (hb : Body p stk4 s₀ s)
    {o c d N : Nat} (ho₁ : Layout.oVars ≤ o) (ho₂ : o + 4 ≤ Layout.oVars + 384)
    (hv : s.mem.readW (at' (scrA s₀) o) 32 = BitVec.ofNat 32 c) (hc : c + d < 2 ^ 32) (hN : N < 2 ^ 32) :
    WP isa (.block [.mov .eax (.mem ⟨.ebx, o⟩), .alu .add .eax (.imm (BitVec.ofNat 32 d)), .store ⟨.ebx, o⟩ .eax,
        .alu .cmp .eax (.imm (BitVec.ofNat 32 N))]) s (fun s' => Body p stk4 s₀ s' ∧
      s'.mem.readW (at' (scrA s₀) o) 32 = BitVec.ofNat 32 (c + d) ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧ (x + 1 ≤ o ∨ o + 4 ≤ x)) ∧
      s'.zf = some (decide (c + d = N)) ∧ s'.cf = some (decide (c + d < N))) := by
  rw [oVars_eq] at ho₁ ho₂
  refine wp_ldm rfl (by rw [addr_ebx h hb (by omega)]; exact inS' h hb (by omega)) fun s₁ u₁ => wp_addi fun s₂ u₂ => ?_
  have e₂ : s₂.gpr .eax = BitVec.ofNat 32 (c + d) := by
    rw [u₂.gpr, u₁.gpr, addr_ebx h hb (by omega), hv, BitVec.ofNat_add_ofNat]
  have b₂ : Body p stk4 s₀ s₂ := hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.mem, u₁.mem])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
  refine wp_stm rfl (by rw [addr_ebx h b₂ (by omega)]; exact inS h b₂ (by omega)) fun s₃ u₃ => wp_cmpi fun s₄ u₄ c₄ z₄ =>
    WP.block_nil ?_
  rw [addr_ebx h b₂ (by omega), e₂] at u₃
  have fr : Frame [⟨at' (scrA s₀) o, 4⟩] s.mem s₄.mem := by
    rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _
  refine ⟨hb.write (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
      (by rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]) fr fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by rw [oVars_eq]; omega) (by rw [oVars_eq]; omega),
    by rw [u₄.mem, u₃.mem, Mem.readW_writeW_self32], agree_frame1 fr (by omega), ?_, ?_⟩
  · rw [z₄, u₃.gpr, e₂, sub_beq (by omega) hN]
  · rw [c₄, u₃.gpr, e₂, toNat_ofNat_lt hc, toNat_ofNat_lt hN]

/-! ## A call of `thash4`, as a piece of the body -/

/-- What the code needs of the `thash4` it calls (or of the `thash1`, with
`count` 1). -/
structure T4 (p : Params) (stk4 : Nat) (t4 : Prog isa) (count : Nat := 4) : Prop where
  v : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4 count)
  sp : NoSp t4
  su : stackUse t4 ≤ stk4

theorem geoF {p : Params} (hp : FP p) : Geo (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) := by
  have := hp.n
  exact ⟨by decide, by decide, by rw [strideA_eq]; omega, by omega, by omega, by rw [strideA_eq]; omega,
    by rw [show 2 * p.n + 32 = 2 * p.n + 32 from rfl]; exact hp.fam.lenF⟩

theorem geoH {p : Params} (hp : FP p) : Geo (famOf p) p.n Layout.oA Layout.strideA (3 * p.n + 32) := by
  have := hp.n
  exact ⟨by decide, by decide, by rw [strideA_eq]; omega, by omega, by omega, by rw [strideA_eq]; omega,
    hp.fam.lenH⟩


/-- A call of `thash4` on the lanes at `o` (those of `A` or `B`): from the
body with memory `M`, to the body with each lane's output the family's `th`
of its message, and the bytes the call keeps as they were. -/
theorem thash_piece {p : Params} {stk4 SL : Nat} {Pre : State → Prop} {Pub : State → State → Prop}
    {name : String} {t4 : Prog isa} {count : Nat} (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4 count))
    (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4) (hn : p.n ≤ 32) {o stride len : Nat}
    (hl : (o = Layout.oA ∧ stride = Layout.strideA) ∨ (o = Layout.oB ∧ stride = Layout.strideB))
    (hg : Geo (famOf p) p.n o stride len)
    (hB : ∀ s₀, Pre s₀ → Base p stk4 SL s₀)
    (hP : ∀ s₀ s₀', Pre s₀ → Pre s₀' → Pub s₀ s₀' → s₀.gpr .ebx = s₀'.gpr .ebx ∧ s₀.gpr .esp = s₀'.gpr .esp)
    (M : State → Mem → Prop) (hcount : count ≤ 4 := by decide) :
    Piece Pre Pub (fun s₀ s => Body p stk4 s₀ s ∧ M s₀ s.mem)
      (fun s₀ s' => Body p stk4 s₀ s' ∧ ∃ m, M s₀ m ∧ Env p m (scrA s₀) (pkS p s₀) (a16S p s₀) ∧
        SAgree (scrA s₀) m s'.mem (ThashKeeps p.n o stride) ∧
        ∀ k < count, bytesAt s'.mem (at' (scrA s₀) (o + k * stride + p.n + 32)) p.n =
          (famOf p).th (pkS p s₀) (bytesAt m (at' (scrA s₀) (o + k * stride)) len) p.n)
      (Impl.SlhDsa.X86.thashCall name t4 o stride len) := by
  refine (thashCall_piece hv hsp hsu hg (fun s₀ => s₀.gpr .ebx) (fun s₀ => E0 s₀ - 16)
    (fun s₀ s h₀ ⟨hb, _⟩ => ⟨(hB s₀ h₀).tc hn hb, hb.ebx, hb.esp⟩)
    (fun s₀ s₀' h₀ h₀' hp => ⟨(hP _ _ h₀ h₀' hp).1, by simp only [E0, (hP _ _ h₀ h₀' hp).2]⟩) hcount).mono
    (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, ⟨hb, hm⟩, ht⟩ => ?_
  have h := hB s₀ h₀
  have hc := h.tc hn hb
  have hS : scrA s = scrA s₀ := by simp only [scrA, hb.ebx]
  have hst : o + 4 * stride ≤ 65536 := by have := hg.hi; rw [oKeccak_eq] at this; omega
  refine ⟨hb.thash hn hl ht, s.mem, hm, h.env_body hn hb h.envS, by rw [← hS]; exact agree_thash ht hc hst hg.out,
    fun k hk => ?_⟩
  have := ht.out (pkS p s₀) (by rw [hb.ebx]; exact (h.env_body hn hb h.envS).rc) k hk
  simp only [sAt, hb.ebx] at this
  exact this

/-- A lane of `A` or `B`, `PK.seed`, the address (the tree's bytes and the
fields) and the message. -/
theorem lane_msg {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte} (he : Env p m S pk a16) {o stride k : Nat}
    (hl : (o = Layout.oA ∧ stride = Layout.strideA) ∨ (o = Layout.oB ∧ stride = Layout.strideB)) (hk : k < 4)
    {f16 M : List Byte} {L : Nat}
    (hf : bytesAt m (at' S (o + k * stride + p.n + 16)) 16 = f16)
    (hM : bytesAt m (at' S (o + k * stride + p.n + 32)) L = M) :
    bytesAt m (at' S (o + k * stride)) (p.n + 32 + L) = pk ++ (a16 ++ f16) ++ M := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : Layout.oA + k * Layout.strideA = Layout.laneA k := by
      rw [laneA_eq, strideA_eq, show Layout.oA = 3296 from rfl]; omega
    rw [e] at hf hM ⊢
    exact lane_th (he.seedA k hk) (he.adrsA k hk) hf hM
  · have e : Layout.oB + k * Layout.strideB = Layout.laneB k := by
      rw [laneB_eq, strideB_eq, show Layout.oB = 3808 from rfl]; omega
    rw [e] at hf hM ⊢
    exact lane_th (he.seedB k hk) (he.adrsB k hk) hf hM

theorem laneA_oA (k : Nat) : Layout.laneA k = Layout.oA + k * Layout.strideA := by
  rw [laneA_eq, strideA_eq, show Layout.oA = 3296 from rfl]; omega

theorem laneB_oB (k : Nat) : Layout.laneB k = Layout.oB + k * Layout.strideB := by
  rw [laneB_eq, strideB_eq, show Layout.oB = 3808 from rfl]; omega

/-- The first two fields of four. -/
theorem fields8 {m : Mem} {a : Addr} {x y z w : Nat}
    (h : bytesAt m a 16 = Spec.SlhDsa.toByte x 4 ++ Spec.SlhDsa.toByte y 4 ++ Spec.SlhDsa.toByte z 4 ++
      Spec.SlhDsa.toByte w 4) :
    bytesAt m a 8 = Spec.SlhDsa.toByte x 4 ++ Spec.SlhDsa.toByte y 4 := by
  have e := congrArg (List.take 8) h
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesAt_add, List.take_left' (bytesAt_length' _ _ _), List.append_assoc,
    List.take_left' (by simp [Spec.SlhDsa.toByte])] at e
  exact e

/-- Bytes a call on the lanes `A` keeps: away from the lanes, or a lane's
first `n + 32` bytes. -/
theorem keepsA {n x : Nat} (hn : n ≤ 32)
    (h : 2400 ≤ x ∧ x < 3296 ∨ 3808 ≤ x ∧ x < Layout.oKeccak ∨
      ∃ k < 4, Layout.laneA k ≤ x ∧ x < Layout.laneA k + n + 32) :
    ThashKeeps n Layout.oA Layout.strideA x := by
  rw [oKeccak_eq] at h
  simp only [laneA_eq] at h
  refine ⟨by omega, by omega, by omega, by rw [oKeccak_eq]; omega, fun k hk => ?_⟩
  simp only [show Layout.oA = 3296 from rfl, strideA_eq]
  rcases h with h | h | ⟨k', hk', h⟩
  · omega
  · omega
  · have : k' = k ∨ k' < k ∨ k < k' := by omega
    rcases this with rfl | h' | h' <;> omega

/-- Bytes a call on the lanes `B` keeps. -/
theorem keepsB {n x : Nat} (hn : n ≤ 32)
    (h : 2400 ≤ x ∧ x < 3808 ∨ 12640 ≤ x ∧ x < Layout.oKeccak ∨
      ∃ k < 4, Layout.laneB k ≤ x ∧ x < Layout.laneB k + n + 32) :
    ThashKeeps n Layout.oB Layout.strideB x := by
  rw [oKeccak_eq] at h
  simp only [laneB_eq] at h
  refine ⟨by omega, by omega, by omega, by rw [oKeccak_eq]; omega, fun k hk => ?_⟩
  simp only [show Layout.oB = 3808 from rfl, strideB_eq]
  rcases h with h | h | ⟨k', hk', h⟩
  · omega
  · omega
  · have : k' = k ∨ k' < k ∨ k < k' := by omega
    rcases this with rfl | h' | h' <;> omega

end VG.Proof.SlhDsa.X86.VerifyPk
