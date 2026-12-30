module

public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.Proof.Argon2.Contract
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Argon2.AArch64.Mix
public import VerifiedGarbage.Impl.Argon2.AArch64.Compress
public import VerifiedGarbage.Proof.Argon2.Spec
public import VerifiedGarbage.Proof.Framework.Semantics

/-! ### `Argon2.AArch64.Memory`, which this module and modules that import it used -/

section

/-! # Argon2 compression working memory -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Impl.Argon2.AArch64

abbrev off (p : Addr) (d : Nat) : Addr := p + BitVec.ofNat 64 d
abbrev word (m : Mem) (p : Addr) (i : Nat) : BitVec 64 := m.readW (off p (1024 + 8 * i)) 64

/-- Scratch permissions, and its register `d` bytes past its base. -/
structure Scratch (s : State) (p : Addr) (d : Nat) : Prop where
  reg : s.gpr .x3 = off p d
  wr : (⟨p, 4096⟩ : Region) ∈ s.wr

theorem Scratch.write {s : State} {p : Addr} {b : Nat} (h : Scratch s p b) {d n : Nat}
    (hd : d + n ≤ 4096) : InRegions s.wr (off p d) n :=
  ⟨_, h.wr, Offset.contains_base p hd (by omega_using [hd])⟩

theorem Scratch.read {s : State} {p : Addr} {b : Nat} (h : Scratch s p b) {d n : Nat}
    (hd : d + n ≤ 4096) : InRegions (s.rd ++ s.wr) (off p d) n :=
  ⟨_, List.mem_append_right _ h.wr, Offset.contains_base p hd (by omega_using [hd])⟩

/-- An address `k` bytes past a register that is `b` bytes past `p`. -/
theorem past {r p : Addr} {b k e : Nat} (h : r = off p b) (he : b + k = e) :
    r + BitVec.ofNat 64 k = off p e := by
  rw [h, off, Offset.add_add_eq _ he]

theorem word_offset (i : Nat) (hi : i < 128) :
    (1024 + 8 * i) % 8 = 0 ∧ 1024 + 8 * i < 32768 := by omega_using [hi]

theorem lane_injective : Function.Injective lane := by
  intro i j h
  revert i j
  decide

theorem lane_ne_x3 (j : Fin 16) : lane j ≠ .x3 := by revert j; decide

theorem lane_ne_x17 (j : Fin 16) : lane j ≠ .x17 := by revert j; decide

/-- `index` selects from `d` bytes past the block's start the words that
`index'` selects from its start. -/
def Shifted (d : Nat) (index index' : Fin 16 → Fin 128) : Prop :=
  ∀ j, d + 8 * (index j).val = 8 * (index' j).val

theorem Shifted.address {d : Nat} {index index' : Fin 16 → Fin 128} (h : Shifted d index index')
    {s : State} {p : Addr} (hs : Scratch s p d) (j : Fin 16) :
    s.gpr .x3 + BitVec.ofNat 64 (1024 + 8 * (index j).val) = off p (1024 + 8 * (index' j).val) :=
  past hs.reg (by have := h j; omega_using [this])

/-- Load one word of the permuted block into its register. -/
theorem loadWord_ok {d : Nat} {base index : Fin 16 → Fin 128} (hi : Shifted d base index)
    (j : Fin 16) (s : State) {p : Addr} (hs : Scratch s p d) :
    WP isa (.block [loadWord base j]) s fun t =>
      t = s.write .x (lane j) (word s.mem p (index j).val) := by
  have ld := hs.read (d := 1024 + 8 * (index j).val) (n := 8) (by omega_using [])
  rw [← hi.address hs j] at ld
  apply WP.of_runBlock
  simp only [loadWord, runBlock_cons, runStep_some, runBlock_nil,
    exec_ldr_x (word_offset _ (base j).isLt) ld, hi.address hs j, word,
    Option.some.injEq, exists_eq_left']

/-- Load the words `js` of a row or column, each into its own register. -/
theorem loads_ok {d : Nat} {base index : Fin 16 → Fin 128} (hi : Shifted d base index)
    (js : List (Fin 16)) (hn : js.Nodup) (s : State) {p : Addr} (hs : Scratch s p d) :
    WP isa (.block (js.map (loadWord base))) s fun t =>
      (∀ j ∈ js, t.gpr (lane j) = word s.mem p (index j).val) ∧
      (∀ r, (∀ j ∈ js, lane j ≠ r) → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  induction js generalizing s with
  | nil =>
    exact WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons j js ih =>
    obtain ⟨hj, hn'⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, ← List.singleton_append]
    apply WP.block_append
    refine (loadWord_ok hi j s hs).mono ?_
    rintro s1 rfl
    have hs1 : Scratch (s.write .x (lane j) (word s.mem p (index j).val)) p d :=
      ⟨by rw [RegUpd.gpr_write_of_ne _ _ _ (lane_ne_x3 j).symm, hs.reg], hs.wr⟩
    refine (ih hn' _ hs1).mono ?_
    rintro t ⟨hl, hk, hm, hr, hw, hv⟩
    refine ⟨?_, ?_, hm, hr, hw, hv⟩
    · intro k hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · rw [hk _ (fun i hi he => hj (by rw [← lane_injective he]; exact hi)), RegUpd.gpr_write_self,
          BitVec.setWidth_eq]
      · exact hl k hk'
    · intro r hr
      rw [hk r (fun i hi => hr i (List.mem_cons_of_mem _ hi)),
        RegUpd.gpr_write_of_ne _ _ _ (fun he => hr j (List.mem_cons_self ..) he.symm)]

end VG.Proof.Argon2.AArch64

end

end

/-! ### `Argon2.AArch64.Words`, which this module and modules that import it used -/

section

/-! # The scratch block as a vector of words -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2

/-- The permuted half of scratch. -/
def working (m : Mem) (p : Addr) : Block := Vector.ofFn fun i => word m p i.val

theorem working_get (m : Mem) (p : Addr) (i : Fin 128) :
    (working m p)[i] = word m p i.val := by
  simp only [working, Fin.getElem_fin, Vector.getElem_ofFn]

/-- A write changes exactly the selected word of the block. -/
theorem working_write (m : Mem) (p : Addr) (i : Fin 128) (v : Word) :
    working (m.writeW (off p (1024 + 8 * i.val)) v) p = (working m p).set i v := by
  apply Vector.ext
  intro j hj
  simp only [working, Vector.getElem_ofFn, Vector.getElem_set]
  by_cases h : i.val = j
  · subst j
    simp only [ite_true, word, Mem.readW_writeW_self64]
  · simp only [h, ite_false, word]
    exact Mem.readW_writeW_sep
      (Offset.sep p (by omega_using [h]) (by omega_using [hj]) (by omega_using [])) (by decide)

/-- Store one register into its word of the permuted block. -/
theorem storeWord_ok {d : Nat} {base index : Fin 16 → Fin 128} (hi : Shifted d base index)
    (j : Fin 16) (s : State) {p : Addr} (hs : Scratch s p d) :
    WP isa (.block [Impl.Argon2.AArch64.storeWord base j]) s fun t =>
      t = { s with mem := s.mem.writeW (off p (1024 + 8 * (index j).val)) (s.gpr (Impl.Argon2.AArch64.lane j)) } := by
  have st := hs.write (d := 1024 + 8 * (index j).val) (n := 8) (by omega_using [])
  rw [← hi.address hs j] at st
  apply WP.of_runBlock
  simp only [Impl.Argon2.AArch64.storeWord, runBlock_cons, runStep_some, runBlock_nil,
    exec_str_x (word_offset _ (base j).isLt) st, hi.address hs j,
    Option.some.injEq, exists_eq_left']

/-- Store the registers of the words `js` of a row or column, in order. -/
theorem stores_ok {d : Nat} {base index : Fin 16 → Fin 128} (hi : Shifted d base index)
    (js : List (Fin 16)) (s : State) {p : Addr} (hs : Scratch s p d) :
    WP isa (.block (js.map (Impl.Argon2.AArch64.storeWord base))) s fun t =>
      working t.mem p =
        js.foldl (fun b j => b.set (index j) (s.gpr (Impl.Argon2.AArch64.lane j))) (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  induction js generalizing s with
  | nil => exact WP.block_nil ⟨rfl, Frame.refl _ _, rfl, rfl, rfl, rfl⟩
  | cons j js ih =>
    rw [List.map_cons, ← List.singleton_append]
    apply WP.block_append
    refine (storeWord_ok hi j s hs).mono ?_
    intro s1 h1
    have hs1 : Scratch s1 p d := by subst h1; exact ⟨hs.reg, hs.wr⟩
    refine (ih s1 hs1).mono ?_
    rintro t ⟨hw, hf, hg, hr, hwr, hv⟩
    subst h1
    refine ⟨?_, ?_, hg, hr, hwr, hv⟩
    · rw [hw, List.foldl_cons, working_write]
    · exact ((Frame.refl [⟨off p 1024, 1024⟩] s.mem).writeW (by simp) _
        (Offset.contains p (d := 1024 + 8 * (index j).val) (n := 8) (e := 1024) (k := 1024)
          (by omega_using []) (by omega_using []) (by omega_using []))).trans hf

end VG.Proof.Argon2.AArch64

end

end

/-! Merged from `Proof.Argon2.AArch64.Copy`. -/

@[expose] public section

section
/-! # Initial XOR and final XOR, one word at a time -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Impl.Argon2.AArch64

theorem exec_ldrq_dwords {s : State} {t : VReg} {n : Reg} {off : Nat}
    (ho : off % 16 = 0 ∧ off < 65536)
    (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 16) :
    exec (.ldrq t n off) s = some (s.setV t (ofVDwords
      (s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 64)
      (s.mem.readW (s.gpr n + BitVec.ofNat 64 (off + 8)) 64))) := by
  simp only [exec, addr, show off < 4096 * 16 by omega_arith, ho, and_self, ite_true, Option.bind_some,
    State.load, h, Option.map_some, read16_dwords, Offset.add_add]

theorem exec_strq_write {s : State} {t : VReg} {n : Reg} {off : Nat}
    (ho : off % 16 = 0 ∧ off < 65536)
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 16) :
    exec (.strq t n off) s =
      some { s with mem := s.mem.write (s.gpr n + BitVec.ofNat 64 off) 16 (s.v t) } := by
  simp only [exec, addr, show off < 4096 * 16 by omega_arith, ho, and_self, ite_true, Option.bind_some,
    State.store, h]

theorem ofVDwords_xor (a b c d : BitVec 64) :
    ofVDwords a b ^^^ ofVDwords c d = ofVDwords (a ^^^ c) (b ^^^ d) := by
  rw [ofVDwords, ofVDwords, ofVDwords, BitVec.xor_append]

theorem exec_eor_v {s : State} {d n m : VReg} :
    exec (.vop (.logic .eor d n m)) s = some (s.setV d (s.v n ^^^ s.v m)) := rfl

/-- The vector registers of the pairs. -/
def Others (s t : State) : Prop := ∀ r, r ≠ .v0 → r ≠ .v1 → t.v r = s.v r

theorem initPair_ok (s : State) {x y p : Addr} {k : Nat} (hs : Scratch s p (16 * k)) (i : Nat)
    (hi : k + i < 64) (hi' : i < 64) (h0 : s.gpr .x0 = off x (16 * k)) (h1 : s.gpr .x1 = off y (16 * k))
    (hx : InRegions (s.rd ++ s.wr) (off x (16 * (k + i))) 16)
    (hy : InRegions (s.rd ++ s.wr) (off y (16 * (k + i))) 16) :
    let a := s.mem.readW (off x (16 * (k + i))) 64 ^^^ s.mem.readW (off y (16 * (k + i))) 64
    let b := s.mem.readW (off x (16 * (k + i) + 8)) 64 ^^^ s.mem.readW (off y (16 * (k + i) + 8)) 64
    WP isa (.block (initPair i)) s fun t =>
      t.mem = (((s.mem.writeW (off p (16 * (k + i))) a).writeW (off p (16 * (k + i) + 8)) b).writeW
        (off p (1024 + 16 * (k + i))) a).writeW (off p (1024 + 16 * (k + i) + 8)) b ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Others s t := by
  dsimp only
  have w1 := hs.write (d := 16 * (k + i)) (n := 16) (by omega_arith)
  have w2 := hs.write (d := 1024 + 16 * (k + i)) (n := 16) (by omega_arith)
  have e1 : (16 * i) % 16 = 0 ∧ 16 * i < 65536 := by omega_arith
  have e2 : (1024 + 16 * i) % 16 = 0 ∧ 1024 + 16 * i < 65536 := by omega_arith
  have a0 := past (k := 16 * i) (e := 16 * (k + i)) h0 (by omega_arith)
  have a0' := past (k := 16 * i + 8) (e := 16 * (k + i) + 8) h0 (by omega_arith)
  have a1 := past (k := 16 * i) (e := 16 * (k + i)) h1 (by omega_arith)
  have a1' := past (k := 16 * i + 8) (e := 16 * (k + i) + 8) h1 (by omega_arith)
  have a3 := past (k := 16 * i) (e := 16 * (k + i)) hs.reg (by omega_arith)
  have a3' := past (k := 1024 + 16 * i) (e := 1024 + 16 * (k + i)) hs.reg (by omega_arith)
  rw [initPair]
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq_dwords e1 (by rw [a0]; exact hx), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq_dwords e1 (by simp only [RegUpd.gpr_setV]; rw [a1]; exact hy), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_eor_v, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_strq_write e1 (by simp only [RegUpd.gpr_setV]; rw [a3]; exact w1), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_strq_write e2 (by simp only [RegUpd.gpr_setV]; rw [a3']; exact w2), ?_⟩
  refine WP.block_nil ⟨?_, rfl, rfl, rfl, fun r h h' => ?_⟩
  · simp only [RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.v_setV_self,
      RegUpd.v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v1), a0, a0', a1, a1', a3, a3',
      ofVDwords_xor, write16_dwords, off, Offset.add_add]
  · exact (RegUpd.v_setV_of_ne _ _ h).trans ((RegUpd.v_setV_of_ne _ _ h').trans (RegUpd.v_setV_of_ne _ _ h))

theorem finishPair_ok (s : State) {p out : Addr} {k : Nat} (hs : Scratch s p (16 * k)) (i : Nat)
    (hi : k + i < 64) (hi' : i < 64) (h2 : s.gpr .x2 = off out (16 * k))
    (hout : InRegions s.wr (off out (16 * (k + i))) 16) :
    WP isa (.block (finishPair i)) s fun t =>
      t.mem = (s.mem.writeW (off out (16 * (k + i)))
          (word s.mem p (2 * (k + i)) ^^^ s.mem.readW (off p (16 * (k + i))) 64)).writeW
        (off out (16 * (k + i) + 8))
          (word s.mem p (2 * (k + i) + 1) ^^^ s.mem.readW (off p (16 * (k + i) + 8)) 64) ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Others s t := by
  have r1 := hs.read (d := 16 * (k + i)) (n := 16) (by omega_arith)
  have r2 := hs.read (d := 1024 + 16 * (k + i)) (n := 16) (by omega_arith)
  have e1 : (16 * i) % 16 = 0 ∧ 16 * i < 65536 := by omega_arith
  have e2 : (1024 + 16 * i) % 16 = 0 ∧ 1024 + 16 * i < 65536 := by omega_arith
  have a2 := past (k := 16 * i) (e := 16 * (k + i)) h2 (by omega_arith)
  have a3 := past (k := 16 * i) (e := 16 * (k + i)) hs.reg (by omega_arith)
  have a3a := past (k := 16 * i + 8) (e := 16 * (k + i) + 8) hs.reg (by omega_arith)
  have a3' := past (k := 1024 + 16 * i) (e := 1024 + 16 * (k + i)) hs.reg (by omega_arith)
  have a3b := past (k := 1024 + 16 * i + 8) (e := 1024 + 16 * (k + i) + 8) hs.reg (by omega_arith)
  rw [finishPair]
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq_dwords e2 (by rw [a3']; exact r2), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq_dwords e1 (by simp only [RegUpd.gpr_setV]; rw [a3]; exact r1), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_eor_v, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_strq_write e1 (by simp only [RegUpd.gpr_setV]; rw [a2]; exact hout), ?_⟩
  refine WP.block_nil ⟨?_, rfl, rfl, rfl, fun r h h' => ?_⟩
  · simp only [RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.v_setV_self,
      RegUpd.v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v1), a2, a3, a3a, a3', a3b,
      ofVDwords_xor, write16_dwords, off, Offset.add_add, word,
      show 1024 + 8 * (2 * (k + i)) = 1024 + 16 * (k + i) by omega_arith,
      show 1024 + 8 * (2 * (k + i) + 1) = 1024 + 16 * (k + i) + 8 by omega_arith]
  · exact (RegUpd.v_setV_of_ne _ _ h).trans ((RegUpd.v_setV_of_ne _ _ h').trans (RegUpd.v_setV_of_ne _ _ h))

end VG.Proof.Argon2.AArch64
end

/-! # Copy X XOR Y into both scratch blocks -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2

theorem blockAt_get (m : Mem) (p : Addr) (i : Fin 128) :
    (blockAt m p)[i] = m.readW (off p (8 * i.val)) 64 := by
  simp only [blockAt, Fin.getElem_fin, Vector.getElem_ofFn, Mem.readW, BitVec.setWidth_eq]

/-- Copying loops change only x8, x9, and memory. -/
def CopyKeeps (s t : State) : Prop :=
  (∀ r, r ≠ .x8 → r ≠ .x9 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr

theorem CopyKeeps.refl (s : State) : CopyKeeps s s := ⟨fun _ _ _ => rfl, rfl, rfl⟩

theorem CopyKeeps.trans {s t u : State} (h : CopyKeeps s t) (h' : CopyKeeps t u) : CopyKeeps s u :=
  ⟨fun r hr hr9 => (h'.1 r hr hr9).trans (h.1 r hr hr9), h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- A step's pairs change only vector registers and memory. -/
def PairKeeps (s t : State) : Prop :=
  t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Others s t

theorem PairKeeps.refl (s : State) : PairKeeps s s := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem PairKeeps.trans {s t u : State} (h : PairKeeps s t) (h' : PairKeeps t u) : PairKeeps s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    fun r h0 h1 => (h'.2.2.2 r h0 h1).trans (h.2.2.2 r h0 h1)⟩

theorem Scratch.of_copy {s t : State} {p : Addr} {d : Nat} (hs : Scratch s p d) (h : PairKeeps s t) :
    Scratch t p d := ⟨by rw [h.1]; exact hs.reg, h.2.2.1 ▸ hs.wr⟩

/-- The input blocks, their registers `d` bytes past their starts. -/
structure Inputs (s : State) (x y p : Addr) (d : Nat) : Prop where
  xreg : s.gpr .x0 = off x d
  yreg : s.gpr .x1 = off y d
  xread : (⟨x, 1024⟩ : Region) ∈ s.rd ++ s.wr
  yread : (⟨y, 1024⟩ : Region) ∈ s.rd ++ s.wr
  xsep : (⟨x, 1024⟩ : Region).Disjoint ⟨p, 4096⟩
  ysep : (⟨y, 1024⟩ : Region).Disjoint ⟨p, 4096⟩

theorem Inputs.of_copy {s t : State} {x y p : Addr} {d : Nat} (h : Inputs s x y p d)
    (hk : PairKeeps s t) : Inputs t x y p d :=
  ⟨by rw [hk.1]; exact h.xreg, by rw [hk.1]; exact h.yreg,
    by simpa only [hk.2.1, hk.2.2.1] using h.xread,
    by simpa only [hk.2.1, hk.2.2.1] using h.yread, h.xsep, h.ysep⟩

theorem input_unchanged {m m' : Mem} {x p : Addr} (hf : Frame [⟨p, 4096⟩] m m')
    (hd : (⟨x, 1024⟩ : Region).Disjoint ⟨p, 4096⟩) (i : Fin 128) :
    m'.readW (off x (8 * i.val)) 64 = m.readW (off x (8 * i.val)) 64 :=
  hf.readW (r := ⟨x, 1024⟩) (Offset.contains_base x (by omega_arith) (by omega_arith))
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)

/-- A prefix of the two scratch copies is initialized. -/
def Initialized (m : Mem) (p : Addr) (r : Block) (n : Nat) : Prop :=
  ∀ i : Fin 128, i.val < n →
    m.readW (off p (8 * i.val)) 64 = r[i] ∧ word m p i.val = r[i]

theorem init_store_frame (m : Mem) (p : Addr) (n : Nat) (hn : n < 64) (a b : Word) :
    Frame [⟨p, 4096⟩] m
      ((((m.writeW (off p (16 * n)) a).writeW (off p (16 * n + 8)) b).writeW
        (off p (1024 + 16 * n)) a).writeW (off p (1024 + 16 * n + 8)) b) :=
  ((((Frame.refl [⟨p, 4096⟩] m).writeW (r := ⟨p, 4096⟩) (by simp) a
    (Offset.contains_base p (by omega_arith) (by omega_arith))).writeW (r := ⟨p, 4096⟩) (by simp) b
    (Offset.contains_base p (by omega_arith) (by omega_arith))).writeW (r := ⟨p, 4096⟩) (by simp) a
    (Offset.contains_base p (by omega_arith) (by omega_arith))).writeW (r := ⟨p, 4096⟩) (by simp) b
    (Offset.contains_base p (by omega_arith) (by omega_arith))

theorem initialized_step {m : Mem} {p : Addr} {r : Block} {n : Nat}
    (hn : n < 64) (h : Initialized m p r (2 * n)) :
    Initialized ((((m.writeW (off p (16 * n)) r[2 * n]).writeW (off p (16 * n + 8)) r[2 * n + 1]).writeW
      (off p (1024 + 16 * n)) r[2 * n]).writeW (off p (1024 + 16 * n + 8)) r[2 * n + 1])
      p r (2 * n + 2) := by
  intro i hi
  have rd (d : Nat) (hd : d + 8 ≤ 2048)
      (h1 : d + 8 ≤ 16 * n ∨ 16 * n + 8 ≤ d) (h2 : d + 8 ≤ 16 * n + 8 ∨ 16 * n + 16 ≤ d)
      (h3 : d + 8 ≤ 1024 + 16 * n ∨ 1024 + 16 * n + 8 ≤ d)
      (h4 : d + 8 ≤ 1024 + 16 * n + 8 ∨ 1024 + 16 * n + 16 ≤ d) :
      ((((m.writeW (off p (16 * n)) r[2 * n]).writeW (off p (16 * n + 8)) r[2 * n + 1]).writeW
        (off p (1024 + 16 * n)) r[2 * n]).writeW (off p (1024 + 16 * n + 8)) r[2 * n + 1]).readW
        (off p d) 64 = m.readW (off p d) 64 := by
    rw [Mem.readW_writeW_sep (Offset.sep p h4 (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep p h3 (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep p h2 (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep p h1 (by omega_arith) (by omega_arith)) (by decide)]
  have top (d : Nat) {m' : Mem} {a : Addr} {w : Word}
      (hs : Mem.Sep (off p d) 8 a 8) : (m'.writeW a w).readW (off p d) 64 = m'.readW (off p d) 64 :=
    Mem.readW_writeW_sep hs (by decide)
  simp only [word]
  obtain ⟨k, hk⟩ := i
  simp only at hi
  rcases (by omega_arith : k = 2 * n ∨ k = 2 * n + 1 ∨ k < 2 * n) with he | he | he
  · subst he
    simp only [show 8 * (2 * n) = 16 * n by omega_arith]
    refine ⟨?_, ?_⟩
    · rw [top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        Mem.readW_writeW_self64]
      rfl
    · rw [top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        Mem.readW_writeW_self64]
      rfl
  · subst he
    simp only [show 8 * (2 * n + 1) = 16 * n + 8 by omega_arith,
      show 1024 + (16 * n + 8) = 1024 + 16 * n + 8 by omega_arith]
    refine ⟨?_, ?_⟩
    · rw [top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        top _ (Offset.sep p (by omega_arith) (by omega_arith) (by omega_arith)),
        Mem.readW_writeW_self64]
      rfl
    · rw [Mem.readW_writeW_self64]
      rfl
  · rw [rd (8 * k) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith),
      rd (1024 + 8 * k) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)]
    exact h ⟨k, hk⟩ he

theorem xorBlock_get (a b : Block) (i : Fin 128) :
    (xorBlock a b)[i] = a[i] ^^^ b[i] := by
  simp only [xorBlock, Fin.getElem_fin, Vector.getElem_zipWith]

/-- The next `n` pairs of the initialization after `k`, from the inputs in `m`. -/
theorem init_prefix (n k : Nat) (hn : k + n ≤ 64) (s : State) {x y p : Addr} {m : Mem}
    (hs : Scratch s p (16 * k)) (hin : Inputs s x y p (16 * k)) (hm : Frame [⟨p, 4096⟩] m s.mem)
    (h : Initialized s.mem p (xorBlock (blockAt m x) (blockAt m y)) (2 * k)) :
    WP isa (.block ((List.range n).flatMap Impl.Argon2.AArch64.initPair)) s fun t =>
      Initialized t.mem p (xorBlock (blockAt m x) (blockAt m y)) (2 * (k + n)) ∧
      Frame [⟨p, 4096⟩] m t.mem ∧ PairKeeps s t := by
  induction n with
  | zero => exact WP.block_nil ⟨h, hm, PairKeeps.refl s⟩
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    apply WP.block_append
    refine (ih (by omega_arith)).mono ?_
    rintro t ⟨ht, hf, hk⟩
    have hn' : k + n < 64 := by omega_arith
    have htIn := hin.of_copy hk
    have lx : InRegions (t.rd ++ t.wr) (off x (16 * (k + n))) 16 :=
      ⟨_, htIn.xread, Offset.contains_base x (by omega_arith) (by omega_arith)⟩
    have ly : InRegions (t.rd ++ t.wr) (off y (16 * (k + n))) 16 :=
      ⟨_, htIn.yread, Offset.contains_base y (by omega_arith) (by omega_arith)⟩
    refine (initPair_ok t (hs.of_copy hk) n hn' (by omega_arith) htIn.xreg htIn.yreg lx ly).mono ?_
    rintro u ⟨hm', hkeep⟩
    have hv (i : Nat) (hi : i < 128) (d : Nat) (hd : d = 8 * i) :
        t.mem.readW (off x d) 64 ^^^ t.mem.readW (off y d) 64 =
          (xorBlock (blockAt m x) (blockAt m y))[i] := by
      subst hd
      rw [show (xorBlock (blockAt m x) (blockAt m y))[i] =
          (xorBlock (blockAt m x) (blockAt m y))[(⟨i, hi⟩ : Fin 128)] from rfl,
        xorBlock_get, blockAt_get, blockAt_get,
        input_unchanged hf hin.xsep ⟨i, hi⟩, input_unchanged hf hin.ysep ⟨i, hi⟩]
    refine ⟨?_, ?_, hk.trans hkeep⟩
    · rw [hm', hv (2 * (k + n)) (by omega_arith) (16 * (k + n)) (by omega_arith),
        hv (2 * (k + n) + 1) (by omega_arith) (16 * (k + n) + 8) (by omega_arith),
        show 2 * (k + (n + 1)) = 2 * (k + n) + 2 by omega_arith]
      exact initialized_step hn' ht
    · rw [hm']
      exact hf.trans (init_store_frame t.mem p (k + n) hn' _ _)

/-- The initialized copies both contain X XOR Y. -/
theorem initialized_blocks {m : Mem} {p : Addr} {r : Block} (h : Initialized m p r (2 * 64)) :
    blockAt m p = r ∧ working m p = r := by
  constructor
  · apply Vector.ext
    intro i hi
    have he := (h ⟨i, hi⟩ hi).1
    rw [← blockAt_get m p ⟨i, hi⟩] at he
    exact he
  · apply Vector.ext
    intro i hi
    have he := (h ⟨i, hi⟩ hi).2
    rw [← working_get m p ⟨i, hi⟩] at he
    exact he

end VG.Proof.Argon2.AArch64
