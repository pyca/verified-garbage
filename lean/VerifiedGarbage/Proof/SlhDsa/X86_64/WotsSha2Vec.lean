module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2
public import VerifiedGarbage.Proof.Framework.X86_64.Steps
public import VerifiedGarbage.Proof.Sha256.Spec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the two instruction sets' operations, which the proof of the chains is generic over.

/-!
# SLH-DSA (SHA2) on x86-64: the operations on 32-bit lanes

What `Impl/SlhDsa/X86_64/WotsSha2.lean`'s operations do in each lane (`Ok`),
for AVX-512 (`avx512_ok`) and AVX2 (`avx2_ok`). The proof of the chains uses
nothing else of the vector registers.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Spec.Sha256 (bsig0 bsig1 ssig0 ssig1 ch maj K)

/-- `s'` is `s` but for the vector registers, and the flags. -/
structure Rest (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem Rest.refl (s : State) : Rest s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Rest.trans {s s' s'' : State} (h : Rest s s') (h' : Rest s' s'') : Rest s s'' :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms⟩

/-- `s'` is `s` with the first `n` lanes of `d` set to `f`, and the
temporaries 10 and 11. -/
structure VU (n : Nat) (s s' : State) (d : XReg) (f : Nat → BitVec 32) : Prop extends Rest s s' where
  val : ∀ j < n, s'.zdword d j = f j
  other : ∀ r, r ≠ d → r ≠ .xmm10 → r ≠ .xmm11 → ∀ j < n, s'.zdword r j = s.zdword r j

/-- `s'` is `s` but for memory, and the flags. -/
structure MU (n : Nat) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  vec : ∀ r, ∀ j < n, s'.zdword r j = s.zdword r j

/-- A register that is not a temporary of the operations. -/
def Nt (r : XReg) : Prop := r ≠ .xmm10 ∧ r ≠ .xmm11

instance (r : XReg) : Decidable (Nt r) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the operations of `V` do in each lane. -/
structure Ok (V : Vec) : Prop where
  hG : V.G = 4 ∨ V.G = 2
  load : ∀ {s : State} {d : XReg} {m : MemOp} {a : Addr}, s.ea m = a → InRegions (s.rd ++ s.wr) a V.rb →
    WP isa (.block [V.load d m]) s fun s' => VU (4 * V.G) s s' d fun j => s.mem.readW (a + BitVec.ofNat 64 (4 * j)) 32
  store : ∀ {s : State} {r : XReg} {m : MemOp} {a : Addr}, s.ea m = a → InRegions s.wr a V.rb →
    WP isa (.block [V.store m r]) s fun s' => MU (4 * V.G) s s' ∧ Frame [⟨a, V.rb⟩] s.mem s'.mem ∧
      ∀ j < 4 * V.G, s'.mem.readW (a + BitVec.ofNat 64 (4 * j)) 32 = s.zdword r j
  bcst : ∀ {s : State} {d : XReg} {m : MemOp} {a : Addr}, s.ea m = a → InRegions (s.rd ++ s.wr) a 4 →
    WP isa (.block [V.bcst d m]) s fun s' => VU (4 * V.G) s s' d fun _ => s.mem.readW a 32
  hkb : 0 < V.kb ∧ V.kb ≤ 32
  kload : ∀ {s : State} {d : XReg} {t j : Nat}, 16 * j + t < 64 → s.gpr .r9 = s.syms V.kname →
    s.gpr .rax = BitVec.ofNat 64 (16 * V.kb * j) →
    WP isa (.block [V.kload d t]) s fun s' => VU (4 * V.G) s s' d fun _ => K (16 * j + t)
  add : ∀ {s : State} {d a b : XReg},
    WP isa (.block [V.add d a b]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j + s.zdword b j
  xor : ∀ {s : State} {d a b : XReg},
    WP isa (.block [V.xor d a b]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j ^^^ s.zdword b j
  and : ∀ {s : State} {d a b : XReg},
    WP isa (.block [V.and d a b]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j &&& s.zdword b j
  or : ∀ {s : State} {d a b : XReg},
    WP isa (.block [V.or d a b]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j ||| s.zdword b j
  shl : ∀ {s : State} {d a : XReg},
    WP isa (.block [V.shl d a 16]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j <<< 16
  shr : ∀ {s : State} {d a : XReg},
    WP isa (.block [V.shr d a 16]) s fun s' => VU (4 * V.G) s s' d fun j => s.zdword a j >>> 16
  sar : ∀ {s : State} {d a : XReg},
    WP isa (.block [V.sar d a 31]) s fun s' => VU (4 * V.G) s s' d fun j => (s.zdword a j).sshiftRight 31
  bsig0 : ∀ {s : State} {d x : XReg}, Nt d → Nt x →
    WP isa (.block (V.bsig0 d x)) s fun s' => VU (4 * V.G) s s' d fun j => bsig0 (s.zdword x j)
  bsig1 : ∀ {s : State} {d x : XReg}, Nt d → Nt x →
    WP isa (.block (V.bsig1 d x)) s fun s' => VU (4 * V.G) s s' d fun j => bsig1 (s.zdword x j)
  ssig0 : ∀ {s : State} {d x : XReg}, Nt d → Nt x →
    WP isa (.block (V.ssig0 d x)) s fun s' => VU (4 * V.G) s s' d fun j => ssig0 (s.zdword x j)
  ssig1 : ∀ {s : State} {d x : XReg}, Nt d → Nt x →
    WP isa (.block (V.ssig1 d x)) s fun s' => VU (4 * V.G) s s' d fun j => ssig1 (s.zdword x j)
  ch : ∀ {s : State} {d e f g : XReg}, Nt d → Nt e → Nt f → Nt g → d ≠ f → d ≠ g →
    WP isa (.block (V.ch d e f g)) s fun s' => VU (4 * V.G) s s' d fun j => ch (s.zdword e j) (s.zdword f j) (s.zdword g j)
  maj : ∀ {s : State} {d a b c : XReg}, Nt d → Nt a → Nt b → Nt c → d ≠ b → d ≠ c →
    WP isa (.block (V.maj d a b c)) s fun s' => VU (4 * V.G) s s' d fun j => maj (s.zdword a j) (s.zdword b j) (s.zdword c j)

/-! ## One instruction -/

/-- `s'` is `s` with the first `n` lanes of `d` set to `f`. -/
structure DU (n : Nat) (s s' : State) (d : XReg) (f : Nat → BitVec 32) : Prop extends Rest s s' where
  val : ∀ j < n, s'.zdword d j = f j
  other : ∀ r, r ≠ d → ∀ j < n, s'.zdword r j = s.zdword r j

theorem DU.vu {n : Nat} {s s' : State} {d : XReg} {f : Nat → BitVec 32} (h : DU n s s' d f) : VU n s s' d f :=
  ⟨h.toRest, h.val, fun r hr _ _ => h.other r hr⟩

theorem DU.congr {n : Nat} {s s' : State} {d : XReg} {f g : Nat → BitVec 32} (h : DU n s s' d f)
    (e : ∀ j < n, f j = g j) : DU n s s' d g := ⟨h.toRest, fun j hj => (h.val j hj).trans (e j hj), h.other⟩

theorem wp1 {i : Instr} {is : List Instr} {s : State} {Q : State → Prop} {n : Nat} {d : XReg} {f : Nat → BitVec 32}
    (h : ∃ s', exec i s = some s' ∧ DU n s s' d f) (k : ∀ s', DU n s s' d f → WP isa (.block is) s' Q) :
    WP isa (.block (i :: is)) s Q := by
  obtain ⟨s', e, u⟩ := h
  exact WP.block_cons_iff.mpr ⟨s', e, k s' u⟩

theorem wpv {i : Instr} {s : State} {n : Nat} {d : XReg} {f : Nat → BitVec 32}
    (h : ∃ s', exec i s = some s' ∧ DU n s s' d f) : WP isa (.block [i]) s fun s' => VU n s s' d f :=
  wp1 h fun _ u => WP.block_nil u.vu

theorem mod4_lt (j : Nat) : j % 4 < 4 := Nat.mod_lt _ (by decide)

/-! ## AVX-512 -/

theorem DU.setZ (s : State) (d : XReg) (f : Nat → BitVec 128) :
    DU 16 s (s.setZ d (f 0) (f 1) (f 2) (f 3)) d fun j => dword (f (j / 4)) (j % 4) :=
  ⟨⟨by simp, by simp, by simp, by simp, rfl⟩,
    fun j hj => by
      rw [State.zdword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [hj]), ite_eq_left rfl, pick4_lanes f (by omega_using [hj])],
    fun r hr j hj => by rw [State.zdword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [hj]), ite_eq_right hr]; rfl⟩

theorem z_bin (op : ZBinOp) {g : BitVec 32 → BitVec 32 → BitVec 32}
    (hg : ∀ a b : BitVec 128, ∀ i < 4, dword (op.sse.eval a b) i = g (dword a i) (dword b i)) (s : State) (d a b : XReg) :
    ∃ s', exec (.zop (.zbin op d a b)) s = some s' ∧ DU 16 s s' d fun j => g (s.zdword a j) (s.zdword b j) :=
  ⟨_, rfl, (DU.setZ s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l)).congr fun j _ => hg _ _ _ (mod4_lt j)⟩

theorem z_shift (op : ZShiftOp) (n : BitVec 8) {g : BitVec 32 → BitVec 32}
    (hg : ∀ a : BitVec 128, ∀ i < 4, dword (op.sse.eval a n) i = g (dword a i)) (s : State) (d a : XReg) :
    ∃ s', exec (.zop (.vshift op d a n)) s = some s' ∧ DU 16 s s' d fun j => g (s.zdword a j) :=
  ⟨_, rfl, (DU.setZ s d fun l => op.sse.eval (s.zlane a l) n).congr fun j _ => hg _ _ (mod4_lt j)⟩

theorem z_rol (n : BitVec 8) (s : State) (d a : XReg) :
    ∃ s', exec (.zop (.vprold d a n)) s = some s' ∧ DU 16 s s' d fun j => (s.zdword a j).rotateLeft (n.toNat % 32) :=
  ⟨_, rfl, (DU.setZ s d fun l => rolDwords (s.zlane a l) n).congr fun j _ => dword_rolDwords _ _ (mod4_lt j)⟩

theorem z_mov (s : State) (d a : XReg) :
    ∃ s', exec (.zop (.vmovdqa64 d a)) s = some s' ∧ DU 16 s s' d fun j => s.zdword a j :=
  ⟨_, rfl, DU.setZ s d fun l => s.zlane a l⟩

theorem z_tern (n : BitVec 8) {g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hg : ∀ a b c : BitVec 128, ∀ i < 4, dword (ternlog a b c n) i = g (dword a i) (dword b i) (dword c i))
    (s : State) (d a b : XReg) :
    ∃ s', exec (.zop (.vpternlogd d a b n)) s = some s' ∧
      DU 16 s s' d fun j => g (s.zdword d j) (s.zdword a j) (s.zdword b j) :=
  ⟨_, rfl, (DU.setZ s d fun l => ternlog (s.zlane d l) (s.zlane a l) (s.zlane b l) n).congr fun j _ => hg _ _ _ _ (mod4_lt j)⟩

theorem dword_and (a b : BitVec 128) (i : Nat) : dword (XBinOp.eval .pand a b) i = dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [XBinOp.eval, dword, hj]

theorem dword_sar (a : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XShiftOp.eval .psrad a 31) i = (dword a i).sshiftRight 31 := by
  have e : XShiftOp.eval .psrad a 31 = ofDwords ((dword a 0).sshiftRight 31) ((dword a 1).sshiftRight 31)
      ((dword a 2).sshiftRight 31) ((dword a 3).sshiftRight 31) := rfl
  rw [e]
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem dword_tern96 (a b c : BitVec 128) (i : Nat) :
    dword (ternlog a b c 0x96) i = dword a i ^^^ dword b i ^^^ dword c i := by
  rw [ternlog_96]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [dword, hj]

theorem ternlog_ca (a b c : BitVec 128) : ternlog a b c 0xca = (a &&& b) ^^^ (~~~a &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ternlog_e8 (a b c : BitVec 128) : ternlog a b c 0xe8 = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem dword_ch (e f g : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (ternlog e f g 0xca) i = ch (dword e i) (dword f i) (dword g i) := by
  rw [ternlog_ca]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [ch, dword, hj, show 32 * i + j < 128 by omega_using [hi, hj]]

theorem dword_maj (a b c : BitVec 128) (i : Nat) : dword (ternlog a b c 0xe8) i = maj (dword a i) (dword b i) (dword c i) := by
  rw [ternlog_e8]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [maj, dword, hj]

theorem rol_ror (x : BitVec 32) {n : Nat} (h0 : 0 < n) (h : n < 32) : x.rotateLeft (32 - n) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 32 - n < 32 by omega_using [h0, h])]
  by_cases c : i < 32 - n
  · rw [ite_eq_left c, ite_eq_left c]; exact congrArg _ (by omega_using [c, h0, h])
  · rw [ite_eq_right c, ite_eq_right c]

/-- Two rotations and the third value's XOR. -/
theorem z3_ok {s : State} {d x : XReg} (hd : Nt d) (hx : Nt x) {i j : Nat} (hi : 0 < i ∧ i < 32) (hj : 0 < j ∧ j < 32)
    {third : Instr} {g : BitVec 32 → BitVec 32}
    (h : ∃ s', exec third s = some s' ∧ DU 16 s s' .xmm11 fun l => g (s.zdword x l)) :
    WP isa (.block (z3 d x i j third)) s fun s' => VU 16 s s' d fun l =>
      (s.zdword x l).rotateRight i ^^^ (s.zdword x l).rotateRight j ^^^ g (s.zdword x l) := by
  have e : ∀ {n : Nat}, 0 < n ∧ n < 32 → (BitVec.ofNat 8 (32 - n)).toNat % 32 = 32 - n := fun h => by
    rw [BitVec.toNat_ofNat]; omega_using [h]
  refine wp1 h fun s₁ u₁ => wp1 (z_rol _ s₁ .xmm10 x) fun s₂ u₂ => wp1 (z_rol _ s₂ d x) fun s₃ u₃ =>
    wp1 (z_tern 0x96 (g := fun a b c => a ^^^ b ^^^ c) (fun a b c i _ => dword_tern96 a b c i) s₃ d .xmm10 .xmm11) fun s₄ u₄ => WP.block_nil
      ⟨((u₁.toRest.trans u₂.toRest).trans u₃.toRest).trans u₄.toRest, fun l hl => ?_, fun r h₁ h₂ h₃ l hl => ?_⟩
  · rw [u₄.val l hl, u₃.val l hl, u₃.other _ (Ne.symm hd.1) l hl, u₃.other _ (Ne.symm hd.2) l hl, u₂.val l hl,
      u₂.other .xmm11 (by decide) l hl, u₂.other _ hx.1 l hl, u₁.other _ hx.2 l hl, u₁.val l hl, e hi, e hj,
      rol_ror _ hi.1 hi.2, rol_ror _ hj.1 hj.2, BitVec.xor_comm (BitVec.rotateRight _ j)]
  · rw [u₄.other r h₁ l hl, u₃.other r h₁ l hl, u₂.other r h₂ l hl, u₁.other r h₃ l hl]

/-- The loaded 512 bits' doublewords. -/
theorem dword_load512 (m : Mem) (a : Addr) {j : Nat} (hj : j < 16) :
    dword ((m.readW a 512).extractLsb' (128 * (j / 4)) 128) (j % 4) = m.readW (a + BitVec.ofNat 64 (4 * j)) 32 := by
  rw [dword_eq, extract_extract _ _ _ _ _ (by omega_using []), show 128 * (j / 4) + 32 * (j % 4) = 8 * (4 * j) by omega_using []]
  exact readW_extract m a (k := 4 * j) (n := 4) (by omega_using [hj])

theorem frame_store {m : Mem} {a : Addr} {w : Nat} (v : BitVec w) {n : Nat} (hw : w = 8 * n) :
    Frame [⟨a, n⟩] m (m.writeW a v) := by
  subst hw
  refine (Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_
  rw [show 8 * n / 8 = n by omega_using []]
  simp [Region.Contains]

theorem kTable_get {t : Nat} (ht : t < 64) : kTable.getD t 0 = K t ++ K t := by
  simp [kTable, List.getD_eq_getElem?_getD, ht]

theorem tblZ_low (ws : List (BitVec 64)) (o : Nat) : (tblZ ws o).setWidth 32 = (ws.getD o 0).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : ∀ j, 0 < j → ¬ 64 * j ≤ i := fun j hj => by omega_using [hi, hj]
  simp only [tblZ, List.range, List.range.loop, List.foldl, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [show i < 64 by omega_using [hi], show i < 128 by omega_using [hi], show i < 192 by omega_using [hi],
    show i < 256 by omega_using [hi], show i < 320 by omega_using [hi], show i < 384 by omega_using [hi],
    show i < 448 by omega_using [hi], show i < 512 by omega_using [hi]]

theorem low_app (x y : BitVec 32) : (x ++ y).setWidth 32 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

theorem dword_four (x : BitVec 32) {i : Nat} (hi : i < 4) : dword (ofDwords x x x x) i = x := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem at_off (s : State) (r : Reg) (o : Nat) : s.ea (Impl.Sha3.X86_64.at_ r o) = s.gpr r + BitVec.ofNat 64 o := by
  simp only [State.ea, Impl.Sha3.X86_64.at_, BitVec.ofInt_natCast]

/-- The address of the constants `o` bytes after those that `rax` points at. -/
theorem ea_kAt (s : State) {a : Nat} (o : Nat) (h : s.gpr .rax = BitVec.ofNat 64 a) : s.ea (kAt o) = s.gpr .r9 + BitVec.ofNat 64 (a + o) := by
  have e : BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o := BitVec.ofInt_natCast ..
  simp only [State.ea, kAt, h, e, BitVec.mul_one, Offset.add_add]

theorem avx512_ok : Ok avx512 where
  hG := Or.inl rfl
  load {s d m a} ha hin := wpv ⟨_, by
      simp only [avx512, exec, State.load512, ha]
      rw [ite_eq_left (show InRegions (s.rd ++ s.wr) a 64 from hin)]; rfl,
    (DU.setZ s d fun l => (s.mem.readW a 512).extractLsb' (128 * l) 128).congr fun j hj => dword_load512 _ _ hj⟩
  store {s r m a} ha hin := WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW a (s.zmm r)), by
      simp only [avx512, exec, State.store512_eq, ha]; exact ite_eq_left hin,
    WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, frame_store _ rfl, fun j hj => by
      rw [State.setMem_mem, readW_writeW_inside (k := 4 * j) (n := 4) _ _ _ (by have : j < 16 := hj; omega_using [this]) (by decide),
        State.zdword, ← State.zmm_extract s r (by have : j < 16 := hj; omega_using [this]) (mod4_lt j),
        show 8 * (16 * (j / 4) + 4 * (j % 4)) = 8 * (4 * j) by omega_using []]⟩⟩
  bcst {s d m a} ha hin := wpv ⟨_, by
      simp only [avx512, exec, State.load32, ha]
      rw [ite_eq_left (show InRegions (s.rd ++ s.wr) a _ from hin)]; rfl,
    (DU.setZ s d fun _ => ofDwords (s.mem.readW a 32) (s.mem.readW a 32) (s.mem.readW a 32) (s.mem.readW a 32)).congr
      fun j _ => dword_four _ (mod4_lt j)⟩
  hkb := by decide
  kload {s d t' j} ht hr hx := by
    obtain ⟨t, e⟩ : ∃ t, t = 16 * j + t' := ⟨_, rfl⟩
    rw [← e] at ht ⊢
    have ho : (s.ea (kAt (8 * t')) - s.gpr .r9).toNat = 8 * t := by
      rw [ea_kAt s _ hx, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; show (16 * 8 * j + 8 * t') % _ = _; omega_using [ht, e]
    refine wpv ⟨_, by
      simp only [avx512, exec]
      rw [show s.gpr (kAt (8 * t')).base = s.gpr .r9 from rfl, ho]
      exact ite_eq_left ⟨hr, by omega_using [], by
        rw [kTable, List.length_map, List.length_range]; show 8 * t / 8 + (4 + 7) / 8 ≤ 64; omega_using [ht], Nat.mod_one _⟩, ?_⟩
    refine (DU.setZ s d fun _ => _).congr fun j _ => ?_
    refine (dword_four _ (mod4_lt j)).trans ?_
    rw [show 8 * t / 8 = t by omega_using []]
    show (((tblZ kTable t).setWidth 32).setWidth 512).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, tblZ_low, kTable_get ht, low_app]
  add := wpv (z_bin .vpaddd (g := (· + ·)) (fun a b i hi => dword_paddd a b hi) _ _ _ _)
  xor := wpv (z_bin .vpxord (g := (· ^^^ ·)) (fun a b i _ => dword_pxor a b i) _ _ _ _)
  and := wpv (z_bin .vpandq (g := (· &&& ·)) (fun a b i _ => dword_and a b i) _ _ _ _)
  or := wpv (z_bin .vporq (g := (· ||| ·)) (fun a b i _ => dword_por a b i) _ _ _ _)
  shl := wpv (z_shift .vpslld 16 (g := (· <<< 16)) (fun a i hi => dword_pslld a 16 (by decide) hi) _ _ _)
  shr := wpv (z_shift .vpsrld 16 (g := (· >>> 16)) (fun a i hi => dword_psrld a 16 (by decide) hi) _ _ _)
  sar := wpv (z_shift .vpsrad 31 (g := (·.sshiftRight 31)) (fun a i hi => dword_sar a hi) _ _ _)
  bsig0 {s d x} hd hx := z3_ok hd hx (by decide) (by decide) (g := fun w => w.rotateRight 22) (by
    obtain ⟨s', e, u⟩ := z_rol 10 s .xmm11 x
    exact ⟨s', e, u.congr fun j _ => rol_ror (n := 22) _ (by decide) (by decide)⟩)
  bsig1 {s d x} hd hx := z3_ok hd hx (by decide) (by decide) (g := fun w => w.rotateRight 25) (by
    obtain ⟨s', e, u⟩ := z_rol 7 s .xmm11 x
    exact ⟨s', e, u.congr fun j _ => rol_ror (n := 25) _ (by decide) (by decide)⟩)
  ssig0 {s d x} hd hx := z3_ok hd hx (by decide) (by decide) (g := fun w => w >>> 3)
    (z_shift .vpsrld 3 (g := (· >>> 3)) (fun a i hi => dword_psrld a 3 (by decide) hi) s .xmm11 x)
  ssig1 {s d x} hd hx := z3_ok hd hx (by decide) (by decide) (g := fun w => w >>> 10)
    (z_shift .vpsrld 10 (g := (· >>> 10)) (fun a i hi => dword_psrld a 10 (by decide) hi) s .xmm11 x)
  ch {s d e f g} _ _ _ _ hf hg := wp1 (z_mov s d e) fun s₁ u₁ =>
    wp1 (z_tern 0xca (g := ch) (fun a b c i hi => dword_ch a b c hi) s₁ d f g) fun s₂ u₂ => WP.block_nil
      ⟨u₁.toRest.trans u₂.toRest, fun j hj => by
        rw [u₂.val j hj, u₁.val j hj, u₁.other _ (Ne.symm hf) j hj, u₁.other _ (Ne.symm hg) j hj],
        fun r h _ _ j hj => by rw [u₂.other r h j hj, u₁.other r h j hj]⟩
  maj {s d a b c} _ _ _ _ hb hc := wp1 (z_mov s d a) fun s₁ u₁ =>
    wp1 (z_tern 0xe8 (g := maj) (fun a b c i _ => dword_maj a b c i) s₁ d b c) fun s₂ u₂ => WP.block_nil
      ⟨u₁.toRest.trans u₂.toRest, fun j hj => by
        rw [u₂.val j hj, u₁.val j hj, u₁.other _ (Ne.symm hb) j hj, u₁.other _ (Ne.symm hc) j hj],
        fun r h _ _ j hj => by rw [u₂.other r h j hj, u₁.other r h j hj]⟩

/-! ## AVX2 -/

theorem zd_lane (s : State) (r : XReg) {j : Nat} (hj : j < 8) : s.zdword r j = dword (s.lane r (j / 4)) (j % 4) := by
  rw [State.zdword, State.zlane, ite_eq_left (by omega_using [hj])]

theorem DU.setV (s : State) (d : XReg) (f : Nat → BitVec 128) :
    DU 8 s (s.setV .l256 d (f 0) (f 1)) d fun j => dword (f (j / 4)) (j % 4) :=
  ⟨⟨State.setV_gpr .., State.setV_mem .., State.setV_rd .., State.setV_wr .., rfl⟩,
    fun j hj => by
      rw [zd_lane _ _ hj, State.lane_setV256, ite_eq_left rfl]
      rcases (by omega_using [hj] : j / 4 = 0 ∨ j / 4 = 1) with h | h <;> rw [h] <;> rfl,
    fun r hr j hj => by rw [zd_lane _ _ hj, zd_lane _ _ hj, State.lane_setV256, ite_eq_right hr]⟩

theorem y_bin (op : VBinOp) {g : BitVec 32 → BitVec 32 → BitVec 32}
    (hg : ∀ a b : BitVec 128, ∀ i < 4, dword (op.sse.eval a b) i = g (dword a i) (dword b i)) (s : State) (d a b : XReg) :
    ∃ s', exec (v2 op d a b) s = some s' ∧ DU 8 s s' d fun j => g (s.zdword a j) (s.zdword b j) :=
  ⟨_, rfl, (DU.setV s d fun l => op.sse.eval (s.lane a l) (s.lane b l)).congr fun j hj => by
    rw [zd_lane _ _ hj, zd_lane _ _ hj]; exact hg _ _ _ (mod4_lt j)⟩

theorem y_shift (op : XShiftOp) (n : Nat) {g : BitVec 32 → BitVec 32}
    (hg : ∀ a : BitVec 128, ∀ i < 4, dword (op.eval a (BitVec.ofNat 8 n)) i = g (dword a i)) (s : State) (d a : XReg) :
    ∃ s', exec (s2 op d a n) s = some s' ∧ DU 8 s s' d fun j => g (s.zdword a j) :=
  ⟨_, rfl, (DU.setV s d fun l => op.eval (s.lane a l) (BitVec.ofNat 8 n)).congr fun j hj => by
    rw [zd_lane _ _ hj]; exact hg _ _ (mod4_lt j)⟩

theorem toNat8 {n : Nat} (h : n < 32) : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [h]

theorem y_shl {n : Nat} (h : n < 32) (s : State) (d a : XReg) :
    ∃ s', exec (s2 .pslld d a n) s = some s' ∧ DU 8 s s' d fun j => s.zdword a j <<< n :=
  y_shift .pslld n (g := (· <<< n)) (fun a i hi => by rw [dword_pslld a _ (by rw [toNat8 h]; exact h) hi, toNat8 h]) s d a

theorem y_shr {n : Nat} (h : n < 32) (s : State) (d a : XReg) :
    ∃ s', exec (s2 .psrld d a n) s = some s' ∧ DU 8 s s' d fun j => s.zdword a j >>> n :=
  y_shift .psrld n (g := (· >>> n)) (fun a i hi => by rw [dword_psrld a _ (by rw [toNat8 h]; exact h) hi, toNat8 h]) s d a

theorem y_xor (s : State) (d a b : XReg) :
    ∃ s', exec (v2 .vpxor d a b) s = some s' ∧ DU 8 s s' d fun j => s.zdword a j ^^^ s.zdword b j :=
  y_bin .vpxor (g := (· ^^^ ·)) (fun a b i _ => dword_pxor a b i) s d a b

theorem shr_shl (x : BitVec 32) {n : Nat} (_ : 0 < n) (h : n < 32) : x >>> n ^^^ x <<< (32 - n) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h]
  by_cases c : i < 32 - n
  · simp [c]
  · have : 32 ≤ n + i := by omega_using [c]
    simp [c, hi, BitVec.getLsbD_of_ge x _ this]

/-- The first two rotations of `y3`, before the third value. -/
theorem y3_front {s : State} {x : XReg} (hx : Nt x) {i j : Nat} (hi : 0 < i ∧ i < 32) (hj : 0 < j ∧ j < 32)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Rest s s' → (∀ l < 8, s'.zdword .xmm10 l = (s.zdword x l).rotateRight i ^^^ (s.zdword x l).rotateRight j) →
      (∀ r, r ≠ .xmm10 → r ≠ .xmm11 → ∀ l < 8, s'.zdword r l = s.zdword r l) → WP isa (.block is) s' Q) :
    WP isa (.block ([s2 .psrld .xmm10 x i, s2 .pslld .xmm11 x (32 - i), v2 .vpxor .xmm10 .xmm10 .xmm11, s2 .psrld .xmm11 x j,
      v2 .vpxor .xmm10 .xmm10 .xmm11, s2 .pslld .xmm11 x (32 - j), v2 .vpxor .xmm10 .xmm10 .xmm11] ++ is)) s Q := by
  refine wp1 (y_shr hi.2 s _ x) fun s₁ u₁ => wp1 (y_shl (n := 32 - i) (by omega_using [hi]) s₁ _ x) fun s₂ u₂ =>
    wp1 (y_xor s₂ _ _ _) fun s₃ u₃ => wp1 (y_shr hj.2 s₃ _ x) fun s₄ u₄ => wp1 (y_xor s₄ _ _ _) fun s₅ u₅ =>
    wp1 (y_shl (n := 32 - j) (by omega_using [hj]) s₅ _ x) fun s₆ u₆ => wp1 (y_xor s₆ _ _ _) fun s₇ u₇ =>
    k s₇ ((((((u₁.toRest.trans u₂.toRest).trans u₃.toRest).trans u₄.toRest).trans u₅.toRest).trans u₆.toRest).trans u₇.toRest)
      (fun l hl => ?_) fun r h₁ h₂ l hl => ?_
  · rw [u₇.val l hl, u₆.val l hl, u₆.other .xmm10 (by decide) l hl, u₅.val l hl, u₅.other _ hx.1 l hl, u₄.val l hl,
      u₄.other .xmm10 (by decide) l hl, u₄.other _ hx.2 l hl, u₃.val l hl, u₃.other _ hx.1 l hl, u₂.val l hl,
      u₂.other .xmm10 (by decide) l hl, u₂.other _ hx.2 l hl, u₁.val l hl, u₁.other _ hx.1 l hl,
      shr_shl _ hi.1 hi.2, BitVec.xor_assoc, shr_shl _ hj.1 hj.2]
  · rw [u₇.other r h₁ l hl, u₆.other r h₂ l hl, u₅.other r h₁ l hl, u₄.other r h₂ l hl, u₃.other r h₁ l hl,
      u₂.other r h₂ l hl, u₁.other r h₁ l hl]

theorem y3_rot {s : State} {d x : XReg} (hd : Nt d) (hx : Nt x) {i j k : Nat} (hi : 0 < i ∧ i < 32) (hj : 0 < j ∧ j < 32)
    (hk : 0 < k ∧ k < 32) : WP isa (.block (y3 d x i j k true)) s fun s' => VU 8 s s' d fun l =>
      (s.zdword x l).rotateRight i ^^^ (s.zdword x l).rotateRight j ^^^ (s.zdword x l).rotateRight k := by
  rw [y3, List.append_assoc]
  refine y3_front hx hi hj fun s₁ r₁ v₁ o₁ => wp1 (y_shl (n := 32 - k) (by omega_using [hk]) s₁ _ x) fun s₂ u₂ =>
    wp1 (y_xor s₂ _ _ _) fun s₃ u₃ => wp1 (y_shr hk.2 s₃ d x) fun s₄ u₄ => wp1 (y_xor s₄ _ _ _) fun s₅ u₅ => WP.block_nil
      ⟨(((r₁.trans u₂.toRest).trans u₃.toRest).trans u₄.toRest).trans u₅.toRest, fun l hl => ?_, fun r h₁ h₂ h₃ l hl => ?_⟩
  · rw [u₅.val l hl, u₄.val l hl, u₄.other _ (Ne.symm hd.1) l hl, u₃.val l hl, u₃.other _ hx.1 l hl, u₂.val l hl,
      u₂.other .xmm10 (by decide) l hl, u₂.other _ hx.2 l hl, v₁ l hl, o₁ x hx.1 hx.2 l hl, ← shr_shl _ hk.1 hk.2]
    ac_rfl
  · rw [u₅.other r h₁ l hl, u₄.other r h₁ l hl, u₃.other r h₂ l hl, u₂.other r h₃ l hl, o₁ r h₂ h₃ l hl]

theorem y3_shr {s : State} {d x : XReg} (hd : Nt d) (hx : Nt x) {i j k : Nat} (hi : 0 < i ∧ i < 32) (hj : 0 < j ∧ j < 32)
    (hk : k < 32) : WP isa (.block (y3 d x i j k false)) s fun s' => VU 8 s s' d fun l =>
      (s.zdword x l).rotateRight i ^^^ (s.zdword x l).rotateRight j ^^^ s.zdword x l >>> k := by
  rw [y3, List.append_assoc]
  refine y3_front hx hi hj fun s₁ r₁ v₁ o₁ => wp1 (y_shr hk s₁ d x) fun s₂ u₂ => wp1 (y_xor s₂ _ _ _) fun s₃ u₃ => WP.block_nil
      ⟨(r₁.trans u₂.toRest).trans u₃.toRest, fun l hl => ?_, fun r h₁ h₂ h₃ l hl => ?_⟩
  · rw [u₃.val l hl, u₂.val l hl, u₂.other _ (Ne.symm hd.1) l hl, v₁ l hl, o₁ x hx.1 hx.2 l hl, BitVec.xor_comm]
  · rw [u₃.other r h₁ l hl, u₂.other r h₁ l hl, o₁ r h₂ h₃ l hl]

theorem kTable2_get {t i : Nat} (ht : t < 64) (hi : i < 4) : kTable2.getD (4 * t + i) 0 = K t ++ K t := by
  simp [kTable2, List.getD_eq_getElem?_getD, show 4 * t + i < 256 by omega_using [ht, hi], show (4 * t + i) / 4 = t by omega_using [hi]]

theorem getLsbD_double {w : Nat} (x : BitVec w) {i : Nat} (h : i < w + w) : (x ++ x).getLsbD i = x.getLsbD (i % w) := by
  rw [BitVec.getLsbD_append]
  by_cases c : i < w
  · rw [ite_eq_left c, Nat.mod_eq_of_lt c]
  · rw [ite_eq_right c, Nat.mod_eq_sub_mod (Nat.le_of_not_lt c), Nat.mod_eq_of_lt (by omega_using [h, c])]

theorem dword_kk (x : BitVec 32) {i : Nat} (hi : i < 4) : dword ((x ++ x) ++ (x ++ x) : BitVec 128) i = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_dword, decide_eq_true hj, Bool.true_and, getLsbD_double (w := 64) _ (by omega_using [hi, hj]),
    getLsbD_double (w := 32) _ (by omega_using []), show (32 * i + j) % 64 % 32 = j by omega_using [hj]]

theorem avx2_ok : Ok avx2 where
  hG := Or.inr rfl
  load {s d m a} ha hin := wpv ⟨_, by
      simp only [avx2, exec, State.load256, ha]
      rw [ite_eq_left (show InRegions (s.rd ++ s.wr) a 32 from hin)]; rfl,
    (DU.setV s d fun l => if l = 0 then (s.mem.readW a 256).extractLsb' 0 128 else (s.mem.readW a 256).extractLsb' 128 128).congr
      fun j hj => by
        have hj : j < 8 := hj
        rw [dword_load256 _ _ (by omega_using [hj]) (mod4_lt j), show 16 * (j / 4) + 4 * (j % 4) = 4 * j by omega_using []]⟩
  store {s r m a} ha hin := WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW a (s.ymm r)), by
      simp only [avx2, exec, State.store256_eq, ha]; exact ite_eq_left hin,
    WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, frame_store _ rfl, fun j hj => by
      have hj : j < 8 := hj
      rw [State.setMem_mem, readW_writeW_inside (k := 4 * j) (n := 4) _ _ _ (by omega_using [hj]) (by decide),
        zd_lane _ _ hj, ← extract_ymm s r (by omega_using [hj]) (mod4_lt j),
        show 8 * (16 * (j / 4) + 4 * (j % 4)) = 8 * (4 * j) by omega_using []]⟩⟩
  bcst {s d m a} ha hin := wpv ⟨_, by
      simp only [avx2, exec, State.load32, ha]
      rw [ite_eq_left (show InRegions (s.rd ++ s.wr) a _ from hin)]; rfl,
    (DU.setV s d fun _ => ofDwords (s.mem.readW a 32) (s.mem.readW a 32) (s.mem.readW a 32) (s.mem.readW a 32)).congr
      fun j _ => dword_four _ (mod4_lt j)⟩
  hkb := by decide
  kload {s d t' j} ht hr hx := by
    obtain ⟨t, e⟩ : ∃ t, t = 16 * j + t' := ⟨_, rfl⟩
    rw [← e] at ht ⊢
    have ho : (s.ea (kAt (32 * t')) - s.gpr .r9).toNat = 32 * t := by
      rw [ea_kAt s _ hx, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; show (16 * 32 * j + 32 * t') % _ = _; omega_using [ht, e]
    refine wpv ⟨_, by
      simp only [avx2, exec]
      rw [show s.gpr (kAt (32 * t')).base = s.gpr .r9 from rfl, ho, show 32 * t / 8 = 4 * t by omega_using []]
      exact ite_eq_left ⟨hr, by omega_using [], by
        rw [kTable2, List.length_map, List.length_range]; omega_using [ht]⟩, ?_⟩
    refine (DU.setV s d fun l => kTable2.getD (4 * t + (2 * l + 1)) 0 ++ kTable2.getD (4 * t + 2 * l) 0).congr fun j hj => ?_
    have hj : j < 8 := hj
    rw [kTable2_get ht (by omega_using [hj]), kTable2_get ht (by omega_using [hj]), dword_kk _ (mod4_lt j)]
  add := wpv (y_bin .vpaddd (g := (· + ·)) (fun a b i hi => dword_paddd a b hi) _ _ _ _)
  xor := wpv (y_xor _ _ _ _)
  and := wpv (y_bin .vpand (g := (· &&& ·)) (fun a b i _ => dword_and a b i) _ _ _ _)
  or := wpv (y_bin .vpor (g := (· ||| ·)) (fun a b i _ => dword_por a b i) _ _ _ _)
  shl := wpv (y_shl (by decide) _ _ _)
  shr := wpv (y_shr (by decide) _ _ _)
  sar := wpv (y_shift .psrad 31 (g := (·.sshiftRight 31)) (fun a i hi => dword_sar a hi) _ _ _)
  bsig0 hd hx := y3_rot hd hx (by decide) (by decide) (by decide)
  bsig1 hd hx := y3_rot hd hx (by decide) (by decide) (by decide)
  ssig0 hd hx := y3_shr hd hx (by decide) (by decide) (by decide)
  ssig1 hd hx := y3_shr hd hx (by decide) (by decide) (by decide)
  ch {s d e f g} _ he _ hg _ _ := wp1 (y_xor s .xmm10 f g) fun s₁ u₁ =>
    wp1 (y_bin .vpand (g := (· &&& ·)) (fun a b i _ => dword_and a b i) s₁ .xmm10 .xmm10 e) fun s₂ u₂ =>
    wp1 (y_xor s₂ d .xmm10 g) fun s₃ u₃ => WP.block_nil
      ⟨(u₁.toRest.trans u₂.toRest).trans u₃.toRest, fun j hj => by
        rw [u₃.val j hj, u₂.val j hj, u₂.other _ hg.1 j hj, u₁.val j hj, u₁.other _ he.1 j hj, u₁.other _ hg.1 j hj, Proof.Sha256.ch_eq],
        fun r h h' _ j hj => by rw [u₃.other r h j hj, u₂.other r h' j hj, u₁.other r h' j hj]⟩
  maj {s d a b c} _ ha hb hc _ _ := wp1 (y_bin .vpor (g := (· ||| ·)) (fun a b i _ => dword_por a b i) s .xmm10 a b) fun s₁ u₁ =>
    wp1 (y_bin .vpand (g := (· &&& ·)) (fun a b i _ => dword_and a b i) s₁ .xmm10 .xmm10 c) fun s₂ u₂ =>
    wp1 (y_bin .vpand (g := (· &&& ·)) (fun a b i _ => dword_and a b i) s₂ .xmm11 a b) fun s₃ u₃ =>
    wp1 (y_bin .vpor (g := (· ||| ·)) (fun a b i _ => dword_por a b i) s₃ d .xmm10 .xmm11) fun s₄ u₄ => WP.block_nil
      ⟨((u₁.toRest.trans u₂.toRest).trans u₃.toRest).trans u₄.toRest, fun j hj => by
        rw [u₄.val j hj, u₃.val j hj, u₃.other .xmm10 (by decide) j hj, u₂.val j hj, u₂.other _ ha.1 j hj, u₂.other _ hb.1 j hj,
          u₁.val j hj, u₁.other _ ha.1 j hj, u₁.other _ hb.1 j hj, u₁.other _ hc.1 j hj, Proof.Sha256.maj_eq],
        fun r h h' h'' j hj => by rw [u₄.other r h j hj, u₃.other r h'' j hj, u₂.other r h' j hj, u₁.other r h' j hj]⟩

end VG.Proof.SlhDsa.X86_64.WotsSha2
