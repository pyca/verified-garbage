module

public import VerifiedGarbage.Proof.Fe48.X86_64.Halves
public import VerifiedGarbage.Impl.Fe48.X86_64.HalfC
public import VerifiedGarbage.Proof.Fe48.X86_64.FldL
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith

-- separate module: eight-lane code of any field, apart from P-384's steps

/-!
# Eight-lane field code as two copies of four-lane code

What code on `zmm` registers does in each half of the registers and of the slots, as four-lane code (`flatP_ok`), and steps
of such code on field elements, checked by the kernel (`Rel`, `linF`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.HalfC

/-!
## Eight-lane code whose halves are two copies of four-lane code

What code on `zmm` registers does in half `h` of the registers and of the slots is what the straight-line code on `ymm`
registers that `flatP` (`Impl/Fe48/X86_64/HalfC.lean`) reads from it does in a state of its own (`zv`, `flatP_ok`): there
each slot's row has 32 bytes, each constant that the real code broadcasts is a row of four copies, and no general
register changes, since the real code's pointers are known (`At`).
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Wide (ofs_off' off_ofs readW_congr2 half_app cat4 half_read narO narO_ok wr_unch view view_set)
open VG.Proof.Fe48.X86_64.Halves (hs hs_slot off_sub Sym sym17 mask_half eQ)
open VG.Impl.Fe48.X86_64.HalfC
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-! ## The memory of a half -/

/-- Where the constants are that a half has from offset `o ≥ 2848` of its slots on: eight rows of the multiple of the prime, and
from byte 8192 on the products' constants. -/
def zk (o : Nat) : Nat :=
  if o < 3104 then 304 + 8 * ((o - 2848) / 32) + o % 8 else if o < 9280 then 8 * ((o - 8192) / 32) + o % 8 else 272 + o % 32

/-- Half `h` of the memory at offset `o` from its slots: the slots in the first 2848 bytes, then the constants, which are at
`kb`. -/
def za (base kb : Addr) (h o : Nat) : Addr := if o < 2848 then off base (1088 + hs h o) else off kb (zk o)

def zmem (base kb : Addr) (h : Nat) (m : Mem) : Mem := fun x => m (za base kb h (ofs (off base 1088) x))

variable {base kb : Addr} {h : Nat}

theorem zmem_off {m : Mem} {o : Nat} (ho : o < 2 ^ 64) : zmem base kb h m (off (off base 1088) o) = m (za base kb h o) := by
  unfold zmem; rw [ofs_off' _ ho]

theorem off_off (b : Addr) (x y : Nat) : off (off b x) y = off b (x + y) := by
  simp only [off, Offset.add_add]

theorem off_add (b : Addr) (x y : Nat) : off b x + BitVec.ofNat 64 y = off b (x + y) := by
  simp only [off, Offset.add_add]

/-- A row of a slot. -/
theorem zmem_slot {m : Mem} {v : Nat} (hv : v % 32 = 0) (hvW : v + 32 ≤ 2848) :
    (zmem base kb h m).readW (off (off base 1088) v) 256 = m.readW (off base (1088 + 2 * v + 32 * h)) 256 :=
  readW_congr2 fun i hi => by
    rw [off_add, off_add, zmem_off (by omega)]
    unfold za
    rw [ite_eq_left (by omega), hs_slot hv (by omega)]
    congr 2; omega

/-- A row of 32 bytes for both halves. -/
theorem zmem_pat {m : Mem} : (zmem base kb h m).readW (off (off base 1088) 9280) 256 = m.readW (off kb 272) 256 :=
  readW_congr2 fun i hi => by
    rw [off_add, off_add, zmem_off (by omega)]
    unfold za zk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2; omega

/-- A row of four copies of a word. -/
theorem read_rep {m m' : Mem} {a b : Addr} (H : ∀ i < 32, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 (i % 8))) :
    m.readW a 256 = (m'.readW b 64 ++ m'.readW b 64) ++ (m'.readW b 64 ++ m'.readW b 64) := by
  apply qword256_ext; intro k hk
  have e1 : qword256 (m.readW a 256) k = m'.readW b 64 := by
    unfold qword256
    have := readW_extract m a (w := 256) (k := 8 * k) (n := 8) (by omega)
    rw [← Nat.mul_assoc] at this
    refine this.trans (readW_congr2 fun i hi => ?_)
    rw [Offset.add_add, H _ (by omega)]
    congr 3; omega
  rw [e1]
  have E := Halves.ext_app (m'.readW b 64 ++ m'.readW b 64) (m'.readW b 64 ++ m'.readW b 64)
  rw [Halves.qword_app0, Halves.qword_app1] at E
  rcases cases4 hk with rfl | rfl | rfl | rfl
  · exact E.1.symm
  · exact E.2.1.symm
  · exact E.2.2.1.symm
  · exact E.2.2.2.symm

theorem zmem_cst {m : Mem} {i : Nat} (hi : i < 34) : (zmem base kb h m).readW (off (off base 1088) (8192 + 32 * i)) 256 =
    (m.readW (off kb (8 * i)) 64 ++ m.readW (off kb (8 * i)) 64) ++
      (m.readW (off kb (8 * i)) 64 ++ m.readW (off kb (8 * i)) 64) :=
  read_rep fun j hj => by
    rw [off_add, off_add, zmem_off (by omega)]
    unfold za zk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega

theorem zmem_bias {m : Mem} {i : Nat} (hi : i < 8) : (zmem base kb h m).readW (off (off base 1088) (2848 + 32 * i)) 256 =
    (m.readW (off kb (304 + 8 * i)) 64 ++ m.readW (off kb (304 + 8 * i)) 64) ++
      (m.readW (off kb (304 + 8 * i)) 64 ++ m.readW (off kb (304 + 8 * i)) 64) :=
  read_rep fun j hj => by
    rw [off_add, off_add, zmem_off (by omega)]
    unfold za zk
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega

/-- The constants, of 368 bytes, are apart from the working space. -/
abbrev Apart (base kb : Addr) : Prop := ∀ i < 368, 6784 ≤ ofs base (off kb i)

theorem zk_lt {o : Nat} (ho : 2848 ≤ o) : zk o < 368 := by
  unfold zk
  split
  · omega
  · split <;> omega

/-- A half of a store to a row. -/
theorem zmem_write {m : Mem} {v : Nat} (hv : v % 32 = 0) (hvW : v + 32 ≤ 2848) (hh : h < 2) (hk : Apart base kb) (V : BitVec 512) :
    zmem base kb h (m.writeW (off base (1088 + 2 * v)) V) = (zmem base kb h m).writeW (off (off base 1088) v) (V.extractLsb' (256 * h) 256) := by
  funext x
  have hx : x = off (off base 1088) (ofs (off base 1088) x) := (off_ofs _ x).symm
  have hlt : ofs (off base 1088) x < 2 ^ 64 := (x - off base 1088).isLt
  generalize ofs (off base 1088) x = o at hx hlt
  subst hx
  by_cases hin : v ≤ o ∧ o < v + 32
  · have e1 := writeW_byte (zmem base kb h m) (off (off base 1088) v) (V.extractLsb' (256 * h) 256) (k := o - v) (by omega) (by omega)
    rw [off_add, show v + (o - v) = o by omega] at e1
    rw [e1, zmem_off hlt]
    have e2 := writeW_byte m (off base (1088 + 2 * v)) V (k := 32 * h + (o - v)) (by omega) (by omega)
    rw [off_add] at e2
    rw [show za base kb h o = off base (1088 + 2 * v + (32 * h + (o - v))) by
      unfold za hs; rw [ite_eq_left (by omega)]; congr 1; omega]
    refine e2.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [show 256 * h + (8 * (o - v) + i) = 8 * (32 * h + (o - v)) + i by omega]
    have : 8 * (o - v) + i < 256 := by omega
    simp only [this, decide_true, Bool.true_and]
  · rw [writeW_byte_off _ _ _ _ (by rw [off_sub hlt (by omega)]; omega), zmem_off hlt, zmem_off hlt]
    by_cases ho : o < 2848
    · unfold za hs
      rw [ite_eq_left ho, writeW_byte_off _ _ _ _ (by rw [off_sub (by omega) (by omega)]; omega)]
    · have := hk _ (zk_lt (o := o) (by omega))
      have hl : ofs base (off kb (zk o)) < 2 ^ 64 := BitVec.isLt _
      unfold za
      rw [ite_eq_right ho, ← off_ofs base (off kb (zk o)), writeW_byte_off _ _ _ _ (by rw [off_sub hl (by omega)]; omega)]

/-! ## The state of a half -/

/-- Half `h` of the state. -/
def zv (base kb : Addr) (h : Nat) (s : State) : State :=
  { view ⟨0, 0, 0, 0⟩ base h s with
    gpr := fun r => if r = .rdi then off base 1088 else if r = .r10 then off (off base 1088) 8192 else 0
    kreg := fun k => s.kreg k &&& 15
    cf := none, zf := none, sf := none, of := none
    mem := zmem base kb h s.mem
    rd := [⟨off (off base 1088) 8192, 1120⟩]
    wr := [⟨off base 1088, 3104⟩] }

/-- A register's value. -/
def Val.ev (base : Addr) : Val → BitVec 64
  | .ptr o => off base o
  | .num n => BitVec.ofNat 64 n

/-- What is known in a state. -/
structure At (base kb : Addr) (e : Regs) (s : State) : Prop where
  scr : Scr s base 6784
  r10 : s.gpr .r10 = kb
  krd : ∀ i n, i + n ≤ 368 → InRegions s.rd (off kb i) n
  kap : Apart base kb
  rs : ∀ r v, getV e r = some v → s.gpr r = Val.ev base v
  sym : ∀ k, k ≠ .k0 → k ≠ .k7 → Sym (s.kreg k)

/-- What the code keeps. -/
structure Fr (base : Addr) (s t : State) : Prop where
  keep : KeepRegs chg s t
  kreg : t.kreg = s.kreg
  mem : Unch base [(1088, 5696)] s.mem t.mem

theorem Fr.refl (s : State) : Fr base s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _⟩
theorem Fr.trans {s t u : State} (a : Fr base s t) (b : Fr base t u) : Fr base s u :=
  ⟨⟨fun r hr => (b.keep.gpr r hr).trans (a.keep.gpr r hr), b.keep.rd.trans a.keep.rd, b.keep.wr.trans a.keep.wr⟩, b.kreg.trans a.kreg,
    (a.mem.trans b.mem).mono (by simp)⟩

theorem zv_vy (s : State) (r : VReg) : (zv base kb h s).vy r = s.vz r (2 * h + 1) ++ s.vz r (2 * h) := by cases r <;> rfl

theorem zv_exec (hh : h < 2) {s s' : State} {d : VReg} (L : Nat → BitVec 128) {v : BitVec 256}
    (e : s' = s.setVz d (L 0) (L 1) (L 2) (L 3)) (ev : L (2 * h + 1) ++ L (2 * h) = v) :
    zv base kb h s' = (zv base kb h s).setVy d v := by
  have := view_set (g := ⟨0, 0, 0, 0⟩) (base := base) hh s d L
  subst e; subst ev
  unfold zv; rw [this]
  cases d <;> rfl

theorem At.setVz {e : Regs} {s : State} (hs : At base kb e s) (d : VReg) (a b c f : BitVec 128) : At base kb e (s.setVz d a b c f) := by
  cases d <;> exact ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.r10, hs.krd, hs.kap, hs.rs, hs.sym⟩

theorem Fr.setVz (s : State) (d : VReg) (a b c f : BitVec 128) : Fr base s (s.setVz d a b c f) := by
  cases d <;> exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _⟩

/-- What one instruction does. -/
def Step1 (base kb : Addr) (e : Regs) (i j : Instr) (s : State) : Prop :=
  ∃ t, exec i s = some t ∧ At base kb e t ∧ Fr base s t ∧ t.gpr = s.gpr ∧ ∀ h < 2, exec j (zv base kb h s) = some (zv base kb h t)

theorem step_vz {e : Regs} {i j : Instr} {s : State} (hs : At base kb e s) (d : VReg) (L : Nat → BitVec 128) (v : Nat → BitVec 256)
    (e1 : exec i s = some (s.setVz d (L 0) (L 1) (L 2) (L 3))) (ev : ∀ h < 2, L (2 * h + 1) ++ L (2 * h) = v h)
    (e2 : ∀ h < 2, exec j (zv base kb h s) = some ((zv base kb h s).setVy d (v h))) : Step1 base kb e i j s :=
  ⟨_, e1, hs.setVz _ _ _ _ _, .setVz _ _ _ _ _ _, by cases d <;> rfl, fun h hh => (e2 h hh).trans
    (congrArg some (zv_exec hh L rfl (ev h hh)).symm)⟩

/-! ## Operands -/

theorem baseO_ok {e : Regs} {s : State} (hs : At base kb e s) {r : Reg} {o : Nat} (hb : baseO e r = some o) : s.gpr r = off base o := by
  unfold baseO at hb
  split at hb
  · rename_i hr; subst hr; cases hb; rw [hs.scr.rdi]; exact (BitVec.add_zero _).symm
  · split at hb
    · rename_i h1; cases hb; exact hs.rs _ _ h1
    · cases hb

theorem ea_idx {e : Regs} {s : State} (hs : At base kb e s) {m : MemOp} {i : Nat} (h3 : idxO e m = some i) :
    s.ea m = s.gpr m.base + BitVec.ofNat 64 i + BitVec.ofInt 64 m.disp := by
  unfold idxO at h3; unfold State.ea
  split at h3
  · rename_i hi; cases h3; rw [hi]; dsimp only; exact congrArg (· + _) (BitVec.add_zero _).symm
  · rename_i j hi
    split at h3
    · rename_i n hn; cases h3; rw [hi]; dsimp only
      rw [hs.rs _ _ hn, Val.ev, BitVec.ofNat_mul]
    · cases h3

theorem offK_ok {e : Regs} {s : State} (hs : At base kb e s) {m : MemOp} {o : Nat} (hb : offK e m = some o) : s.ea m = off kb o := by
  unfold offK at hb
  split at hb
  · rename_i hr
    obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.1 hb
    split at h4
    · simp only [Option.some.injEq] at h4
      have h5 : ((i : Int) + m.disp) = (o : Int) := by omega
      rw [ea_idx hs h3, hr, hs.r10, off, BitVec.add_assoc, ← BitVec.ofInt_natCast (n := o), ← h5, BitVec.ofInt_add, BitVec.ofInt_natCast]
    · cases h4
  · cases hb

theorem offO_ok {e : Regs} {s : State} (hs : At base kb e s) {m : MemOp} {o : Nat} (hb : offO e m = some o) : s.ea m = off base o := by
  unfold offO at hb
  obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  split at h4
  · rename_i h0
    simp only [Option.some.injEq] at h4
    have h5 : ((b : Int) + i + m.disp) = (o : Int) := by omega
    rw [ea_idx hs h3, baseO_ok hs h1, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast (n := o), ← h5,
      BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.add_assoc]
  · cases h4

theorem rowO_ok {e : Regs} {s : State} (hs : At base kb e s) {m : MemOp} {v : Nat} (hb : rowO e m = some v) :
    v % 32 = 0 ∧ v + 32 ≤ 2848 ∧ s.ea m = off base (1088 + 2 * v) := by
  unfold rowO at hb
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  split at h2
  · rename_i hc
    simp only [Option.some.injEq] at h2
    refine ⟨by omega, by omega, ?_⟩
    rw [offO_ok hs h1]; congr 1; omega
  · cases h2

theorem zv_di (s : State) (v : Nat) : (zv base kb h s).ea (at_ .rdi v) = off (off base 1088) v := by
  rw [Fe48.X86_64.ea_at]; rfl
theorem zv_r10 (s : State) (v : Nat) : (zv base kb h s).ea (at_ .r10 v) = off (off base 1088) (8192 + v) := by
  rw [Fe48.X86_64.ea_at, ← off_off]; rfl

theorem ld_di {s : State} {v : Nat} (hv : v + 32 ≤ 3104) (d : VReg) : exec (.evLoad d (at_ .rdi v)) (zv base kb h s) =
    some ((zv base kb h s).setVy d ((zmem base kb h s.mem).readW (off (off base 1088) v) 256)) := by
  show (State.load256 _ _).map _ = _
  have : InRegions ((zv base kb h s).rd ++ (zv base kb h s).wr) (off (off base 1088) v) 32 :=
    ⟨⟨off base 1088, 3104⟩, List.mem_append_right _ (List.mem_singleton_self _), Offset.contains_base _ hv (by omega)⟩
  rw [State.load256, zv_di, ite_eq_left this]; rfl

theorem ld_r10 {s : State} {v : Nat} (hv : v + 32 ≤ 1120) (d : VReg) : exec (.evLoad d (at_ .r10 v)) (zv base kb h s) =
    some ((zv base kb h s).setVy d ((zmem base kb h s.mem).readW (off (off base 1088) (8192 + v)) 256)) := by
  show (State.load256 _ _).map _ = _
  have : InRegions ((zv base kb h s).rd ++ (zv base kb h s).wr) (off (off base 1088) (8192 + v)) 32 :=
    ⟨⟨off (off base 1088) 8192, 1120⟩, List.mem_append_left _ (List.mem_singleton_self _), by
      rw [← off_off]; exact Offset.contains_base _ hv (by omega)⟩
  rw [State.load256, zv_r10, ite_eq_left this]; rfl

/-! ## Instructions -/

theorem exec_rep {o : E5Op} {o' : EOp} (e : narO o = some o') (t : State) (G : Reg → BitVec 64) (K : KReg → BitVec 64) (M : Mem)
    (R Wr : List Region) (c z sg f : Option Bool) :
    o'.exec { t with gpr := G, kreg := K, cf := c, zf := z, sf := sg, of := f, mem := M, rd := R, wr := Wr } =
      { o'.exec t with gpr := G, kreg := K, cf := c, zf := z, sf := sg, of := f, mem := M, rd := R, wr := Wr } := by
  cases o with
  | bin _ d _ _ => cases e; cases d <;> rfl
  | shift _ d _ _ => cases e; cases d <;> rfl
  | vpermq d _ _ => cases e; cases d <;> rfl
  | vpmadd52 _ d _ _ => cases e; cases d <;> rfl
  | vpternlogq d _ _ _ => cases e; cases d <;> rfl
  | vpsraq d _ _ => cases e; cases d <;> rfl
  | vmovdqa64 d _ => cases e; cases d <;> rfl
  | _ => cases e

theorem eop_ok {o : E5Op} {o' : EOp} (e : narO o = some o') {E : Regs} {s : State} (hs : At base kb E s) :
    Step1 base kb E (.e5op o) (.eop o') s := by
  obtain ⟨d, L, eL⟩ := Halves.e5_fields o s
  refine ⟨_, rfl, by rw [eL]; exact hs.setVz _ _ _ _ _, by rw [eL]; exact .setVz _ _ _ _ _ _, by rw [eL]; cases d <;> rfl, fun h hh => ?_⟩
  have := narO_ok (g := ⟨0, 0, 0, 0⟩) (base := base) hh e s
  show some _ = some _
  congr 1
  unfold zv
  rw [this, exec_rep e, eL]
  cases d <;> rfl

theorem load_ok {d : VReg} {m : MemOp} {v : Nat} {E : Regs} (hm : rowO E m = some v) {s : State} (hs : At base kb E s) :
    Step1 base kb E (.e5Load d m) (.evLoad d (at_ .rdi v)) s := by
  obtain ⟨h1, h2, hea⟩ := rowO_ok hs hm
  have hr5 : InRegions (s.rd ++ s.wr) (off base (1088 + 2 * v)) 64 := in_rd hs.scr (by omega) (by decide)
  generalize hV : s.mem.readW (off base (1088 + 2 * v)) 512 = V
  refine step_vz hs d (X86_64.pick4 (V.extractLsb' 0 128) (V.extractLsb' 128 128) (V.extractLsb' 256 128) (V.extractLsb' 384 128))
    (fun h => V.extractLsb' (256 * h) 256) ?_ (fun h hh => cat4 V hh) fun h hh => ?_
  · show (State.load512 _ _).map _ = _
    rw [State.load512, hea, ite_eq_left hr5, ← hV]; rfl
  · rw [ld_di (by omega), zmem_slot h1 h2, ← hV, half_read _ _ _ hh, off_add]

theorem At.setMem {E : Regs} {s : State} (hs : At base kb E s) (M : Mem) : At base kb E (s.setMem M) :=
  ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.r10, hs.krd, hs.kap, hs.rs, hs.sym⟩

theorem store_ok {r : VReg} {m : MemOp} {v : Nat} {E : Regs} (hm : rowO E m = some v) {s : State} (hs : At base kb E s) :
    Step1 base kb E (.e5Store m r) (.evStore (at_ .rdi v) r) s := by
  obtain ⟨h1, h2, hea⟩ := rowO_ok hs hm
  have hw5 : InRegions s.wr (off base (1088 + 2 * v)) 64 := in_wr hs.scr (by omega) (by decide)
  generalize hV : s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0 = V
  refine ⟨s.setMem (s.mem.writeW (off base (1088 + 2 * v)) V), ?_, hs.setMem _, ⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
    (wr_unch (w := 512) _ _ (by omega)).cover ?_⟩, rfl, fun h hh => ?_⟩
  · show s.store512 _ _ = _
    rw [State.store512_eq, hea, ite_eq_left hw5, hV]
  · simp only [List.mem_singleton, forall_eq, exists_eq_left]; omega
  · have e : zv base kb h (s.setMem (s.mem.writeW (off base (1088 + 2 * v)) V)) =
        (zv base kb h s).setMem ((zmem base kb h s.mem).writeW (off (off base 1088) v) (V.extractLsb' (256 * h) 256)) := by
      rw [← zmem_write h1 h2 hh hs.kap]; rfl
    rw [e, ← hV, half_app _ _ _ _ hh]
    show State.store256 _ _ _ = _
    have : InRegions (zv base kb h s).wr (off (off base 1088) v) 32 :=
      ⟨⟨off base 1088, 3104⟩, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
    rw [State.store256_eq, zv_di, ite_eq_left this, zv_vy]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl

theorem bcst_ok {d : VReg} {m m' : MemOp} {E : Regs} (hm : cstO E m = some m') {s : State} (hs : At base kb E s) :
    Step1 base kb E (.emem .vpbroadcastq d m) (.evLoad d m') s := by
  unfold cstO at hm
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
  have hea := offK_ok hs h1
  have key (hc : o + 8 ≤ 368) (H : ∀ h < 2, exec (.evLoad d m') (zv base kb h s) = some ((zv base kb h s).setVy d
      ((s.mem.readW (off kb o) 64 ++ s.mem.readW (off kb o) 64) ++ (s.mem.readW (off kb o) 64 ++ s.mem.readW (off kb o) 64)))) :
      Step1 base kb E (.emem .vpbroadcastq d m) (.evLoad d m') s := by
    have hr : InRegions (s.rd ++ s.wr) (off kb o) 8 := (hs.krd _ _ hc).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩
    refine step_vz hs d (fun _ => s.mem.readW (off kb o) 64 ++ s.mem.readW (off kb o) 64) _ ?_ (fun _ _ => rfl) H
    show (if (s.ea m).toNat % 1 = 0 then (s.loadZ (s.ea m) 8).map _ else none) = _
    rw [ite_eq_left (Nat.mod_one _), State.loadZ, hea, ite_eq_left hr]
    have e : ((s.mem.readW (off kb o) (8 * 8)).setWidth 512).setWidth 64 = s.mem.readW (off kb o) 64 :=
      (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
    simp only [Option.map_some, EMemOp.lane, e]
  split at h2
  · rename_i hc
    cases h2
    refine key (by omega) fun h _ => ?_
    rw [ld_r10 (by omega), show 8192 + 4 * o = 8192 + 32 * (o / 8) by omega, zmem_cst (by omega), show 8 * (o / 8) = o by omega]
  · split at h2
    · rename_i hc
      cases h2
      refine key (by omega) fun h _ => ?_
      rw [ld_di (by omega), show 2848 + 4 * (o - 304) = 2848 + 32 * ((o - 304) / 8) by omega, zmem_bias (by omega),
        show 304 + 8 * ((o - 304) / 8) = o by omega]
    · cases h2

theorem pat_ok {d : VReg} {m : MemOp} {E : Regs} (hm : offK E m = some 272) {s : State} (hs : At base kb E s) :
    Step1 base kb E (.e5Broadcast d m) (.evLoad d (at_ .r10 1088)) s := by
  have hea := offK_ok hs hm
  have hr : InRegions (s.rd ++ s.wr) (off kb 272) 32 := (hs.krd _ _ (by omega)).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩
  generalize hV : s.mem.readW (off kb 272) 256 = V
  refine step_vz hs d (X86_64.pick4 (V.extractLsb' 0 128) (V.extractLsb' 128 128) (V.extractLsb' 0 128) (V.extractLsb' 128 128))
    (fun _ => V) ?_ (fun h hh => ?_) fun h hh => ?_
  · show (State.load256 _ _).map _ = _
    rw [State.load256, hea, ite_eq_left hr, ← hV]; rfl
  · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> exact VG.Proof.Bignum.X86_64.Ifma.extract_cat V
  · rw [ld_r10 (by omega), zmem_pat, hV]

theorem kadd_ok {sub : Bool} {d a b : VReg} {k : KReg} (hk : k ≠ .k0 ∧ k ≠ .k7) {E : Regs} {s : State} (hs : At base kb E s) :
    Step1 base kb E (.ekop (.bin (if sub then .vpsubq else .vpaddq) a b) d k false) (.kAddSub sub d k a b) s := by
  have hK := hs.sym k hk.1 hk.2
  have hk := hk.1
  refine step_vz hs d (fun i => maskLane 8 (s.kreg k) (eQ sub (s.vz a i) (s.vz b i)) (s.vz d i) i) _ ?_
    (fun h hh => mask_half hK (s.vz d) (s.vz a) (s.vz b) hh) fun h hh => ?_
  · cases k <;> first | exact absurd rfl hk | skip
    all_goals cases sub <;> rfl
  · rw [← zv_vy (base := base) (kb := kb), ← zv_vy (base := base) (kb := kb), ← zv_vy (base := base) (kb := kb)]
    cases k <;> first | exact absurd rfl hk | skip
    all_goals rfl

theorem flatV_ok {E : Regs} {i j : Instr} (e : flatV E i = some j) {s : State} (hs : At base kb E s) : Step1 base kb E i j s := by
  cases i with
  | e5op o => cases o <;> simp only [flatV, Option.some.injEq, reduceCtorEq] at e <;> subst e <;> exact eop_ok rfl hs
  | e5Load d m => obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact load_ok h1 hs
  | e5Store m r => obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact store_ok h1 hs
  | emem o d m =>
    cases o <;> simp only [flatV, reduceCtorEq] at e
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact bcst_ok h1 hs
  | e5Broadcast d m =>
    simp only [flatV] at e
    split at e
    · cases e; exact pat_ok ‹_› hs
    · cases e
  | ekop o d k z =>
    cases o with
    | bin o a b =>
      cases z
      · cases o <;> simp only [flatV, reduceCtorEq] at e
        all_goals
          split at e
          · cases e
            first | exact kadd_ok (sub := false) ‹_› hs | exact kadd_ok (sub := true) ‹_› hs
          · cases e
      · cases o <;> simp only [flatV, reduceCtorEq] at e
    | _ => simp only [flatV, reduceCtorEq] at e
  | _ => simp only [flatV, reduceCtorEq] at e

/-! ## Registers and masks -/

theorem getV_setV (r q : Reg) (v : Val) : ∀ l, getV (setV r v l) q = if r = q then some v else getV l q
  | [] => rfl
  | (a, w) :: l => by
    unfold setV
    by_cases h : a = r
    · subst h; simp only [↓reduceIte, getV]; split <;> rfl
    · simp only [h, ↓reduceIte, getV, getV_setV r q v l]
      by_cases h' : a = q
      · subst h'; simp only [↓reduceIte, Ne.symm h]
      · simp only [h', ↓reduceIte]

theorem At.setReg {E : Regs} {s : State} (hs : At base kb E s) {r : Reg} (hr : r ≠ .rdi) (hr' : r ≠ .r10) {v : Val} {x : BitVec 64} (hx : x = Val.ev base v) :
    At base kb (setV r v E) (s.setReg r x) := by
  subst hx
  refine ⟨⟨?_, hs.scr.wr, hs.scr.nowrap⟩, by simp only [State.setReg, Ne.symm hr', ↓reduceIte]; exact hs.r10, hs.krd, hs.kap, fun q w hq => ?_, hs.sym⟩
  · simp only [State.setReg, Ne.symm hr, ↓reduceIte]; exact hs.scr.rdi
  · rw [getV_setV] at hq
    simp only [State.setReg]
    by_cases h : r = q
    · subst h; simp only [↓reduceIte, Option.some.injEq] at hq ⊢; rw [hq]
    · simp only [h, ↓reduceIte] at hq; simp only [Ne.symm h, ↓reduceIte]; exact hs.rs _ _ hq

theorem Fr.setReg (s : State) {r : Reg} (hr : r ∈ chg) (x : BitVec 64) : Fr base s (s.setReg r x) :=
  ⟨⟨fun q hq => by simp only [State.setReg]; rw [ite_eq_right (by rintro rfl; exact hq hr)], rfl, rfl⟩, rfl, Unch.refl _ _ _⟩

theorem flatG_ok {E E' : Regs} {i : Instr} (e : flatG E i = some E') {s : State} (hs : At base kb E s) :
    ∃ t, exec i s = some t ∧ At base kb E' t ∧ Fr base s t ∧ ∀ h < 2, zv base kb h t = zv base kb h s := by
  cases i with
  | lea r m =>
    simp only [flatG] at e
    split at e
    · cases e
    · rename_i hc
      obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨_, rfl, hs.setReg (fun h => hc (.inl h)) (fun h => hc (.inr (by rw [h]; decide))) (offO_ok hs h1), .setReg _ (Classical.not_not.1 fun h => hc (.inr h)) _, fun h _ => rfl⟩
  | mov32 r v =>
    cases v with
    | imm v =>
      simp only [flatG] at e
      split at e
      · cases e
      · rename_i hc
        cases e
        refine ⟨s.setReg r (v.setWidth 64), rfl, hs.setReg (fun h => hc (.inl h)) (fun h => hc (.inr (by rw [h]; decide))) ?_, .setReg _ (Classical.not_not.1 fun h => hc (.inr h)) _, fun h _ => rfl⟩
        apply BitVec.eq_of_toNat_eq; simp only [Val.ev, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    | _ => simp only [flatG, reduceCtorEq] at e
  | _ => simp only [flatG, reduceCtorEq] at e

/-! ## Code -/

theorem flatL_ok : ∀ (is : List Instr) {E E' : Regs} {js : List Instr}, flatL E is = some (js, E') → ∀ {s : State}, At base kb E s →
    ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block js) (zv base kb h s) (Q h)) →
      WP isa (.block is) s fun t => At base kb E' t ∧ Fr base s t ∧ ∀ h < 2, Q h (zv base kb h t)
  | [], E, E', js, e, s, hs, Q, H => by
    cases e
    exact WP.block_nil ⟨hs, .refl s, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | i :: is, E, E', js, e, s, hs, Q, H => by
    unfold flatL at e
    split at e
    · rename_i j hj
      obtain ⟨⟨js', E1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
      cases h2
      obtain ⟨t, et, at_, ft, _, vt⟩ := flatV_ok hj hs
      refine WP.block_cons_iff.2 ⟨t, et, WP.mono (flatL_ok is h1 at_ fun h hh => ?_) fun u ⟨au, fu, qu⟩ => ⟨au, ft.trans fu, qu⟩⟩
      obtain ⟨n', e2, w⟩ := WP.block_cons_iff.1 (H h hh)
      cases e2.symm.trans (vt h hh)
      exact w
    · obtain ⟨E1, h1, h2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨t, et, at_, ft, vt⟩ := flatG_ok h1 hs
      refine WP.block_cons_iff.2 ⟨t, et, WP.mono (flatL_ok is h2 at_ fun h hh => ?_) fun u ⟨au, fu, qu⟩ => ⟨au, ft.trans fu, qu⟩⟩
      rw [vt h hh]; exact H h hh

/-- A pass of a loop's body. -/
theorem flatB_ok {E : Regs} : ∀ (is : List Instr) {js : List Instr}, is.mapM (flatV E) = some js → ∀ {s : State}, At base kb E s →
    ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block js) (zv base kb h s) (Q h)) →
      WP isa (.block is) s fun t => At base kb E t ∧ Fr base s t ∧ ∀ h < 2, Q h (zv base kb h t)
  | [], js, e, s, hs, Q, H => by
    cases e
    exact WP.block_nil ⟨hs, .refl s, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | i :: is, js, e, s, hs, Q, H => by
    rw [List.mapM_cons] at e
    obtain ⟨j, hj, e1⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨js', h1, h2⟩ := Option.bind_eq_some_iff.1 e1
    cases h2
    obtain ⟨t, et, at_, ft, _, vt⟩ := flatV_ok hj hs
    refine WP.block_cons_iff.2 ⟨t, et, WP.mono (flatB_ok is h1 at_ fun h hh => ?_) fun u ⟨au, fu, qu⟩ => ⟨au, ft.trans fu, qu⟩⟩
    obtain ⟨n', e2, w⟩ := WP.block_cons_iff.1 (H h hh)
    cases e2.symm.trans (vt h hh)
    exact w

theorem getV_dec (E : Regs) (v w : Val) (q : Reg) : getV (setV .rax w (setV .rax v E)) q = getV (setV .rax w E) q := by
  simp only [getV_setV]; split <;> rfl

theorem At.congr {E E' : Regs} {s : State} (hs : At base kb E s) (e : ∀ q, getV E' q = getV E q) : At base kb E' s :=
  ⟨hs.scr, hs.r10, hs.krd, hs.kap, fun r v h => hs.rs r v ((e r).symm.trans h), hs.sym⟩

/-- The end of a pass. -/
theorem dec_ok {E : Regs} {n : Nat} (hn : n < 2 ^ 32) {s : State} (hs : At base kb (setV .rax (.num (8 * (n + 1))) E) s) :
    ∃ t, exec dec s = some t ∧ At base kb (setV .rax (.num (8 * n)) E) t ∧ Fr base s t ∧ isa.eval .ne t = some (!decide (n = 0)) ∧
      ∀ h < 2, zv base kb h t = zv base kb h s := by
  have hx := hs.rs .rax (.num (8 * (n + 1))) (by rw [getV_setV]; rfl)
  have e : s.gpr .rax - (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    rw [hx]; apply BitVec.eq_of_toNat_eq
    simp only [Val.ev, show (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 8 by decide, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  let r := s.gpr .rax - (8 : BitVec 32).signExtend 64
  let u := arithFlags s r ((s.gpr .rax).toNat < ((8 : BitVec 32).signExtend 64).toNat)
    (subOverflow (s.gpr .rax) ((8 : BitVec 32).signExtend 64) r)
  have hu : At base kb (setV .rax (.num (8 * (n + 1))) E) u := ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.r10, hs.krd, hs.kap, hs.rs, hs.sym⟩
  refine ⟨u.setReg .rax r, rfl, ((hu.setReg (by decide) (by decide) (v := .num (8 * n)) e).congr fun q => (getV_dec E _ _ q).symm),
    Fr.trans (t := u) ⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _⟩ (.setReg _ (by decide) _), ?_, fun h _ => rfl⟩
  show Option.map (!·) (some (r == 0#64)) = _
  rw [show r = BitVec.ofNat 64 (8 * n) from e]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this; omega

theorem flatN_ok {E : Regs} {is : List Instr} : ∀ (n : Nat) {js : List Instr}, n < 2 ^ 32 → flatN E is (n + 1) = some js →
    ∀ {s : State}, At base kb (setV .rax (.num (8 * (n + 1))) E) s →
    ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block js) (zv base kb h s) (Q h)) →
      WP isa (limbs is) s fun t => At base kb (setV .rax (.num 0) E) t ∧ Fr base s t ∧ ∀ h < 2, Q h (zv base kb h t) := by
  intro n
  induction n with
  | zero =>
    intro js hn e s hs Q H
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    simp only [flatN, Option.map_some, Option.some.injEq, List.append_nil] at h2
    subst h2
    refine Halves.loop_fold (WP.block_append_iff.2 (WP.mono (flatB_ok is h1 hs H) fun t ⟨at_, f, q⟩ => ?_))
    obtain ⟨u, eu, au, fu, cu, vu⟩ := dec_ok hn at_
    exact WP.block_cons_iff.2 ⟨u, eu, WP.block_nil (.inl ⟨cu, au, f.trans fu, fun h hh => by rw [vu h hh]; exact q h hh⟩)⟩
  | succ n ih =>
    intro js hn e s hs Q H
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨js', h3, h4⟩ := Option.map_eq_some_iff.1 h2
    subst h4
    refine Halves.loop_fold (WP.block_append_iff.2 (WP.mono (flatB_ok is h1 hs (Q := fun h t => WP isa (.block js') t (Q h))
      fun h hh => WP.block_append_iff.1 (H h hh)) fun t ⟨at_, f, q⟩ => ?_))
    obtain ⟨u, eu, au, fu, cu, vu⟩ := dec_ok hn at_
    refine WP.block_cons_iff.2 ⟨u, eu, WP.block_nil (.inr ⟨by rw [cu]; simp, WP.mono (ih (by omega) h3 au fun h hh => ?_)
      fun w ⟨aw, fw, qw⟩ => ⟨aw, (f.trans fu).trans fw, qw⟩⟩)⟩
    rw [vu h hh]; exact q h hh

/-- What code on `zmm` registers does in each half. -/
theorem flatP_ok : ∀ (Z : Prog isa) {E E' : Regs} {js : List Instr}, flatP E Z = some (js, E') → ∀ {s : State}, At base kb E s →
    ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block js) (zv base kb h s) (Q h)) →
      WP isa Z.inlineAll s fun t => At base kb E' t ∧ Fr base s t ∧ ∀ h < 2, Q h (zv base kb h t)
  | .block l, _, _, _, e, _, hs, _, H => flatL_ok l e hs H
  | .seq a b, E, E', js, e, s, hs, Q, H => by
    obtain ⟨⟨j1, E1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨j2, E2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    cases h4
    refine WP.seq (WP.mono (flatP_ok a h1 hs (Q := fun h t => WP isa (.block j2) t (Q h)) fun h hh => WP.block_append_iff.1 (H h hh))
      fun t ⟨at_, f, q⟩ => WP.mono (flatP_ok b h3 at_ q) fun u ⟨au, fu, qu⟩ => ⟨au, f.trans fu, qu⟩)
  | .call _ b, _, _, _, e, _, hs, _, H => flatP_ok b e hs H
  | .loop b c, E, E', js, e, s, hs, Q, H => by
    unfold flatP at e
    split at e
    all_goals first | contradiction | skip
    rename_i l heq
    cases heq
    split at e
    · rename_i hc
      obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 e
      cases h2
      have hl : l = l.dropLast ++ [dec] := by
        obtain ⟨h, h'⟩ := List.getLast?_eq_some_iff.1 hc.1
        rw [h', List.dropLast_concat]
      rw [hl]
      refine flatN_ok (n := 7) (by decide) h1 (hs.congr fun q => ?_) H
      rw [getV_setV]; split
      · rename_i hq; rw [← hq]; exact hc.2.symm
      · rfl
    · cases e
  | .ite .., _, _, _, e, _, _, _, _
  | .frame .., _, _, _, e, _, _, _, _
  | .icall .., _, _, _, e, _, _, _, _ => by cases e

end VG.Proof.Fe48.X86_64.HalfC

namespace VG.Proof.Fe48.X86_64.HalfC

/-!
## Steps on eight lanes

The field elements in the slots and registers of eight-lane code are a function `E` of a place (`EntS.b`) and a lane, `4 h + k` for
lane `k` of half `h`, and `Rel` says that a state's halves both hold them, within the bounds `K`. A step is parts (`PC`): code that
computes linear combinations (`Sp`), which `linF` checks as what it does in a half (`flatP`, `HalfC.lean`) by the checks of
`FldS.lean`'s blocks, and products of what is in registers.
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.HalfC
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-! ## What code computes -/

/-- Four combinations each to a place: of lane `j` at place `b` times `c`, for each `(b, j, c)`. -/
abbrev Sp := List (Nat × List (List (Nat × Nat × Int)))

/-- The number of the elements at place `b`. -/
def grp (K : List EntS) (b : Nat) : Nat := K.findIdx fun e => e.b == b

def tmOf (K : List EntS) (t : Nat × Nat × Int) : Tm := ⟨grp K t.1 + t.2.1, t.2.2.natAbs, decide (t.2.2 < 0)⟩

/-- The elements that stay: those in slots that `sp` does not write. -/
def keepL (sp : Sp) : List EntS → Nat → List Out
  | [], _ => []
  | e :: K, i => if 32 ≤ e.b ∧ sp.all (fun o => o.1 != e.b) then ⟨e.b, e.k, [⟨i, 1, false⟩]⟩ :: keepL sp K (i + 1) else keepL sp K (i + 1)

def spO (K : List EntS) (sp : Sp) : List Out := sp.flatMap fun o => (List.range 4).map fun k => ⟨o.1, k, (o.2.getD k []).map (tmOf K)⟩

def outsOf (K : List EntS) (sp : Sp) : List Out := spO K sp ++ keepL sp K 0

/-- That every term is an element, and the places are different. -/
def spOk (K : List EntS) (sp : Sp) : Bool :=
  sp.all (fun o => (List.range 4).all fun k => (o.2.getD k []).all fun t =>
    let e := K.getD (grp K t.1 + t.2.1) .zero
    e.b == t.1 && e.k == t.2.1) && decide (sp.map Prod.fst).Nodup

/-- Whether the four elements at place `b` are in order. -/
def gOk (K : List EntS) (b : Nat) : Bool := (List.range 4).all fun k => Nat.beq (K.getD (grp K b + k) .zero).b b && Nat.beq (K.getD (grp K b + k) .zero).k k

/-- Whether places are different. -/
def nodupF : Sp → Bool
  | [] => true
  | o :: l => l.all (fun q => !Nat.beq q.1 o.1) && nodupF l

theorem nodupF_ok : ∀ {sp : Sp}, nodupF sp = true → (sp.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | o :: l, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine List.nodup_cons.2 ⟨fun h => ?_, nodupF_ok h2⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h
    have := List.all_eq_true.1 h1 q hq
    rw [e, Nat.beq_refl] at this
    cases this

/-- `spOk` for evaluated places, checking each place's elements once. -/
def spOkF (K : List EntS) (sp : Sp) : Bool :=
  sp.all (fun o => o.2.all fun l => l.all fun t => Nat.blt t.2.1 4 && gOk K t.1) && nodupF sp

theorem spOkF_ok {K : List EntS} {sp : Sp} (h : spOkF K sp = true) : spOk K sp = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun o ho => List.all_eq_true.2 fun k _ => List.all_eq_true.2 fun t ht => ?_, decide_eq_true (nodupF_ok h2)⟩
  have hl : o.2.getD k [] ∈ o.2 := by
    rw [List.getD_eq_getElem?_getD] at ht ⊢
    cases hk : o.2[k]? with
    | none => rw [hk] at ht; exact absurd ht List.not_mem_nil
    | some l => exact List.mem_of_getElem? hk
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 o ho) _ hl) t ht)
  have h5 := List.all_eq_true.1 h4 t.2.1 (List.mem_range.2 (Nat.blt_eq.mp h3))
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h5
  simp only [h5.1, h5.2, beq_self_eq_true, Bool.and_self]

section
variable {m : Nat} [NeZero m]

def icf (c : Int) (x : Fin m) : Fin m := bif decide (c < 0) then -(Fin.ofNat m c.natAbs * x) else Fin.ofNat m c.natAbs * x

/-- A combination, in half `h`. -/
def trV (E : Nat → Nat → Fin m) (h : Nat) : List (Nat × Nat × Int) → Fin m
  | [] => 0
  | t :: l => icf t.2.2 (E t.1 (4 * h + t.2.1)) + trV E h l

def spE (sp : Sp) (E : Nat → Nat → Fin m) : Nat → Nat → Fin m :=
  match sp with
  | [] => E
  | o :: sp => fun b l => if b = o.1 then trV E (l / 4) (o.2.getD (l % 4) []) else spE sp E b l

/-- A product (`s`: a square) of what is in the registers. -/
def coreE (s : Bool) (E : Nat → Nat → Fin m) : Nat → Nat → Fin m := fun b l => if b = 0 then E 0 l * E (if s then 0 else 8) l else E b l

/-- What half `h` holds. -/
def xOf (K : List EntS) (E : Nat → Nat → Fin m) (h i : Nat) : Fin m := E (K.getD i .zero).b (4 * h + (K.getD i .zero).k)

theorem evF_trV {K : List EntS} {E : Nat → Nat → Fin m} {h : Nat} : ∀ {l : List (Nat × Nat × Int)},
    (l.all fun t => let e := K.getD (grp K t.1 + t.2.1) .zero; e.b == t.1 && e.k == t.2.1) = true →
    evF (xOf K E h) (l.map (tmOf K)) = trV E h l
  | [], _ => rfl
  | t :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    show (bif (tmOf K t).s then evF (xOf K E h) (l.map (tmOf K)) - Fin.ofNat m (tmOf K t).c * xOf K E h (tmOf K t).i else
      evF (xOf K E h) (l.map (tmOf K)) + Fin.ofNat m (tmOf K t).c * xOf K E h (tmOf K t).i) = icf t.2.2 (E t.1 (4 * h + t.2.1)) + trV E h l
    rw [evF_trV (by simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] using h3),
      show xOf K E h (tmOf K t).i = E t.1 (4 * h + t.2.1) by unfold xOf tmOf; rw [h1, h2]]
    unfold icf tmOf
    cases decide (t.2.2 < 0)
    · exact Lean.Grind.Fin.add_comm _ _
    · simp only [Bool.cond_true]
      rw [Lean.Grind.Fin.sub_eq_add_neg, Lean.Grind.Fin.add_comm]

end

/-! ## In the kernel -/

/-- `c` of a list of terms evaluated. -/
noncomputable def forceT {β : Type} (l : List Tm) : (List Tm → β) → β :=
  List.rec (motive := fun _ => (List Tm → β) → β) (fun c => c [])
    (fun t _ ih c => natF t.i fun i => natF t.c fun n => Bool.rec (ih fun l => c (⟨i, n, false⟩ :: l)) (ih fun l => c (⟨i, n, true⟩ :: l)) t.s) l

theorem forceT_eq {β : Type} : ∀ (l : List Tm) (c : List Tm → β), forceT l c = c l
  | [], _ => rfl
  | t :: l, c => by
    show natF t.i (fun i => natF t.c fun n => Bool.rec (motive := fun _ => β) (forceT l fun l => c (⟨i, n, false⟩ :: l))
      (forceT l fun l => c (⟨i, n, true⟩ :: l)) t.s) = _
    rw [natF_eq, natF_eq, forceT_eq l, forceT_eq l]
    obtain ⟨i, n, s⟩ := t
    cases s <;> rfl

/-- `c` of a list of outputs evaluated. -/
noncomputable def forceO {β : Type} (o : List Out) : (List Out → β) → β :=
  List.rec (motive := fun _ => (List Out → β) → β) (fun c => c [])
    (fun e _ ih c => natF e.b fun b => natF e.k fun k => forceT e.l fun l => ih fun o => c (⟨b, k, l⟩ :: o)) o

theorem forceO_eq {β : Type} : ∀ (o : List Out) (c : List Out → β), forceO o c = c o
  | [], _ => rfl
  | e :: o, c => by
    show natF e.b (fun b => natF e.k fun k => forceT e.l fun l => forceO o fun o => c (⟨b, k, l⟩ :: o)) = _
    rw [natF_eq, natF_eq, forceT_eq, forceO_eq o]

/-- `c` of combinations evaluated. -/
noncomputable def forceC {β : Type} (l : List (Nat × Nat × Int)) : (List (Nat × Nat × Int) → β) → β :=
  List.rec (motive := fun _ => (List (Nat × Nat × Int) → β) → β) (fun c => c [])
    (fun t _ ih c => natF t.1 fun a => natF t.2.1 fun b => intF t.2.2 fun i => ih fun l => c ((a, b, i) :: l)) l
noncomputable def forceQ {β : Type} (l : List (List (Nat × Nat × Int))) : (List (List (Nat × Nat × Int)) → β) → β :=
  List.rec (motive := fun _ => (List (List (Nat × Nat × Int)) → β) → β) (fun c => c []) (fun t _ ih c => forceC t fun t => ih fun l => c (t :: l)) l
noncomputable def forceSp {β : Type} (l : Sp) : (Sp → β) → β :=
  List.rec (motive := fun _ => (Sp → β) → β) (fun c => c []) (fun t _ ih c => natF t.1 fun a => forceQ t.2 fun q => ih fun l => c ((a, q) :: l)) l

theorem forceC_eq {β : Type} : ∀ (l : List (Nat × Nat × Int)) (c : List (Nat × Nat × Int) → β), forceC l c = c l
  | [], _ => rfl
  | t :: l, c => by
    show natF t.1 (fun a => natF t.2.1 fun b => intF t.2.2 fun i => forceC l fun l => c ((a, b, i) :: l)) = _
    rw [natF_eq, natF_eq, intF_eq, forceC_eq l]
theorem forceQ_eq {β : Type} : ∀ (l : List (List (Nat × Nat × Int))) (c : List (List (Nat × Nat × Int)) → β), forceQ l c = c l
  | [], _ => rfl
  | t :: l, c => by
    show forceC t (fun t => forceQ l fun l => c (t :: l)) = _
    rw [forceC_eq, forceQ_eq l]
theorem forceSp_eq {β : Type} : ∀ (l : Sp) (c : Sp → β), forceSp l c = c l
  | [], _ => rfl
  | t :: l, c => by
    show natF t.1 (fun a => forceQ t.2 fun q => forceSp l fun l => c ((a, q) :: l)) = _
    rw [natF_eq, forceQ_eq, forceSp_eq l]

/-! ## Elements at places -/

section
variable {m : Nat} [NeZero m] {K : List EntS} {E : Nat → Nat → Fin m} {h : Nat}

theorem _root_.VG.Proof.Fe48.X86_64.HoldsS.congrX {U al n : Nat} {s : State} {x y : Nat → Fin m} (H : HoldsS U al n s K x) (e : ∀ i < K.length, x i = y i) :
    HoldsS U al n s K y := fun i hi => by rw [← e i hi]; exact H i hi

/-- One combination, at an output. -/
def OutV (K : List EntS) (E E' : Nat → Nat → Fin m) (h : Nat) (o : Out) : Prop := evF (xOf K E h) o.l = E' o.b (4 * h + o.k)

theorem spE_ne {sp : Sp} {b : Nat} (hb : ∀ o ∈ sp, o.1 ≠ b) (l : Nat) : spE sp E b l = E b l := by
  induction sp with
  | nil => rfl
  | cons o sp ih =>
    show (if b = o.1 then _ else spE sp E b l) = _
    rw [ite_eq_right (fun e => hb o List.mem_cons_self e.symm)]
    exact ih fun o ho => hb o (List.mem_cons_of_mem _ ho)

theorem spE_mem {sp : Sp} (hn : (sp.map Prod.fst).Nodup) {o : Nat × List (List (Nat × Nat × Int))} (ho : o ∈ sp) (l : Nat) :
    spE sp E o.1 l = trV E (l / 4) (o.2.getD (l % 4) []) := by
  induction sp with
  | nil => cases ho
  | cons o' sp ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    show (if o.1 = o'.1 then _ else spE sp E o.1 l) = _
    rcases List.mem_cons.1 ho with rfl | ho
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun e : o.1 = o'.1 => hn.1 (by rw [← e]; exact List.mem_map_of_mem ho))]
      exact ih hn.2 ho

theorem keepL_out {sp : Sp} : ∀ {L : List EntS} {i : Nat}, (∀ j < L.length, K.getD (i + j) .zero = L.getD j .zero) →
    ∀ o ∈ keepL sp L i, OutV K E (spE sp E) h o
  | [], _, _, _, ho => by cases ho
  | e :: L, i, hL, o, ho => by
    have h' : ∀ j < L.length, K.getD (i + 1 + j) .zero = L.getD j .zero := fun j hj => by
      have := hL (j + 1) (Nat.succ_lt_succ hj)
      rw [show i + 1 + j = i + (j + 1) by omega, this]; rfl
    unfold keepL at ho
    split at ho
    · rename_i hc
      rcases List.mem_cons.1 ho with rfl | ho
      · show evF _ _ = _
        rw [evF_one, spE_ne (fun o ho e => by have := List.all_eq_true.1 hc.2 o ho; simp only [e, bne_self_eq_false, Bool.false_eq_true] at this)]
        have := hL 0 (Nat.succ_pos _)
        unfold xOf
        rw [show K.getD i .zero = e from this]
      · exact keepL_out h' o ho
    · exact keepL_out h' o ho

theorem outs_out {sp : Sp} (hs : spOk K sp = true) (hh : h < 2) : ∀ o ∈ outsOf K sp, OutV K E (spE sp E) h o := by
  intro o ho
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hs
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨q, hq, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    have hk := List.mem_range.1 hk
    show evF _ _ = spE sp E q.1 (4 * h + k)
    rw [evF_trV (List.all_eq_true.1 (List.all_eq_true.1 h1 q hq) k (List.mem_range.2 hk)), spE_mem (of_decide_eq_true h2) hq,
      show (4 * h + k) / 4 = h by omega, show (4 * h + k) % 4 = k by omega]
  · exact keepL_out (fun j _ => by rw [Nat.zero_add]) o ho

theorem outs_valL {sp : Sp} {O : List Out} (hO : ∀ o ∈ O, OutV K E (spE sp E) h o) : ∀ i < (outKS K O).length,
    outX (xOf K E h) O i = xOf (outKS K O) (spE sp E) h i := by
  intro i hi
  have hi' : i < O.length := by rwa [outKS_length] at hi
  have := hO _ (List.getElem_mem hi')
  unfold OutV at this
  unfold outX xOf outKS
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  exact this

theorem outs_val {sp : Sp} (hs : spOk K sp = true) (hh : h < 2) : ∀ i < (outKS K (outsOf K sp)).length,
    outX (xOf K E h) (outsOf K sp) i = xOf (outKS K (outsOf K sp)) (spE sp E) h i := outs_valL (outs_out hs hh)

end

/-! ## Loops over limbs, one pass

A loop's passes in a half are its first limb's moved by a row each (`flatN_limb`), in the opposite order. -/

/-- A half's row of the first limb of the slot that a loop's operand is, whose index `rax` is 8 there. -/
def limbO (m : MemOp) : Option Nat :=
  if m.base = .rdi ∧ m.index = some .rax ∧ m.scale = 8 ∧ m.disp = (m.disp.toNat : Int) ∧ 1024 ≤ m.disp.toNat ∧ m.disp.toNat % 64 = 0 ∧
    m.disp.toNat + 576 ≤ 6784 then some ((m.disp.toNat - 1024) / 2) else none

/-- What an instruction of a loop's body does in a half to the first limb. -/
def limbV : Instr → Option Instr
  | .e5Load d m => (limbO m).map fun v => .evLoad d (at_ .rdi v)
  | .e5Store m r => (limbO m).map fun v => .evStore (at_ .rdi v) r
  | .emem .vpbroadcastq d m => if m.base = .r10 ∧ m.index = some .rax ∧ m.scale = 1 ∧ m.disp = 296 then some (.evLoad d (at_ .rdi 2848)) else none
  | .e5op o => flatV [] (.e5op o)
  | .ekop o d k z => flatV [] (.ekop o d k z)
  | _ => none

def limbB (body : List Instr) : Option (List Instr) := body.mapM limbV

theorem rbI_at (v : Nat) (d : VReg) (δ : Nat) : rbI (δ : Int) (.evLoad d (at_ .rdi v)) = .evLoad d (at_ .rdi (v + δ)) := by
  simp only [rbI, rbM, at_, Int.natCast_add]
theorem rbI_atS (v : Nat) (d : VReg) (δ : Nat) : rbI (δ : Int) (.evStore (at_ .rdi v) d) = .evStore (at_ .rdi (v + δ)) d := by
  simp only [rbI, rbM, at_, Int.natCast_add]

theorem limbO_ok {E : Regs} {m : MemOp} {v : Nat} (h : limbO m = some v) {j : Nat} (hj : j < 8) (hE : getV E .rax = some (.num (8 * (j + 1)))) :
    rowO E m = some (v + 32 * j) := by
  unfold limbO at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    cases h
    unfold rowO offO baseO idxO
    rw [h1, h2, h3]
    simp only [↓reduceIte, hE, Option.bind_some]
    rw [ite_eq_left (by omega), Option.bind_some, ite_eq_left (by omega)]
    congr 1; omega
  · cases h

theorem limbV_ok {E : Regs} {i i' : Instr} (h : limbV i = some i') {j : Nat} (hj : j < 8) (hE : getV E .rax = some (.num (8 * (j + 1)))) :
    flatV E i = some (rbI ((32 * j : Nat) : Int) i') ∧ safeI .rdi i' = true := by
  cases i with
  | e5op o => cases o <;> simp only [limbV, flatV, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ⟨rfl, rfl⟩
  | e5Load d m =>
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by rw [rbI_at]; simp only [flatV, limbO_ok h1 hj hE, Option.map_some], rfl⟩
  | e5Store m r =>
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by rw [rbI_atS]; simp only [flatV, limbO_ok h1 hj hE, Option.map_some], rfl⟩
  | emem o d m =>
    cases o <;> simp only [limbV, reduceCtorEq] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      cases h
      refine ⟨?_, rfl⟩
      rw [rbI_at]
      have hk : offK E m = some (304 + 8 * j) := by
        unfold offK idxO
        rw [h1, h2, h3, h4]
        simp only [↓reduceIte, hE, Option.bind_some]
        rw [ite_eq_left (by omega)]
        congr 1; omega
      simp only [flatV, cstO, hk, Option.bind_some]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Option.map_some]
      exact congrArg (fun v => some (Instr.evLoad d (at_ .rdi v))) (by omega)
    · cases h
  | ekop o d k z =>
    have e : flatV E (.ekop o d k z) = flatV [] (.ekop o d k z) := by cases o <;> first | rfl | (rename_i o _ _; cases o <;> cases z <;> rfl)
    rw [e]
    have h : flatV [] (.ekop o d k z) = some i' := h
    rw [h]
    cases o with
    | bin o a b =>
      cases z
      · cases o <;> simp only [flatV, reduceCtorEq] at h
        all_goals
          split at h
          · cases h; exact ⟨rfl, rfl⟩
          · cases h
      · cases o <;> simp only [flatV, reduceCtorEq] at h
    | _ => simp only [flatV, reduceCtorEq] at h
  | _ => cases h

theorem limbB_ok {E : Regs} {j : Nat} (hj : j < 8) (hE : getV E .rax = some (.num (8 * (j + 1)))) : ∀ {is B : List Instr}, limbB is = some B →
    is.mapM (flatV E) = some (B.map (rbI ((32 * j : Nat) : Int))) ∧ B.all (safeI .rdi) = true
  | [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | i :: is, _, h => by
    unfold limbB at h
    rw [List.mapM_cons] at h
    obtain ⟨i', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨B, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨a, b⟩ := limbV_ok h1 hj hE
    obtain ⟨c, d⟩ := limbB_ok hj hE h2
    exact ⟨by rw [List.mapM_cons, a, c]; rfl, by rw [List.all_cons, b, d]; rfl⟩

/-- The passes of the limbs from `n - 1` down. -/
def passes (B : List Instr) : Nat → List Instr
  | 0 => []
  | n + 1 => B.map (rbI ((32 * n : Nat) : Int)) ++ passes B n

theorem flatN_limb {E : Regs} {is B : List Instr} (h : limbB is = some B) : ∀ n ≤ 8, flatN E is n = some (passes B n)
  | 0, _ => rfl
  | n + 1, hn => by
    unfold flatN
    rw [(limbB_ok (E := setV .rax (.num (8 * (n + 1))) E) (j := n) (by omega) (by rw [getV_setV]; rfl) h).1, flatN_limb h n (by omega)]
    rfl

theorem flatP_limb {E : Regs} {is B : List Instr} (h : limbB is = some B) :
    flatP E (.seq (.block [.mov32 .rax (.imm 64)]) (limbs is)) = some (passes B 8, setV .rax (.num 0) (setV .rax (.num 64) E)) := by
  show (flatP (setV .rax (.num 64) E) (limbs is)).map _ = _
  unfold limbs flatP
  rw [ite_eq_left ⟨List.getLast?_concat, by rw [getV_setV]; rfl⟩, List.dropLast_concat, flatN_limb h 8 (Nat.le_refl 8)]
  rfl

theorem rb_back (n : Nat) : (BitVec.ofNat 64 n + BitVec.ofInt 64 (-(n : Int))) = 0 := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, Int.add_right_neg]; rfl

theorem rbI_back (δ : Int) (i : Instr) : rbI (-δ) (rbI δ i) = rbI 0 i := by
  cases i <;> simp only [rbI, rbM, Int.add_assoc, Int.add_right_neg]

theorem safe_rb {δ : Int} {i : Instr} (h : safeI .rdi i = true) : safeI .rdi (rbI δ i) = true := by
  cases i <;> first | exact h | (simp only [safeI, rbI, rbM, Bool.and_eq_true] at h ⊢; exact ⟨rfl, h.2⟩)

/-- The passes of the limbs below `n`, after the others'. -/
theorem passes_ok {m : Nat} [NeZero m] {P : Par} {km : List (KReg × Nat)} {U : Nat → Nat} {X : Nat} {K : List EntS} {x : Nat → Fin m} {outs : List Out}
    {B : List Instr} {s₀ : State} {σ : VSym} {t : SymRun.Tree T} (hC : LoopC P km 8 X K outs B σ t) (hp : ParL P) (hX : ∀ j < 8, X * U j < 2 ^ 63)
    (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsW U P.al 8 s₀ K x) (hs : B.all (safeI .rdi) = true) : ∀ n ≤ 8, ∀ {u : State},
    LoopI P km 8 X K σ t s₀ (fun i => n ≤ i ∧ i < 8) u → WP isa (.block (passes B n)) u (LoopI P km 8 X K σ t s₀ (fun i => 0 ≤ i ∧ i < 8))
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, u, h => by
    refine WP.block_append_iff.2 (WP.mono (h.step hC (by decide) hp hX hal hc hH (j := n) (by omega) (by omega) (b := .rdi) (δ := -((32 * n : Nat) : Int)) ?_ ?_ ?_)
      fun v ⟨_, h⟩ => passes_ok hC hp hX hal hc hH hs n (by omega) (h.congr fun i => by omega))
    · rw [List.all_map]; exact List.all_eq_true.2 fun i hi => safe_rb (List.all_eq_true.1 hs i hi)
    · rw [List.map_map]; exact List.map_congr_left fun i _ => rbI_back _ i
    · rw [BitVec.add_assoc, rb_back]; exact (BitVec.add_zero _).symm

/-! ## Slots to registers and back -/

/-- `ld` and `st` in a half, of the slot `d` bytes into it. -/
def ldV (b d : Nat) : List Instr := (List.range 8).map fun j => .evLoad (vreg (b + j)) (at_ .rdi (32 * j + d))
def stV (d : Nat) : List Instr := (List.range 8).map fun j => .evStore (at_ .rdi (32 * j + d)) (vreg j)

theorem ldV_chk : ldChk 0 8 (ldV 0 0) = some () ∧ ldChk 8 8 (ldV 8 0) = some () := by decide +kernel
theorem stV_chk : stChk 8 (stV 0) = some () := by decide +kernel

theorem flatL_vec {E : Regs} {f g : Nat → Instr} : ∀ {l : List Nat}, (∀ i ∈ l, flatV E (f i) = some (g i)) → flatL E (l.map f) = some (l.map g, E)
  | [], _ => rfl
  | i :: l, h => by
    show flatL E (f i :: l.map f) = _
    unfold flatL
    rw [h i List.mem_cons_self]
    show (flatL E (l.map f)).map _ = _
    rw [flatL_vec fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl

theorem row_slot {E : Regs} {r : Reg} (hr : r ≠ .rdi) {q : Nat} (hq : q ≤ 10) (h : getV E r = some (.ptr (1088 + 512 * q))) {j : Nat} (hj : j < 8) :
    rowO E (at_ r (64 * j)) = some (32 * j + 256 * q) := by
  unfold rowO offO baseO idxO at_
  simp only [hr, ↓reduceIte, h, Option.bind_some]
  rw [ite_eq_left (by omega), Option.bind_some, ite_eq_left (by omega)]
  congr 1; omega

theorem ldV_rb (b d : Nat) : (ldV b d).map (rbI (-(d : Int))) = (ldV b 0).map (rbI 0) := by
  unfold ldV
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  show rbI (-(d : Int)) (.evLoad _ (at_ .rdi _)) = rbI 0 (.evLoad _ (at_ .rdi _))
  rw [← rbI_at, rbI_back]; rfl
theorem stV_rb (d : Nat) : (stV d).map (rbI (-(d : Int))) = (stV 0).map (rbI 0) := by
  unfold stV
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  show rbI (-(d : Int)) (.evStore (at_ .rdi _) _) = rbI 0 (.evStore (at_ .rdi _) _)
  rw [← rbI_atS, rbI_back]; rfl

/-! ## Parts -/

/-- What a state's halves hold. -/
def Rel {m : Nat} [NeZero m] (U : Nat) (P : Par) (n : Nat) (base kb : Addr) (K : List EntS) (E : Nat → Nat → Fin m) (s : State) : Prop :=
  ∀ h < 2, HoldsS U P.al n (zv base kb h s) K (xOf K E h)

/-- What a program needs: its working space and registers, its constants (`C`) and masks. -/
structure Rdy (P : Par) (km : List (KReg × Nat)) (C : Mem → Prop) (base kb : Addr) (e : Regs) (s : State) : Prop where
  at_ : At base kb e s
  cst : C s.mem
  ks : ∀ h, KOk km (zv base kb h s)

/-- What the checks are of. -/
structure Set8 (m U : Nat) [NeZero m] where
  P : Par
  km : List (KReg × Nat)
  n : Nat
  Ys : Int
  Y : Int
  Yl : Int
  X : Nat
  zs : List (Nat × Nat)
  C : Addr → Mem → Prop
  core : Bool → Prog isa
  cv : Bool → List Instr
  prods : ProdsS P m n 8 U Ys Y Yl zs (cv true) (cv false)
  flat : ∀ s e, flatP e (core s) = some (cv s, e)
  hX : X * U < 2 ^ 63
  hal : P.al = 0
  hn : n = 8
  hwin : 2816 ≤ P.win
  hzs : ∃ z ∈ P.zs, z.1 = 0 ∧ 2816 ≤ z.2
  parL : ParL P
  ctx : ∀ base kb h s, C kb s.mem → Ctx P (zv base kb h s)
  keep : ∀ {base kb m m'}, Apart base kb → C kb m → Unch base [(1088, 5696)] m m' → C kb m'

/-- The place of slot `s`. -/
def pS (s : Nat) : Nat := 32 + 8 * s

/-- Four combinations, one a lane. -/
def quad (f : Nat → List (Nat × Nat × Int)) : List (List (Nat × Nat × Int)) := [f 0, f 1, f 2, f 3]

/-- What `PC.mv` computes. -/
def mvSp (l : List (Nat × Reg × Nat)) (o : Option (Reg × Nat)) : Sp :=
  l.map (fun p => (p.1, quad fun k => [(pS p.2.2, k, 1)])) ++ o.toList.map fun p => (pS p.2, quad fun k => [(0, k, 1)])

/-- Whether an element is in a slot, or the multiple of the prime. -/
def inSl (e : EntS) : Bool := Nat.ble 32 e.b && Nat.ble e.b 121 && Nat.blt e.k 4 && (Nat.beq (e.b % 8) 0 || Nat.beq e.b 121)

/-- The elements at `a`, at `b`. -/
def mvE (a b : Nat) (K : List EntS) : List EntS := (K.filter fun e => Nat.beq e.b a && Nat.blt e.k 4).map fun e => ⟨b, e.k, e.hi, e.lo⟩

/-- What `PC.mv` leaves. -/
def mvK (l : List (Nat × Reg × Nat)) (o : Option (Reg × Nat)) (K : List EntS) : List EntS :=
  l.flatMap (fun p => mvE (pS p.2.2) p.1 K) ++ (o.toList.flatMap (fun p => mvE 0 (pS p.2) K) ++
    K.filter fun e => inSl e && o.toList.all fun p => !Nat.beq e.b (pS p.2))

/-- The slots of `K` that `sp` does not write. -/
def keepK (sp : Sp) (K : List EntS) : List EntS := K.filter fun e => inSl e && sp.all fun o => !Nat.beq e.b o.1

/-- Whether `sp` writes only registers and slots, and where the slots are. -/
def slSp (sp : Sp) : Bool := sp.all fun o => Nat.blt o.1 32 || (Nat.ble 32 o.1 && Nat.ble o.1 112 && Nat.beq (o.1 % 8) 0)
def zsSp (sp : Sp) : List (Nat × Nat) := (sp.filter fun o => Nat.ble 32 o.1).map fun o => (32 * (o.1 - 32), 256)

/-- The places that `sp` reads, as a mask, and the elements of `K` there: its check needs no others. -/
def rdM (sp : Sp) : Nat := sp.foldr (fun o m => o.2.foldr (fun l m => l.foldr (fun t m => Nat.lor (Nat.shiftLeft 1 t.1) m) m) m) 0
def usedK (M : Nat) (K : List EntS) : List EntS := K.filter fun e => Nat.beq (Nat.land (Nat.shiftRight M e.b) 1) 1

/-- What the pointers `e` must be for `PC.mv`. -/
def MvOk (e : Regs) (l : List (Nat × Reg × Nat)) (o : Option (Reg × Nat)) : Prop :=
  (∀ p ∈ l, (p.1 = 0 ∨ p.1 = 8) ∧ p.2.1 ≠ .rdi ∧ p.2.2 ≤ 10 ∧ getV e p.2.1 = some (.ptr (1088 + 512 * p.2.2))) ∧ (l.map Prod.fst).Nodup ∧
    ∀ p ∈ o.toList, p.1 ≠ .rdi ∧ p.2 ≤ 10 ∧ getV e p.1 = some (.ptr (1088 + 512 * p.2)) ∧ ∀ q ∈ l, q.2.2 ≠ p.2

instance (e : Regs) (l : List (Nat × Reg × Nat)) (o : Option (Reg × Nat)) : Decidable (MvOk e l o) := by unfold MvOk; infer_instance

/-- A part of a step. -/
inductive PC where
  /-- Pointers to slots. -/
  | ptrs (Z : Prog isa)
  | code (sp : Sp) (Z : Prog isa)
  /-- A loop over limbs. -/
  | loop (sp : Sp) (body : List Instr)
  /-- The registers from 0 to the slot `o`, and then slots to registers, each `(b, r, s)` the slot `s` at `r` to those from `b`. -/
  | mv (l : List (Nat × Reg × Nat)) (o : Option (Reg × Nat))
  | core (s : Bool)

section
variable {m U : Nat} [NeZero m] (S : Set8 m U)

def PC.prog : PC → Prog isa
  | .ptrs Z => Z
  | .code _ Z => Z
  | .loop _ b => .seq (.block [.mov32 .rax (.imm 64)]) (limbs b)
  | .mv l o => .block (o.toList.flatMap (fun p => st p.1) ++ l.flatMap fun p => ld p.1 p.2.1)
  | .core s => S.core s

def PC.sem (E : Nat → Nat → Fin m) : PC → Nat → Nat → Fin m
  | .ptrs _ => E
  | .code sp _ => spE sp E
  | .loop sp _ => spE sp E
  | .mv l o => spE (mvSp l o) E
  | .core s => coreE s E

/-- `ArgsS` of a product. -/
noncomputable def Set8.argsF (s : Bool) (K : List EntS) : Bool :=
  facF (facW s 0 8 (if s then S.Ys else S.Y) (if s then S.Ys else S.Y) S.Yl) K (slotF S.P.al S.n S.zs)

theorem Set8.argsF_ok {s : Bool} {K : List EntS} (h : S.argsF s K = true) :
    ArgsS S.P.al S.n 8 (if s then S.Ys else S.Y) S.Yl S.zs (cOf s) K := by
  unfold Set8.argsF at h
  rw [facF_eq, facW_length] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h3, h4⟩ := facF_ok h1
  rw [facW_length] at h3 h4
  refine ⟨h3, fun i hi => ?_, slotF_ok h2⟩
  have := h4 i hi
  have hi : i < 8 := Nat.lt_of_lt_of_le hi (by cases s <;> decide)
  cases s
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals exact this
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have : i < 4 := ‹i < cOf true›; omega
    all_goals exact this

/-- The checks of combinations `sp`, by `c` of the elements `sp` reads, and `k` of what is known after them. -/
noncomputable def Set8.combF (sp : Sp) (k : List EntS → Bool) (K : List EntS) (c : Par → List EntS → List Out → Option Unit) : Bool :=
  forceSp sp fun sp => natF (rdM sp) fun M => forceK (usedK M K) fun K₁ => bif spOkF K₁ sp && slSp sp then
    forceO (spO K₁ sp) fun o => Option.rec false (fun _ => forceK (outKS K₁ o ++ keepK sp K) k) (c { S.P with zs := zsSp sp } K₁ o) else false

/-- The checks of a part, and `k` of what is known after it. -/
noncomputable def PC.okF (p : PC) (k : Regs → List EntS → Bool) (e : Regs) (K : List EntS) : Bool :=
  PC.rec (fun Z => Option.rec false (fun r => bif r.1.isEmpty then k r.2 K else false) (flatP e Z))
    (fun sp Z => S.combF sp (k ((flatP e Z).getD ([], [])).2) K fun P K o => Option.rec none (fun r => linChkSK P S.km S.n S.X K o r.1) (flatP e Z))
    (fun sp b => S.combF sp (k (setV .rax (.num 0) (setV .rax (.num 64) e))) K fun P K o =>
      Option.rec none (fun B => loopChk P S.km S.n S.X K o B) (limbB b))
    (fun l o => bif decide (MvOk e l o) then forceK (mvK l o K) (k e) else false)
    (fun s => bif S.argsF s K then
      forceK (one4S ++ K.drop (cOf s)) (k e) else false) p

theorem Set8.combF_ok {sp : Sp} {k : List EntS → Bool} {K : List EntS} {c : Par → List EntS → List Out → Option Unit} (h : S.combF sp k K c = true) :
    ∃ K₁, (∀ e ∈ K₁, e ∈ K) ∧ spOk K₁ sp = true ∧ slSp sp = true ∧ c { S.P with zs := zsSp sp } K₁ (spO K₁ sp) = some () ∧
      k (outKS K₁ (spO K₁ sp) ++ keepK sp K) = true := by
  unfold Set8.combF at h
  rw [forceSp_eq, natF_eq, forceK_eq] at h
  obtain ⟨h1, h2⟩ := bif_true h
  obtain ⟨h1, h1'⟩ := Bool.and_eq_true_iff.1 h1
  rw [forceO_eq] at h2
  refine ⟨_, fun e he => (List.mem_filter.1 he).1, spOkF_ok h1, h1', ?_⟩
  cases hc : c { S.P with zs := zsSp sp } (usedK (rdM sp) K) (spO (usedK (rdM sp) K) sp) with
  | none => rw [hc] at h2; cases h2
  | some _ =>
    rw [hc] at h2
    exact ⟨hc, by rw [← forceK_eq (outKS _ _ ++ _) k]; exact h2⟩

variable {S} {base kb : Addr} {e : Regs} {K K₁ : List EntS} {E : Nat → Nat → Fin m} {s : State}

theorem Rdy.fr {e' : Regs} (h : Rdy S.P S.km (S.C kb) base kb e s) {t : State} (ht : At base kb e' t) (hf : Fr base s t) :
    Rdy S.P S.km (S.C kb) base kb e' t :=
  ⟨ht, S.keep h.at_.kap h.cst hf.mem, fun q k m e => by
      show _ ∧ ∀ j < 4, (((t.kreg k) &&& 15).getLsbD j) = _
      rw [hf.kreg]; exact h.ks q k m e⟩

theorem Rdy.nil (h : Rdy S.P S.km (S.C kb) base kb e s) : Rdy S.P S.km (S.C kb) base kb [] s :=
  ⟨⟨h.at_.scr, h.at_.r10, h.at_.krd, h.at_.kap, fun _ _ e => (nomatch e), h.at_.sym⟩, h.cst, h.ks⟩

theorem args_val {sq : Bool} (hb : ArgsS S.P.al S.n 8 (if sq then S.Ys else S.Y) S.Yl S.zs (cOf sq) K) (h : Nat) :
    ∀ i < (one4S ++ K.drop (cOf sq)).length, (if sq then sq4 (xOf K E h) i else ml4 (xOf K E h) i) =
      xOf (one4S ++ K.drop (cOf sq)) (coreE sq E) h i := by
  intro i hi
  have hr := hb.reg
  by_cases h4 : i < 4
  · have e1 : (one4S ++ K.drop (cOf sq)).getD i .zero = one4S.getD i .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by exact h4), ← List.getD_eq_getElem?_getD]
    have e2 : (one4S.getD i .zero).b = 0 ∧ (one4S.getD i .zero).k = i := by
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals exact ⟨rfl, rfl⟩
    have r1 := hr i (by unfold cOf; split <;> omega)
    rw [ite_eq_left h4, Nat.mod_eq_of_lt h4] at r1
    unfold xOf
    rw [e1, e2.1, e2.2]
    cases sq
    · have r2 := hr (4 + i) (by show 4 + i < 8; omega)
      rw [ite_eq_right (by omega), show (4 + i) % 4 = i by omega] at r2
      simp only [Bool.false_eq_true, ↓reduceIte, ml4, h4, coreE, r1.1, r1.2.1, r2.1, r2.2.1]
    · simp only [↓reduceIte, sq4, h4, coreE, r1.1, r1.2.1]
  · have hl : cOf sq + (i - 4) < K.length := by
      rw [List.length_append, List.length_drop] at hi
      have : one4S.length = 4 := rfl
      omega
    have e1 : (one4S ++ K.drop (cOf sq)).getD i .zero = K.getD (cOf sq + (i - 4)) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by exact Nat.le_of_not_lt h4), List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      rfl
    have hm : K.getD (cOf sq + (i - 4)) .zero ∈ K.drop (cOf sq) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      exact List.mem_iff_getElem.2 ⟨i - 4, by rw [List.length_drop]; omega, by rw [List.getElem_drop]; rfl⟩
    have hs : 32 ≤ (K.getD (cOf sq + (i - 4)) .zero).b := (hb.slot _ hm).1
    have hb0 : (K.getD (cOf sq + (i - 4)) .zero).b ≠ 0 := fun e => by rw [e] at hs; exact absurd hs (by decide)
    unfold xOf coreE
    rw [e1, ite_eq_right hb0]
    cases sq
    · show (if i < 4 then _ else xOf K E h (i - 4 + 8)) = _
      rw [ite_eq_right h4, Nat.add_comm]; rfl
    · show (if i < 4 then _ else xOf K E h (i - 4 + 4)) = _
      rw [ite_eq_right h4, Nat.add_comm]; rfl

theorem rel_iff : Rel U S.P S.n base kb K E s ↔ ∀ h < 2, ∀ e ∈ K, HdS U S.P.al S.n (zv base kb h s) e (E e.b (4 * h + e.k)) := by
  constructor
  · intro H h hh e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have := H h hh i hi
    unfold xOf at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    exact this
  · intro H h hh i hi
    unfold xOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact H h hh _ (List.getElem_mem hi)

theorem hdS_mv {al n : Nat} {s t : State} {a e : EntS} {x : Fin m} (h : ∀ j < n, pl al t (e.b + j) e.k = pl al s (a.b + j) a.k) (hh : a.hi = e.hi)
    (hl : a.lo = e.lo) (H : HdS U al n s a x) : HdS U al n t e x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj, ← hh, ← hl]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => h j (List.mem_range.1 hj))

/-- A half's state before combinations `sp`, whose slots are all that they may change. -/
theorem ctx_sp {sp : Sp} (hsl : slSp sp = true) (h : Nat) (hc : S.C kb s.mem) : Ctx { S.P with zs := zsSp sp } (zv base kb h s) := by
  have hsl : ∀ z ∈ zsSp sp, z.1 + z.2 ≤ 2816 := fun z hz => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
    obtain ⟨ho, h1⟩ := List.mem_filter.1 ho
    have := List.all_eq_true.1 hsl o ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at this h1
    dsimp only; omega
  obtain ⟨z', hz', h1, h2⟩ := S.hzs
  exact (S.ctx base kb h s hc).zs (fun z hz => ⟨z', hz', by omega, by have := hsl z hz; omega⟩) fun z hz => by have := hsl z hz; omega

/-- What combinations `sp` leave: what they make, and the slots that they do not write. -/
theorem rel_sp {sp : Sp} (hsp : spOk K₁ sp = true) (hsl : slSp sp = true) (hR : Rel U S.P S.n base kb K E s) {t : State}
    (H : ∀ q < 2, ((zv base kb q t).gpr .rdi = (zv base kb q s).gpr .rdi ∧ Unch ((zv base kb q s).gpr .rdi) (zsSp sp) (zv base kb q s).mem (zv base kb q t).mem) ∧
      HoldsS U S.P.al S.n (zv base kb q t) (outKS K₁ (spO K₁ sp)) (outX (xOf K₁ E q) (spO K₁ sp))) :
    Rel U S.P S.n base kb (outKS K₁ (spO K₁ sp) ++ keepK sp K) (spE sp E) t := by
  refine rel_iff.2 fun q hq e he => ?_
  obtain ⟨⟨hv, hm⟩, H⟩ := H q hq
  rcases List.mem_append.1 he with he | he
  · have H := H.congrX (outs_valL (sp := sp) fun o ho => outs_out hsp hq o (List.mem_append_left _ ho))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have := H i hi
    unfold xOf at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    exact this
  · obtain ⟨ha, h2⟩ := List.mem_filter.1 he
    simp only [inSl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h2
    have b5 : ∀ o ∈ sp, e.b ≠ o.1 := fun o ho e' => by have := b5 o ho; rw [e', Nat.beq_refl] at this; cases this
    rw [spE_ne fun o ho => (b5 o ho).symm]
    have hn := S.hn
    have ha0 := S.hal
    refine hdS_mv (a := e) (fun j hj => pl_keep hv hm (by omega) b3 (by omega) fun z hz => ?_) rfl rfl (rel_iff.1 hR q hq e ha)
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
    obtain ⟨ho, h1⟩ := List.mem_filter.1 ho
    have := List.all_eq_true.1 hsl o ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at this h1
    have := b5 o ho
    dsimp only; omega

theorem loop_ok {sp : Sp} {b B : List Instr} (hb : limbB b = some B) (hsp : spOk K₁ sp = true) (hsl : slSp sp = true)
    (hl : loopChk { S.P with zs := zsSp sp } S.km S.n S.X K₁ (spO K₁ sp) B = some ()) (hs : Rdy S.P S.km (S.C kb) base kb e s)
    (hR₁ : Rel U S.P S.n base kb K₁ E s) (hR : Rel U S.P S.n base kb K E s) :
    WP isa ((PC.loop sp b).prog S).inlineAll s fun t => Fr base s t ∧
      Rdy S.P S.km (S.C kb) base kb (setV .rax (.num 0) (setV .rax (.num 64) e)) t ∧
      Rel U S.P S.n base kb (outKS K₁ (spO K₁ sp) ++ keepK sp K) (spE sp E) t := by
  have hal : S.P.al < 32 := by rw [S.hal]; decide
  let P' : Par := { S.P with zs := zsSp sp }
  refine WP.mono (flatP_ok (.seq (.block [.mov32 .rax (.imm 64)]) (limbs b)) (flatP_limb hb) hs.at_ (Q := fun q t => (t.gpr .rdi = (zv base kb q s).gpr .rdi ∧
    Unch ((zv base kb q s).gpr .rdi) (zsSp sp) (zv base kb q s).mem t.mem) ∧ HoldsS U S.P.al S.n t (outKS K₁ (spO K₁ sp)) (outX (xOf K₁ E q) (spO K₁ sp)))
    fun q hq => ?_) fun t ⟨a, f, H⟩ => ⟨f, hs.fr a f, rel_sp hsp hsl hR H⟩
  have hc : Ctx P' (zv base kb q s) := ctx_sp hsl q hs.cst
  have hp : ParL P' := ⟨S.parL.cst, S.parL.cb, S.parL.lim⟩
  obtain ⟨σ, t, hC⟩ := loopChk_ok hl
  rw [S.hn] at hC ⊢
  have hH := holdsW_iff.1 (S.hn ▸ hR₁ q hq)
  refine WP.mono (passes_ok hC hp (fun _ _ => S.hX) hal hc hH (limbB_ok (E := [(.rax, .num 8)]) (j := 0) (by decide) rfl hb).2 8 (Nat.le_refl 8)
    (u := zv base kb q s) ⟨VsL.refl _ _, hs.ks q, fun ⟨_, h, h'⟩ => absurd h (Nat.not_le.2 h'), fun _ _ _ hi h => absurd h.1 (Nat.not_le.2 hi), fun _ _ _ _ _ _ _ => rfl⟩)
    fun v h => ?_
  have := h.fin hC (by decide) hal (fun _ _ => S.hX) hc hH fun i hi => ⟨Nat.zero_le i, hi⟩
  exact ⟨⟨this.1.rdi, this.1.mem⟩, holdsW_iff.2 this.2⟩

theorem code_ok {sp : Sp} {Z : Prog isa} {js : List Instr} {e' : Regs} (hf : flatP e Z = some (js, e')) (hsp : spOk K₁ sp = true) (hsl : slSp sp = true)
    (hl : linChkSK { S.P with zs := zsSp sp } S.km S.n S.X K₁ (spO K₁ sp) js = some ()) (hs : Rdy S.P S.km (S.C kb) base kb e s)
    (hR₁ : Rel U S.P S.n base kb K₁ E s) (hR : Rel U S.P S.n base kb K E s) :
    WP isa Z.inlineAll s fun t => Fr base s t ∧ Rdy S.P S.km (S.C kb) base kb e' t ∧
      Rel U S.P S.n base kb (outKS K₁ (spO K₁ sp) ++ keepK sp K) (spE sp E) t := by
  refine WP.mono (flatP_ok Z hf hs.at_ (Q := fun q t => (t.gpr .rdi = (zv base kb q s).gpr .rdi ∧
    Unch ((zv base kb q s).gpr .rdi) (zsSp sp) (zv base kb q s).mem t.mem) ∧ HoldsS U S.P.al S.n t (outKS K₁ (spO K₁ sp)) (outX (xOf K₁ E q) (spO K₁ sp)))
    fun q hq => ?_) fun t ⟨a, f, H⟩ => ⟨f, hs.fr a f, rel_sp hsp hsl hR H⟩
  have hc := ctx_sp (S := S) (base := base) hsl q hs.cst
  refine WP.mono (lin_okSK (P := { S.P with zs := zsSp sp }) S.hX (show S.P.al < 32 by rw [S.hal]; decide) hc (hs.ks q) (hR₁ q hq) hl) fun v ⟨⟨_, r⟩, H⟩ => ?_
  have := r.vs hc.small
  exact ⟨⟨by rw [this.gpr], this.mem⟩, H⟩

/-- One slot's load, in the halves. -/
theorem ld_ok (hs : Rdy S.P S.km (S.C kb) base kb e s) {b q : Nat} {r : Reg} (hb : b = 0 ∨ b = 8) (hr : r ≠ .rdi) (hq : q ≤ 10)
    (hg : getV e r = some (.ptr (1088 + 512 * q))) :
    WP isa (.block (ld b r)) s fun t => At base kb e t ∧ Fr base s t ∧ ∀ h < 2,
      (∀ p, 32 ≤ p → p ≤ 200 → ∀ k < 4, pl S.P.al (zv base kb h t) p k = pl S.P.al (zv base kb h s) p k) ∧
      (∀ p < 32, p < b ∨ b + 8 ≤ p → ∀ k < 4, pl S.P.al (zv base kb h t) p k = pl S.P.al (zv base kb h s) p k) ∧
      ∀ j < 8, ∀ k < 4, pl S.P.al (zv base kb h t) (b + j) k = pl S.P.al (zv base kb h s) (pS q + j) k := by
  have hal := S.hal
  have hwin := S.hwin
  refine flatL_ok (ld b r) (E := e) (js := ldV b (256 * q)) (flatL_vec fun j hj => ?_) hs.at_ (Q := fun h t =>
      (∀ p, 32 ≤ p → p ≤ 200 → ∀ k < 4, pl S.P.al t p k = pl S.P.al (zv base kb h s) p k) ∧
      (∀ p < 32, p < b ∨ b + 8 ≤ p → ∀ k < 4, pl S.P.al t p k = pl S.P.al (zv base kb h s) p k) ∧
      ∀ j < 8, ∀ k < 4, pl S.P.al t (b + j) k = pl S.P.al (zv base kb h s) (pS q + j) k) fun h hh => ?_
  · show (rowO e _).map _ = _
    rw [row_slot hr hq hg (List.mem_range.1 hj)]; rfl
  · have hc := S.ctx base kb h s hs.cst
    have hC : ldChk b 8 (ldV b 0) = some () := by rcases hb with rfl | rfl; exacts [ldV_chk.1, ldV_chk.2]
    refine WP.mono (ld_mvD (b := .rdi) (δ := -((256 * q : Nat) : Int)) (a := 256 * q) ?_ hC (ldV_rb b _) hc (by omega) (by omega) (by omega) (by omega) ?_)
      fun v ⟨kp, hv, h1, h2⟩ => ⟨fun p hp hp' k hk => ?_, h1, fun j hj k hk => ?_⟩
    · unfold ldV; rw [List.all_map]; exact List.all_eq_true.2 fun _ _ => rfl
    · rw [BitVec.add_assoc, rb_back]; exact (BitVec.add_zero _).symm
    · exact pl_keep (by rw [hv.gpr]) hv.mem hp hk (by omega) fun _ h => absurd h List.not_mem_nil
    · rw [h2 j hj k hk, show 256 * q / 32 + 32 = pS q by unfold pS; omega]

/-- One slot's store. -/
theorem st_ok (hs : Rdy S.P S.km (S.C kb) base kb e s) {q : Nat} {r : Reg} (hr : r ≠ .rdi) (hq : q ≤ 10)
    (hg : getV e r = some (.ptr (1088 + 512 * q))) :
    WP isa (.block (st r)) s fun t => At base kb e t ∧ Fr base s t ∧ ∀ h < 2,
      (∀ p, 32 ≤ p → p ≤ 200 → p < pS q ∨ pS q + 8 ≤ p → ∀ k < 4, pl S.P.al (zv base kb h t) p k = pl S.P.al (zv base kb h s) p k) ∧
      ∀ j < 8, ∀ k < 4, pl S.P.al (zv base kb h t) (pS q + j) k = pl S.P.al (zv base kb h s) j k := by
  have hal := S.hal
  have hwin := S.hwin
  refine flatL_ok (st r) (E := e) (js := stV (256 * q)) (flatL_vec fun j hj => ?_) hs.at_ (Q := fun h t =>
      (∀ p, 32 ≤ p → p ≤ 200 → p < pS q ∨ pS q + 8 ≤ p → ∀ k < 4, pl S.P.al t p k = pl S.P.al (zv base kb h s) p k) ∧
      ∀ j < 8, ∀ k < 4, pl S.P.al t (pS q + j) k = pl S.P.al (zv base kb h s) j k) fun h hh => ?_
  · show (rowO e _).map _ = _
    rw [row_slot hr hq hg (List.mem_range.1 hj)]; rfl
  · have hc := S.ctx base kb h s hs.cst
    refine WP.mono (st_mvD (b := .rdi) (δ := -((256 * q : Nat) : Int)) (o := 256 * q) ?_ stV_chk (stV_rb _) hc (by omega) (by omega) (by omega) (by omega) ?_)
      fun v ⟨kp, hv, h2⟩ => ⟨fun p hp hp' ha k hk => ?_, fun j hj k hk => ?_⟩
    · unfold stV; rw [List.all_map]; exact List.all_eq_true.2 fun _ _ => rfl
    · rw [BitVec.add_assoc, rb_back]; exact (BitVec.add_zero _).symm
    · refine pl_keep (by rw [hv.gpr]) hv.mem hp hk (by omega) fun z hz => ?_
      rw [List.mem_singleton.1 hz]
      unfold pS at ha
      dsimp only
      omega
    · rw [← h2 j hj k hk, show 256 * q / 32 + 32 = pS q by unfold pS; omega]

/-- Slots' loads to different registers. -/
theorem lds_ok : ∀ {l : List (Nat × Reg × Nat)} {s : State}, Rdy S.P S.km (S.C kb) base kb e s →
    (∀ p ∈ l, (p.1 = 0 ∨ p.1 = 8) ∧ p.2.1 ≠ .rdi ∧ p.2.2 ≤ 10 ∧ getV e p.2.1 = some (.ptr (1088 + 512 * p.2.2))) → (l.map Prod.fst).Nodup →
    WP isa (.block (l.flatMap fun p => ld p.1 p.2.1)) s fun t => At base kb e t ∧ Fr base s t ∧ ∀ h < 2,
      (∀ p, 32 ≤ p → p ≤ 200 → ∀ k < 4, pl S.P.al (zv base kb h t) p k = pl S.P.al (zv base kb h s) p k) ∧
      (∀ b, b = 0 ∨ b = 8 → b ∉ l.map Prod.fst → ∀ j < 8, ∀ k < 4, pl S.P.al (zv base kb h t) (b + j) k = pl S.P.al (zv base kb h s) (b + j) k) ∧
      ∀ p ∈ l, ∀ j < 8, ∀ k < 4, pl S.P.al (zv base kb h t) (p.1 + j) k = pl S.P.al (zv base kb h s) (pS p.2.2 + j) k
  | [], s, hs, _, _ => WP.block_nil ⟨hs.at_, .refl s, fun _ _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | p :: l, s, hs, h1, h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := h1 p List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at h2
    rw [List.flatMap_cons]
    refine WP.block_append_iff.2 (WP.mono (ld_ok hs a1 a2 a3 a4) fun u ⟨au, fu, hu⟩ =>
      WP.mono (lds_ok (l := l) (hs.fr au fu) (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) h2.2) fun t ⟨at_, ft, ht⟩ => ⟨at_, fu.trans ft, fun h hh => ?_⟩)
    obtain ⟨u1, u2, u3⟩ := hu h hh
    obtain ⟨t1, t2, t3⟩ := ht h hh
    refine ⟨fun q hq hq' k hk => (t1 q hq hq' k hk).trans (u1 q hq hq' k hk), fun b hb hn j hj k hk => ?_, fun q hq j hj k hk => ?_⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hn
      exact (t2 b hb hn.2 j hj k hk).trans (u2 _ (by omega) (by have := hn.1; omega) k hk)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact (t2 _ a1 h2.1 j hj k hk).trans (u3 j hj k hk)
      · have := (h1 q (List.mem_cons_of_mem _ hq)).2.2.1
        exact (t3 q hq j hj k hk).trans (u1 _ (by unfold pS; omega) (by unfold pS; omega) k hk)

theorem mem_mvE {a b : Nat} {K : List EntS} {e : EntS} (h : e ∈ mvE a b K) : ∃ e' ∈ K, e'.b = a ∧ e'.k < 4 ∧ e = ⟨b, e'.k, e'.hi, e'.lo⟩ := by
  obtain ⟨e', h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h1
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h2
  exact ⟨e', h1, h2.1, h2.2, rfl⟩

theorem trV_one {E : Nat → Nat → Fin m} {h a k : Nat} (hk : k < 4) :
    trV E ((4 * h + k) / 4) ((quad fun k => [(a, k, 1)]).getD ((4 * h + k) % 4) []) = E a (4 * h + k) := by
  rw [show (4 * h + k) / 4 = h by omega, show (4 * h + k) % 4 = k by omega]
  have e : (quad fun k => [(a, k, 1)]).getD k [] = [(a, k, 1)] := by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals rfl
  rw [e]
  show Fin.ofNat m 1 * E a (4 * h + k) + 0 = _
  rw [ofNat_one_mul, Fin.add_zero]

theorem mv_ok {l : List (Nat × Reg × Nat)} {o : Option (Reg × Nat)} (hm : MvOk e l o) (hs : Rdy S.P S.km (S.C kb) base kb e s)
    (hR : Rel U S.P S.n base kb K E s) :
    WP isa ((PC.mv l o).prog S).inlineAll s fun t => Fr base s t ∧ Rdy S.P S.km (S.C kb) base kb e t ∧
      Rel U S.P S.n base kb (mvK l o K) (spE (mvSp l o) E) t := by
  obtain ⟨m1, m2, m3⟩ := hm
  -- the store
  have st : WP isa (.block (o.toList.flatMap fun p => st p.1)) s fun u => At base kb e u ∧ Fr base s u ∧ ∀ h < 2,
      (∀ p, 32 ≤ p → p ≤ 200 → (∀ q ∈ o.toList, p < pS q.2 ∨ pS q.2 + 8 ≤ p) → ∀ k < 4, pl S.P.al (zv base kb h u) p k = pl S.P.al (zv base kb h s) p k) ∧
      ∀ q ∈ o.toList, ∀ j < 8, ∀ k < 4, pl S.P.al (zv base kb h u) (pS q.2 + j) k = pl S.P.al (zv base kb h s) j k := by
    cases o with
    | none => exact WP.block_nil ⟨hs.at_, .refl s, fun _ _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
    | some q =>
      obtain ⟨a1, a2, a3, _⟩ := m3 q (List.mem_singleton_self q)
      show WP isa (.block (st q.1 ++ [])) s _
      rw [List.append_nil]
      refine WP.mono (st_ok hs a1 a2 a3) fun u ⟨au, fu, hu⟩ => ⟨au, fu, fun h hh => ⟨fun p hp hp' ha => (hu h hh).1 p hp hp' (ha q (List.mem_singleton_self q)),
        fun q' hq' => ?_⟩⟩
      rw [List.mem_singleton.1 hq']; exact (hu h hh).2
  refine WP.block_append_iff.2 (WP.mono st fun u ⟨au, fu, hu⟩ => WP.mono (lds_ok (l := l) (hs.fr au fu) m1 m2) fun t ⟨at_, ft, ht⟩ =>
    ⟨fu.trans ft, hs.fr at_ (fu.trans ft), rel_iff.2 fun h hh e' he => ?_⟩)
  obtain ⟨u1, u2⟩ := hu h hh
  obtain ⟨t1, _, t3⟩ := ht h hh
  have hR := rel_iff.1 hR h hh
  have hn := S.hn
  have nd : ((mvSp l o).map Prod.fst).Nodup := by
    unfold mvSp
    rw [List.map_append, List.map_map, List.map_map]
    refine List.nodup_append.2 ⟨m2, ?_, fun a ha b hb => ?_⟩
    · cases o with
      | none => exact List.nodup_nil
      | some q => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      have := (m1 p hp).1
      show p.1 ≠ pS q.2
      unfold pS; omega
  unfold mvK at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
    obtain ⟨a, ha, hb, hk, rfl⟩ := mem_mvE he
    have hq := (m1 p hp).2.2.1
    have := spE_mem (E := E) nd (o := (p.1, quad fun k => [(pS p.2.2, k, 1)])) (List.mem_append_left _ (List.mem_map_of_mem (f := fun p : Nat × Reg × Nat => (p.1, quad fun k => [(pS p.2.2, k, 1)])) hp)) (4 * h + a.k)
    dsimp only at this ⊢
    rw [this, trV_one hk, ← hb]
    refine hdS_mv (a := a) (fun j hj => ?_) rfl rfl (hR a ha)
    have hj : j < 8 := by omega
    rw [hb]
    exact (t3 p hp j hj _ hk).trans (u1 _ (by unfold pS; omega) (by unfold pS; omega) (fun q hq' => by have := (m3 q hq').2.2.2 p hp; unfold pS; omega) _ hk)
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 he
      obtain ⟨a, ha, hb, hk, rfl⟩ := mem_mvE he
      have hq' := (m3 q hq).2.1
      have := spE_mem (E := E) nd (o := (pS q.2, quad fun k => [(0, k, 1)])) (List.mem_append_right _ (List.mem_map_of_mem (f := fun p : Reg × Nat => (pS p.2, quad fun k => [(0, k, 1)])) hq)) (4 * h + a.k)
      dsimp only at this ⊢
      rw [this, trV_one hk, ← hb]
      refine hdS_mv (a := a) (fun j hj => ?_) rfl rfl (hR a ha)
      have hj : j < 8 := by omega
      rw [hb, Nat.zero_add]
      exact (t1 _ (by show 32 ≤ pS q.2 + j; unfold pS; omega) (by show pS q.2 + j ≤ 200; unfold pS; omega) _ hk).trans (u2 q hq j hj _ hk)
    · obtain ⟨ha, h2⟩ := List.mem_filter.1 he
      simp only [inSl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at h2
      obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h2
      have b5 : ∀ q ∈ o.toList, e'.b ≠ pS q.2 := fun q hq e => by have := b5 q hq; rw [e, Nat.beq_refl] at this; cases this
      rw [spE_ne fun o' ho' => ?_]
      · refine hdS_mv (a := e') (fun j hj => ?_) rfl rfl (hR e' ha)
        exact (t1 _ (by omega) (by omega) _ b3).trans (u1 _ (by omega) (by omega) (fun q hq => by
          have := b5 q hq; have := (m3 q hq).2.1; unfold pS at *; omega) _ b3)
      · rcases List.mem_append.1 ho' with ho' | ho'
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho'
          have := (m1 p hp).1; dsimp only; omega
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ho'
          exact (b5 q hq).symm

theorem PC.ok {p : PC} {k : Regs → List EntS → Bool} (hk : p.okF S k e K = true) (hs : Rdy S.P S.km (S.C kb) base kb e s)
    (hR : Rel U S.P S.n base kb K E s) :
    ∃ e' K', k e' K' = true ∧ WP isa (p.prog S).inlineAll s fun t => Fr base s t ∧ Rdy S.P S.km (S.C kb) base kb e' t ∧
      Rel U S.P S.n base kb K' (p.sem E) t := by
  cases p with
  | ptrs Z =>
    have h2 : (Option.rec false (fun r => bif r.1.isEmpty then k r.2 K else false) (flatP e Z) : Bool) = true := hk
    cases hf : flatP e Z with
    | none => rw [hf] at h2; cases h2
    | some r =>
      obtain ⟨js, e'⟩ := r
      rw [hf] at h2
      obtain ⟨h3, h4⟩ := bif_true h2
      obtain rfl := List.isEmpty_iff.1 h3
      exact ⟨e', K, h4, WP.mono (flatP_ok Z hf hs.at_ (Q := fun q t => HoldsS U S.P.al S.n t K (xOf K E q))
        fun q hq => WP.block_nil (hR q hq)) fun t ⟨a, f, H⟩ => ⟨f, hs.fr a f, H⟩⟩
  | code sp Z =>
    have hk : S.combF sp (k ((flatP e Z).getD ([], [])).2) K (fun P K o => Option.rec none (fun r => linChkSK P S.km S.n S.X K o r.1) (flatP e Z)) = true := hk
    obtain ⟨K₁, h0, h1, h2, h3, h4⟩ := S.combF_ok hk
    cases hf : flatP e Z with
    | none => rw [hf] at h3; cases h3
    | some r =>
      rw [hf] at h3 h4
      exact ⟨_, _, h4, code_ok hf h1 h2 h3 hs (rel_iff.2 fun h hh e he => rel_iff.1 hR h hh e (h0 e he)) hR⟩
  | loop sp b =>
    have hk : S.combF sp (k (setV .rax (.num 0) (setV .rax (.num 64) e))) K (fun P K o =>
      Option.rec none (fun B => loopChk P S.km S.n S.X K o B) (limbB b)) = true := hk
    obtain ⟨K₁, h0, h1, h2, h3, h4⟩ := S.combF_ok hk
    cases hb : limbB b with
    | none => rw [hb] at h3; cases h3
    | some B =>
      rw [hb] at h3
      exact ⟨_, _, h4, loop_ok hb h1 h2 h3 hs (rel_iff.2 fun h hh e he => rel_iff.1 hR h hh e (h0 e he)) hR⟩
  | mv l o =>
    obtain ⟨h1, h2⟩ := bif_true hk
    have h2 : forceK (mvK l o K) (k e) = true := h2
    rw [forceK_eq] at h2
    exact ⟨_, _, h2, mv_ok (of_decide_eq_true h1) hs hR⟩
  | core sq =>
    obtain ⟨h1, h2⟩ := bif_true hk
    have h1 := S.argsF_ok h1
    have h2 : forceK (one4S ++ K.drop (cOf sq)) (k e) = true := h2
    rw [forceK_eq] at h2
    refine ⟨e, _, h2, WP.mono (flatP_ok (S.core sq) (S.flat sq e) hs.at_ (Q := fun q t => HoldsS U S.P.al S.n t (one4S ++ K.drop (cOf sq))
      (fun i => if sq then sq4 (xOf K E q) i else ml4 (xOf K E q) i)) fun q hq => ?_)
      fun t ⟨a, f, H⟩ => ⟨f, hs.fr a f, fun q hq => (H q hq).congrX (args_val h1 q)⟩⟩
    cases sq
    · exact WP.mono (S.prods.mul_ok (S.ctx base kb q s hs.cst) h1 (hR q hq)) fun _ r => r.2
    · exact WP.mono (S.prods.sqr_ok (S.ctx base kb q s hs.cst) h1 (hR q hq)) fun _ r => r.2

variable (S)

/-- Parts in order. -/
def pcs : List PC → Prog isa
  | [] => .block []
  | [p] => p.prog S
  | p :: l => .seq (p.prog S) (pcs l)

def pcsE (l : List PC) (E : Nat → Nat → Fin m) : Nat → Nat → Fin m := l.foldl PC.sem E

noncomputable def pcsF (l : List PC) (k : List EntS → Bool) : Regs → List EntS → Bool :=
  List.rec (motive := fun _ => Regs → List EntS → Bool) (fun _ K => k K) (fun p _ ih => p.okF S ih) l

variable {S}

theorem pcs_ok : ∀ {l : List PC} {k : List EntS → Bool} {e : Regs} {K : List EntS} {E : Nat → Nat → Fin m} {s : State},
    pcsF S l k e K = true → Rdy S.P S.km (S.C kb) base kb e s → Rel U S.P S.n base kb K E s →
    WP isa (pcs S l).inlineAll s fun t => ∃ K', k K' = true ∧ Fr base s t ∧ Rdy S.P S.km (S.C kb) base kb [] t ∧
      Rel U S.P S.n base kb K' (pcsE l E) t
  | [], _, _, K, _, s, h, hs, hR => WP.block_nil ⟨K, h, Fr.refl s, hs.nil, hR⟩
  | [p], k, e, K, E, s, h, hs, hR => by
    obtain ⟨e', K', h1, h2⟩ := PC.ok (k := fun _ K => k K) h hs hR
    exact WP.mono h2 fun t ⟨f, r, R⟩ => ⟨K', h1, f, r.nil, R⟩
  | p :: q :: l, k, e, K, E, s, h, hs, hR => by
    obtain ⟨e', K', h1, h2⟩ := PC.ok (k := pcsF S (q :: l) k) h hs hR
    exact WP.seq (WP.mono h2 fun t ⟨f, r, R⟩ => WP.mono (pcs_ok h1 r R) fun u ⟨K'', a, f', r', R'⟩ => ⟨K'', a, f.trans f', r', R'⟩)

end

end VG.Proof.Fe48.X86_64.HalfC
