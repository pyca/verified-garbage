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

theorem outs_val {sp : Sp} (hs : spOk K sp = true) (hh : h < 2) : ∀ i < (outKS K (outsOf K sp)).length,
    outX (xOf K E h) (outsOf K sp) i = xOf (outKS K (outsOf K sp)) (spE sp E) h i := by
  intro i hi
  have hi' : i < (outsOf K sp).length := by rwa [outKS_length] at hi
  have := outs_out (E := E) hs hh _ (List.getElem_mem hi')
  unfold OutV at this
  unfold outX xOf outKS
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  exact this

end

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
  hal : P.al < 32
  ctx : ∀ base kb h s, C kb s.mem → Ctx P (zv base kb h s)
  keep : ∀ {base kb m m'}, Apart base kb → C kb m → Unch base [(1088, 5696)] m m' → C kb m'

/-- A part of a step. -/
inductive PC where
  /-- Pointers to slots. -/
  | ptrs (Z : Prog isa)
  | code (sp : Sp) (Z : Prog isa)
  | core (s : Bool)

section
variable {m U : Nat} [NeZero m] (S : Set8 m U)

def PC.prog : PC → Prog isa
  | .ptrs Z => Z
  | .code _ Z => Z
  | .core s => S.core s

def PC.sem (E : Nat → Nat → Fin m) : PC → Nat → Nat → Fin m
  | .ptrs _ => E
  | .code sp _ => spE sp E
  | .core s => coreE s E

/-- The checks of a part, and `k` of what is known after it. -/
noncomputable def PC.okF (p : PC) (k : Regs → List EntS → Bool) (e : Regs) (K : List EntS) : Bool :=
  PC.rec (fun Z => Option.rec false (fun r => bif r.1.isEmpty then k r.2 K else false) (flatP e Z)) (fun sp Z => bif spOk K sp then Option.rec false (fun r => forceO (outsOf K sp) fun o =>
      Option.rec false (fun _ => outF K o (k r.2)) (linChkSK S.P S.km S.n S.X K o r.1)) (flatP e Z) else false)
    (fun s => bif decide (ArgsS S.P.al S.n 8 (if s then S.Ys else S.Y) S.Yl S.zs (cOf s) K) then
      forceK (one4S ++ K.drop (cOf s)) (k e) else false) p

variable {S} {base kb : Addr} {e : Regs} {K : List EntS} {E : Nat → Nat → Fin m} {s : State}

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
    obtain ⟨h1, h2⟩ := bif_true hk
    cases hf : flatP e Z with
    | none => rw [hf] at h2; cases h2
    | some r =>
      obtain ⟨js, e'⟩ := r
      rw [hf] at h2
      have h2 : (forceO (outsOf K sp) fun o => Option.rec false (fun _ => outF K o (k e')) (linChkSK S.P S.km S.n S.X K o js)) = true := h2
      rw [forceO_eq, outF_eq] at h2
      obtain ⟨h3, h4⟩ := okF_lin.1 h2
      refine ⟨e', _, h4, WP.mono (flatP_ok Z hf hs.at_ (Q := fun q t => HoldsS U S.P.al S.n t (outKS K (outsOf K sp))
        (outX (xOf K E q) (outsOf K sp))) fun q hq => ?_) fun t ⟨a, f, H⟩ => ⟨f, hs.fr a f, fun q hq => (H q hq).congrX (outs_val h1 hq)⟩⟩
      exact WP.mono (lin_okSK S.hX S.hal (S.ctx base kb q s hs.cst) (hs.ks q) (hR q hq) h3) fun _ r => r.2
  | core sq =>
    obtain ⟨h1, h2⟩ := bif_true hk
    have h1 := of_decide_eq_true h1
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
