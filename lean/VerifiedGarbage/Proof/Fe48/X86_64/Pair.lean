module

public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.Framework.X86_64.Avx512
public import VerifiedGarbage.Impl.Fe48.X86_64.SlotProg
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: the paired 512-bit product, generic over its operands' slots

/-!
# Two products of slots at once, one in each half of the `zmm` registers

A product of four field elements by four others takes the same instructions on `zmm` registers as on `ymm` ones, and
does two at once: the first's factors in the low halves of the registers, the second's in the high ones
(`SlotProg.pairCode`). A half of the registers is a state of its own (`hv`), in which code that only computes on
registers and broadcasts constants does what the same code on `ymm` registers does (`narR`, `simR`); so a product's
proof on `ymm` registers (`Prods`) is a proof for each half. The factors go into the high halves with `vinserti64x4`
(`insV`) and the results come out of them with `vextracti64x4` (`extV`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)
open VG.Impl.Fe48.X86_64.SlotProg (insV extV)

/-! ## A half of the registers -/

/-- Half `h` of the vector registers, as `ymm` registers; the rest of the state as it is. -/
def hv (h : Nat) (s : State) : State :=
  { s with
    xmm := fun r => s.zlane r (2 * h)
    ymmHi := fun r => s.zlane r (2 * h + 1)
    zmmHi := fun _ => 0
    ymmH := fun r => s.zlaneH r (2 * h + 1) ++ s.zlaneH r (2 * h)
    zmmHiH := fun _ => 0 }

section
variable {h : Nat}

theorem hv_vy (s : State) (r : VReg) : (hv h s).vy r = s.vz r (2 * h + 1) ++ s.vz r (2 * h) := by cases r <;> rfl

theorem hv_gpr (s : State) : (hv h s).gpr = s.gpr := rfl
theorem hv_mem (s : State) : (hv h s).mem = s.mem := rfl
theorem hv_rd (s : State) : (hv h s).rd = s.rd := rfl
theorem hv_wr (s : State) : (hv h s).wr = s.wr := rfl

theorem hv_set (hh : h < 2) (s : State) (d : VReg) (L : Nat → BitVec 128) :
    hv h (s.setVz d (L 0) (L 1) (L 2) (L 3)) = (hv h s).setVy d (L (2 * h + 1) ++ L (2 * h)) := by
  have key (r : VReg) {i : Nat} (hi : i < 4) := vz_setVz s d r L hi
  have e0 := lane_app0 (L (2 * h + 1)) (L (2 * h))
  have e1 := lane_app1 (L (2 * h + 1)) (L (2 * h))
  cases d with
  | lo d =>
    have k0 (r : XReg) : (s.setVz (.lo d) (L 0) (L 1) (L 2) (L 3)).zlane r (2 * h) = if r = d then L (2 * h) else s.zlane r (2 * h) := by
      have := key (.lo r) (i := 2 * h) (by omega); simp only [VReg.lo.injEq] at this; exact this
    have k1 (r : XReg) : (s.setVz (.lo d) (L 0) (L 1) (L 2) (L 3)).zlane r (2 * h + 1) = if r = d then L (2 * h + 1) else s.zlane r (2 * h + 1) := by
      have := key (.lo r) (i := 2 * h + 1) (by omega); simp only [VReg.lo.injEq] at this; exact this
    unfold hv
    simp only [k0, k1, State.setVy, State.setV, e0, e1]
    simp only [State.setVz, State.setZ, ite_self]
    rfl
  | hi d =>
    have k0 (r : HReg) : (s.setVz (.hi d) (L 0) (L 1) (L 2) (L 3)).zlaneH r (2 * h) = if r = d then L (2 * h) else s.zlaneH r (2 * h) := by
      have := key (.hi r) (i := 2 * h) (by omega); simp only [VReg.hi.injEq] at this; exact this
    have k1 (r : HReg) : (s.setVz (.hi d) (L 0) (L 1) (L 2) (L 3)).zlaneH r (2 * h + 1) = if r = d then L (2 * h + 1) else s.zlaneH r (2 * h + 1) := by
      have := key (.hi r) (i := 2 * h + 1) (by omega); simp only [VReg.hi.injEq] at this; exact this
    unfold hv
    simp only [k0, k1, State.setVy]
    simp only [State.setVz, State.setZH, ite_self]
    congr 1
    funext r
    by_cases e : r = d <;> simp only [e, ite_true, ite_false]

theorem hv_exec (hh : h < 2) {s s' : State} {d : VReg} (L : Nat → BitVec 128) {v : BitVec 256}
    (e : s' = s.setVz d (L 0) (L 1) (L 2) (L 3)) (ev : L (2 * h + 1) ++ L (2 * h) = v) :
    hv h s' = (hv h s).setVy d v := by rw [e, ← ev]; exact hv_set hh s d L

theorem hv_l0 (s : State) (r : VReg) : lane256 ((hv h s).vy r) 0 = s.vz r (2 * h) := by rw [hv_vy]; exact lane_app0 _ _
theorem hv_l1 (s : State) (r : VReg) : lane256 ((hv h s).vy r) 1 = s.vz r (2 * h + 1) := by rw [hv_vy]; exact lane_app1 _ _

/-- The low half's `ymm` registers are the registers' own. -/
theorem qv_hv0 (s : State) (r : VReg) (k : Nat) : qv (hv 0 s) r k = qv s r k := by
  unfold qv
  rw [hv_vy]
  congr 1
  rw [Nat.mul_zero, Nat.zero_add, vz_lo s r (by decide : 1 < 2), vz_lo s r (by decide : 0 < 2)]
  exact VG.Proof.Bignum.X86_64.Ifma.extract_cat (s.vy r)

/-- The places of the low half are those of the registers. -/
theorem pl_hv0 (al : Nat) (s : State) (p k : Nat) : pl al (hv 0 s) p k = pl al s p k := by
  by_cases hp : p < 32
  · rw [pl_reg' al _ hp, pl_reg' al _ hp, qv_hv0]
  · rw [pl_slotA al _ (by omega), pl_slotA al _ (by omega)]; rfl

theorem hd_hv0 {m : Nat} [NeZero m] {al n : Nat} {s : State} {a : Ent} {x : Fin m} :
    Hd al n (hv 0 s) a x ↔ Hd al n s a x :=
  ⟨Hd.congr rfl fun _ _ => (pl_hv0 al s _ _).symm, Hd.congr rfl fun _ _ => pl_hv0 al s _ _⟩

theorem holds_hv0 {m : Nat} [NeZero m] {al n : Nat} {s : State} {K : List Ent} {x : Nat → Fin m} :
    Holds al n (hv 0 s) K x ↔ Holds al n s K x :=
  ⟨fun H i hi => hd_hv0.1 (H i hi), fun H i hi => hd_hv0.2 (H i hi)⟩

end

/-! ## Code on registers, as code on `ymm` registers -/

theorem vm_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : vm s (s.setVz d a b c e) = s.setVz d a b c e := by
  cases d <;> rfl

theorem mem_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : (s.setVz d a b c e).mem = s.mem := by
  cases d <;> rfl

theorem vm_trans {s t u : State} (a : vm s t = t) (b : vm t u = u) : vm s u = u := by rw [← b, ← a]; rfl

/-- The same instruction on `ymm` registers. -/
def narE : E5Op → Option EOp
  | .bin o d a b => some (.bin o d a b)
  | .shift o d a n => some (.shift o d a n)
  | .vpermq d a o => some (.vpermq d a o)
  | .vpmadd52 h d a b => some (.vpmadd52 h d a b)
  | .vpternlogq d a b n => some (.vpternlogq d a b n)
  | .vpsraq d a n => some (.vpsraq d a n)
  | .vmovdqa64 d a => some (.vmovdqa64 d a)
  | _ => none

theorem narE_ok {h : Nat} (hh : h < 2) {o : E5Op} {o' : EOp} (e : narE o = some o') (s : State) :
    hv h (o.exec s) = o'.exec (hv h s) := by
  cases o with
  | bin o d a b => cases e; simp only [EOp.exec, lanes256, hv_l0, hv_l1]; exact hv_exec hh (fun i => o.sse.eval (s.vz a i) (s.vz b i)) rfl rfl
  | shift o d a n => cases e; simp only [EOp.exec, lanes256, hv_l0, hv_l1]; exact hv_exec hh (fun i => o.sse.eval (s.vz a i) n) rfl rfl
  | vpmadd52 o d a b => cases e; simp only [EOp.exec, hv_l0, hv_l1]; exact hv_exec hh (fun i => madd52 o (s.vz d i) (s.vz a i) (s.vz b i)) rfl rfl
  | vpternlogq d a b n => cases e; simp only [EOp.exec, hv_l0, hv_l1]; exact hv_exec hh (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) n) rfl rfl
  | vpsraq d a n => cases e; simp only [EOp.exec, lanes256, hv_l0, hv_l1]; exact hv_exec hh (fun i => sraQwords (s.vz a i) n) rfl rfl
  | vmovdqa64 d a => cases e; simp only [EOp.exec, hv_vy]; exact hv_exec hh (fun i => s.vz a i) rfl rfl
  | vpermq d a o =>
    cases e
    simp only [EOp.exec, hv_vy, E5Op.exec]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · generalize permQwords (s.vz a (2 * 0 + 1) ++ s.vz a (2 * 0)) o = x
      exact hv_exec hh (X86_64.pick4 (x.extractLsb' 0 128) (x.extractLsb' 128 128) _ _) rfl (VG.Proof.Bignum.X86_64.Ifma.extract_cat x)
    · generalize permQwords (s.vz a (2 * 1 + 1) ++ s.vz a (2 * 1)) o = x
      exact hv_exec hh (X86_64.pick4 _ _ (x.extractLsb' 0 128) (x.extractLsb' 128 128)) rfl (VG.Proof.Bignum.X86_64.Ifma.extract_cat x)
  | vinserti64x4 => cases e
  | vprorq => cases e

/-- The same instruction on `ymm` registers, for code that computes on registers and broadcasts 32 bytes from memory
to both halves. -/
def narR1 : Instr → Option Instr
  | .e5op o => (narE o).map .eop
  | .e5Broadcast d m => some (.evLoad d m)
  | _ => none

def narR : List Instr → Option (List Instr)
  | [] => some []
  | i :: is => (narR1 i).bind fun i' => (narR is).map (i' :: ·)

theorem narR1_ok {i i' : Instr} (e : narR1 i = some i') (s : State) :
    (∀ t, exec i s = some t → vm s t = t ∧ t.mem = s.mem) ∧ ∀ h < 2, exec i' (hv h s) = (exec i s).map (hv h) := by
  cases i with
  | e5op o =>
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨fun t ht => ?_, fun h hh => congrArg some (narE_ok hh h1 s).symm⟩
    cases ht
    show vm s (o.exec s) = o.exec s ∧ (o.exec s).mem = s.mem
    cases o <;> exact ⟨vm_setVz _ _ _ _ _ _, mem_setVz _ _ _ _ _ _⟩
  | e5Broadcast d m =>
    cases e
    refine ⟨fun t ht => ?_, fun h hh => ?_⟩
    · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 ht
      exact ⟨vm_setVz _ _ _ _ _ _, mem_setVz _ _ _ _ _ _⟩
    · show ((hv h s).load256 (s.ea m)).map _ = ((s.load256 (s.ea m)).map _).map (hv h)
      rw [Option.map_map]
      refine Option.map_congr fun v _ => (hv_exec hh (X86_64.pick4 _ _ _ _) rfl ?_).symm
      refine Eq.trans ?_ (VG.Proof.Bignum.X86_64.Ifma.extract_cat _)
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl
  | _ => cases e

/-- Code that computes on registers and broadcasts constants does in each half what its code on `ymm` registers does. -/
theorem simR : ∀ {ws ns : List Instr}, narR ws = some ns → ∀ {s : State} {Q : Nat → State → Prop},
    (∀ h < 2, WP isa (.block ns) (hv h s) (Q h)) → WP isa (.block ws) s fun t => vm s t = t ∧ t.mem = s.mem ∧ ∀ h < 2, Q h (hv h t)
  | [], _, e, s, _, H => by
    cases e
    exact WP.block_nil ⟨by cases s; rfl, rfl, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | i :: is, ns, e, s, Q, H => by
    obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ns', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨hvm, hex⟩ := narR1_ok h1 s
    obtain ⟨n0, e0, -⟩ := WP.block_cons_iff.1 (H 0 (by decide))
    replace e0 : exec i' (hv 0 s) = some n0 := e0
    rw [hex 0 (by decide)] at e0
    obtain ⟨t, et, -⟩ := Option.map_eq_some_iff.1 e0
    refine WP.block_cons_iff.2 ⟨t, et, WP.mono (simR h3 fun h hh => ?_) fun u ⟨f2, m2, q⟩ => ⟨vm_trans (hvm t et).1 f2, m2.trans (hvm t et).2, q⟩⟩
    obtain ⟨n, e2, w⟩ := WP.block_cons_iff.1 (H h hh)
    replace e2 : exec i' (hv h s) = some n := e2
    rw [hex h hh, et] at e2
    cases e2
    exact w

/-! ## The high halves loaded and stored -/

/-- What the loads into the high halves leave: those halves' quadwords those of memory through `r`, and the rest as it
was. -/
structure InsInv (s : State) (r : Reg) (b n : Nat) (t : State) : Prop where
  vm : vm s t = t
  mem : t.mem = s.mem
  lo : ∀ q, ∀ i < 2, t.vz q i = s.vz q i
  ld : ∀ j < n, ∀ k < 4, qv (hv 1 t) (vreg (b + j)) k = s.mem.readW (s.gpr r + BitVec.ofNat 64 (32 * j + 8 * k)) 64
  keep : ∀ q < 32, (q < b ∨ b + n ≤ q) → ∀ i < 4, t.vz (vreg q) i = s.vz (vreg q) i

theorem insV_ok {r : Reg} {b : Nat} {s : State} : ∀ (n : Nat), b + n ≤ 32 →
    (∀ j < n, InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 (32 * j)) 32) →
    WP isa (.block (insV r b n)) s (InsInv s r b n)
  | 0, _, _ => WP.block_nil ⟨by cases s; rfl, rfl, fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ _ _ => rfl⟩
  | n + 1, hb, hin => by
    unfold insV
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (insV_ok n (by omega) fun j hj => hin j (by omega)) fun t ht => ?_
    have hg : t.gpr = s.gpr := by rw [← ht.vm]; rfl
    have hm : t.mem = s.mem := ht.mem
    have hrd : t.rd = s.rd ∧ t.wr = s.wr := by rw [← ht.vm]; exact ⟨rfl, rfl⟩
    have h0 := hin n (Nat.lt_succ_self n)
    rw [← hrd.1, ← hrd.2] at h0
    obtain ⟨v, hv'⟩ : ∃ v, s.mem.readW (s.gpr r + BitVec.ofNat 64 (32 * n)) 256 = v := ⟨_, rfl⟩
    let L : Nat → BitVec 128 := insert64x4 (t.vz (vreg (b + n))) v 1
    have eL : ∀ i, L i = if i < 2 then t.vz (vreg (b + n)) i else lane256 v (i - 2) := fun i => by
      simp only [L, insert64x4]; rfl
    refine WP.block_cons_iff.2 ⟨t.setVz (vreg (b + n)) (L 0) (L 1) (L 2) (L 3), ?_, WP.block_nil ⟨?_, ?_, fun q i hi => ?_, fun j hj k hk => ?_, fun q hq hq' i hi => ?_⟩⟩
    · simp only [exec, ea_at, hg, hm, State.load256, h0, ite_true, Option.map_some, hv']
      rfl
    · exact vm_trans ht.vm (vm_setVz _ _ _ _ _ _)
    · rw [← hm]; cases vreg (b + n) <;> rfl
    · rw [vz_setVz _ _ _ L (by omega)]
      split
      · rename_i e; subst e; rw [eL, ite_eq_left hi]; exact ht.lo _ i hi
      · exact ht.lo q i hi
    · unfold qv
      rw [hv_vy, vz_setVz _ _ _ L (by decide), vz_setVz _ _ _ L (by decide)]
      by_cases e : j = n
      · subst e
        rw [ite_eq_left rfl, ite_eq_left rfl, eL, eL, ite_eq_right (by decide), ite_eq_right (by decide)]
        show qword256 (lane256 v 1 ++ lane256 v 0) k = _
        rw [show lane256 v 1 ++ lane256 v 0 = v from VG.Proof.Bignum.X86_64.Ifma.extract_cat v, ← hv', qword256_readW _ _ hk,
          BitVec.add_assoc, ← BitVec.ofNat_add]
      · have ne : vreg (b + j) ≠ vreg (b + n) := fun h => e (by have := vreg_inj32 _ (by omega) _ (by omega) h; omega)
        rw [ite_eq_right ne, ite_eq_right ne]
        have := ht.ld j (by omega) k hk
        unfold qv at this
        rwa [hv_vy] at this
    · rw [vz_setVz _ _ _ L hi]
      have ne : vreg q ≠ vreg (b + n) := fun h => by have := vreg_inj32 _ hq _ (by omega) h; omega
      rw [ite_eq_right ne]
      exact ht.keep q hq (by omega) i hi

/-- What the stores from the high halves leave, through `r` at `o` from `W`: the quadwords stored, and the others as
they were. -/
structure ExtInv (s : State) (W : Addr) (o b n : Nat) (t : State) : Prop where
  eq : t = { s with mem := t.mem }
  st : ∀ j < n, ∀ k < 4, t.mem.readW (W + BitVec.ofNat 64 (o + 32 * j + 8 * k)) 64 = qv (hv 1 s) (vreg (b + j)) k
  keep : ∀ d, d + 8 < 2 ^ 62 → (d + 8 ≤ o ∨ o + 32 * n ≤ d) → t.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64
  unch : VG.Proof.Weierstrass.Unch W [(o, 32 * n)] s.mem t.mem

theorem extV_ok {r : Reg} {b : Nat} {s : State} {W : Addr} {o : Nat} (hr : s.gpr r = W + BitVec.ofNat 64 o) : ∀ (n : Nat),
    o + 32 * n < 2 ^ 62 → (∀ j < n, InRegions s.wr (W + BitVec.ofNat 64 (o + 32 * j)) 32) →
    WP isa (.block (extV r b n)) s (ExtInv s W o b n)
  | 0, _, _ => WP.block_nil ⟨by cases s; rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ => rfl, fun _ _ => rfl⟩
  | n + 1, ho, hin => by
    unfold extV
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (extV_ok hr n (by omega) fun j hj => hin j (by omega)) fun t ht => ?_
    have hg : t.gpr = s.gpr := by rw [ht.eq]
    have hve : (hv 1 t).vy (vreg (b + n)) = (hv 1 s).vy (vreg (b + n)) := by rw [ht.eq]; rfl
    have hw : t.wr = s.wr := by rw [ht.eq]
    have h0 := hin n (Nat.lt_succ_self n)
    rw [← hw] at h0
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (W + BitVec.ofNat 64 (o + 32 * n)) ((hv 1 s).vy (vreg (b + n))) }, ?_, WP.block_nil ⟨?_, fun j hj k hk => ?_, fun d hd hd' => ?_, fun y hy => ?_⟩⟩
    · rw [← hve, hv_vy]
      simp only [exec, ea_at, hg, hr, VG.Offset.add_add, State.store256, h0, ite_true]
      rfl
    · rw [ht.eq]
    · show (t.mem.writeW _ _).readW _ 64 = _
      by_cases e : j = n
      · subst e
        have := readW_writeW_inside t.mem (W + BitVec.ofNat 64 (o + 32 * j)) ((hv 1 s).vy (vreg (b + j))) (k := 8 * k) (n := 8) (by omega) (by decide)
        rw [VG.Offset.add_add] at this
        rw [this, qv, qword256, show 64 * k = 8 * (8 * k) by omega]
      · have := readW_writeW_off t.mem W ((hv 1 s).vy (vreg (b + n))) (d := o + 32 * j + 8 * k) (e := o + 32 * n) (n := 8) (by omega) (by omega) (by omega)
        exact this.trans (ht.st j (by omega) k hk)
    · show (t.mem.writeW _ _).readW _ 64 = _
      have := readW_writeW_off t.mem W ((hv 1 s).vy (vreg (b + n))) (d := d) (e := o + 32 * n) (n := 8) (by omega) (by omega) (by omega)
      exact this.trans (ht.keep d hd (by omega))
    · have hy0 := hy (o, 32 * (n + 1)) (List.mem_singleton.2 rfl)
      show (t.mem.writeW _ _) y = _
      rw [writeW_byte_off _ _ _ _ ?_]
      · exact ht.unch y fun w hw => by
          rw [List.mem_singleton.1 hw]; dsimp only; omega
      · simp only [VG.Proof.Mont.ofs] at hy0
        rw [VG.Offset.toNat_sub_add y W (by omega)]
        have := (y - W).isLt
        show 256 / 8 ≤ _
        rcases hy0 with h | h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show 2 ^ 64 - (o + 32 * n) + (y - W).toNat = ((y - W).toNat - (o + 32 * n)) + 2 ^ 64 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega

/-- What a slot holds after the high halves of the registers from `b` are stored to it. -/
theorem extV_hd {m : Nat} [NeZero m] {al n pS o b : Nat} {s t : State} {e : Ent} {y : Fin m}
    (hpS : 32 ≤ pS) (hb : e.b = b) (hb' : b + n ≤ 32) (hk : e.k < 4) (ht : ExtInv s (s.gpr .rdi) (poff al (pS + n * o)) b n t)
    (hd : Hd al n (hv 1 s) e y) : Hd al n t ⟨pS + n * o, e.k, e.u⟩ y := by
  refine Hd.congr (a := e) (a' := ⟨pS + n * o, e.k, e.u⟩) rfl (fun j hj => ?_) hd
  show pl al t (pS + n * o + j) e.k = pl al (hv 1 s) (e.b + j) e.k
  have hg : t.gpr = s.gpr := by rw [ht.eq]
  rw [pl_slotA al t (by omega), hg, hb, pl_reg' al _ (by omega)]
  have := ht.st j hj e.k hk
  unfold poff at this
  rw [show al + 32 * (pS + n * o + j - 32) + 8 * e.k = al + 32 * (pS + n * o - 32) + 32 * j + 8 * e.k by omega, this]

/-- A store to slot `o` from the high halves leaves the other slots as they were. -/
theorem extV_keep {al n pS o : Nat} {s t : State} {b : Nat} (hpS : 32 ≤ pS) (hw : al + 32 * (pS - 32 + n * (o + 1)) < 2 ^ 61)
    (ht : ExtInv s (s.gpr .rdi) (poff al (pS + n * o)) b n t) {i : Nat} (hi : i ≠ o) (hiw : al + 32 * (pS - 32 + n * (i + 1)) < 2 ^ 61) :
    ∀ j < n, ∀ k < 4, pl al t (pS + n * i + j) k = pl al s (pS + n * i + j) k := by
  intro j hj k hk
  rw [Nat.mul_succ] at hw hiw
  have hg : t.gpr = s.gpr := by rw [ht.eq]
  rw [pl_slotA al t (by omega), pl_slotA al s (by omega), hg]
  unfold poff at ht
  rw [ht.keep _ (by omega) ?_]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · left
    have : n * (i + 1) ≤ n * o := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at this
    omega
  · right
    have : n * (o + 1) ≤ n * i := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at this
    omega

/-! ## Two products of slots -/

theorem vy_lanes (s : State) (r : VReg) : s.vy r = s.vz r 1 ++ s.vz r 0 := by
  rw [vz_lo s r (by decide : 1 < 2), vz_lo s r (by decide : 0 < 2)]
  exact (VG.Proof.Bignum.X86_64.Ifma.extract_cat (s.vy r)).symm

/-- The places where the memory, the registers and the low halves are the same. -/
theorem pl_lo {al : Nat} {s t : State} (hg : t.gpr = s.gpr) (hm : t.mem = s.mem) (hl : ∀ q, ∀ i < 2, t.vz q i = s.vz q i)
    (p k : Nat) : pl al t p k = pl al s p k := by
  by_cases hp : p < 32
  · rw [pl_reg' al _ hp, pl_reg' al _ hp]
    unfold qv
    rw [vy_lanes t, vy_lanes s, hl _ 1 (by decide), hl _ 0 (by decide)]
  · rw [pl_slotA al _ (by omega), pl_slotA al _ (by omega), hg, hm]

/-- The places of half `h` where the memory, the registers and the vector registers are the same. -/
theorem pl_hv_eq {al h : Nat} {s t : State} (hg : t.gpr = s.gpr) (hm : t.mem = s.mem) (hv' : ∀ q i, t.vz q i = s.vz q i)
    (p k : Nat) : pl al (hv h t) p k = pl al (hv h s) p k := by
  by_cases hp : p < 32
  · rw [pl_reg' al _ hp, pl_reg' al _ hp]
    unfold qv
    rw [hv_vy, hv_vy, hv' _ (2 * h + 1), hv' _ (2 * h)]
  · rw [pl_slotA al _ (by omega), pl_slotA al _ (by omega)]
    show (t.mem.readW (t.gpr .rdi + _) 64).toInt = (s.mem.readW (s.gpr .rdi + _) 64).toInt
    rw [hg, hm]

theorem Holds.of_eq {m : Nat} [NeZero m] {al n : Nat} {s : State} {K : List Ent} {f g : Nat → Fin m}
    (H : Holds al n s K f) (e : ∀ i < K.length, f i = g i) : Holds al n s K g := fun i hi => e i hi ▸ H i hi

theorem Holds.congr_pl {m : Nat} [NeZero m] {al n : Nat} {s t : State} {K : List Ent} {f : Nat → Fin m}
    (H : Holds al n s K f) (e : ∀ p k, pl al t p k = pl al s p k) : Holds al n t K f := fun i hi =>
  Hd.congr rfl (fun _ _ => e _ _) (H i hi)

/-- Setting pointers leaves the vector registers as they were. -/
theorem ptrs_vz {s : State} : ∀ (l : List (Reg × Nat)), WP isa (.block (ptrs l)) s fun t => ∀ q i, t.vz q i = s.vz q i
  | [] => WP.block_nil fun _ _ => rfl
  | (r, o) :: l => by
    unfold ptrs
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
    refine WP.mono (ptrs_vz l) fun t ht q i => ?_
    rw [ht]; cases q <;> rfl

theorem entV2_getD (ua ub : List Nat) {i : Nat} (hi : i < 8) :
    (entV 0 ua ++ entV 8 ub).getD i .zero = ⟨if i < 4 then 0 else 8, i % 4, if i < 4 then ua.getD (i % 4) 0 else ub.getD (i % 4) 0⟩ := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem args2 {al : Nat} {zs : List (Nat × Nat)} {ua ub : List Nat} (hua : ∀ k < 4, ua.getD k 0 ≤ ux 8) (hub : ∀ k < 4, ub.getD k 0 ≤ ux 8) :
    Args al 8 8 zs 8 (entV 0 ua ++ entV 8 ub) where
  len := by simp [entV]
  reg i hi := by
    rw [entV2_getD ua ub hi]
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    split
    · exact hua _ (Nat.mod_lt _ (by decide))
    · exact hub _ (Nat.mod_lt _ (by decide))
  slot a ha := by simp [entV] at ha

theorem one4_getD {k : Nat} (hk : k < 4) : one4.getD k .zero = ⟨0, k, ([1, 1, 1, 1] : List Nat).getD k 0⟩ := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

section
variable {P : Par} {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S : Nat} {sq ml mz : List Instr}

/-- A slot's limbs loaded into the high halves of the registers from `bb`. -/
theorem ins_hd {al pS bb a : Nat} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {us : List Nat} {w u : State}
    (hpS : 32 ≤ pS) (hb : bb + 8 ≤ 32) (hi : U[a]? = some (some us)) (hs : SHolds al 8 w pS U x)
    (hq : ∀ j < 8, ∀ k < 4, qv (hv 1 u) (vreg (bb + j)) k =
      w.mem.readW (w.gpr .rdi + BitVec.ofNat 64 (poff al (pS + 8 * a)) + BitVec.ofNat 64 (32 * j + 8 * k)) 64) :
    ∀ k < 4, Hd al 8 (hv 1 u) ⟨bb, k, us.getD k 0⟩ (x a k) := by
  intro k hk
  refine Hd.congr (a := ⟨pS + 8 * a, k, us.getD k 0⟩) (a' := ⟨bb, k, us.getD k 0⟩) rfl (fun j hj => ?_) (hs.hd a us hi k hk)
  show pl al (hv 1 u) (bb + j) k = pl al w (pS + 8 * a + j) k
  rw [pl_reg' al _ (by omega), hq j hj k hk, pl_slotA al w (by omega), VG.Offset.add_add]
  unfold poff
  congr 4
  omega

/-- What two products at once do to the slots: slot `o` holds the products of slots `a` and `b`'s elements, and `o'`
those of `a'` and `b'`. -/
theorem pair_ok (hP : Prods P m 8 8 zs sq ml) (hmz : narR mz = some ml) (hS : SlotsOk P 8 pS S zs) (hlim : ∀ b, P.lim b = 0)
    {ps : List Reg} (hps : ∀ r ∈ [Reg.rbx, .rdx, .rcx, .r8], r ∈ ps) (hrdi : Reg.rdi ∉ ps) (hcb : P.cb ∉ ps) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8))
    {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State} {a b o a' b' o' : Nat} {ua ub ua' ub' : List Nat}
    (ha : U[a]? = some (some ua)) (hb : U[b]? = some (some ub)) (ha' : U[a']? = some (some ua')) (hb' : U[b']? = some (some ub'))
    (hua : ∀ k < 4, ua.getD k 0 ≤ ux 8) (hub : ∀ k < 4, ub.getD k 0 ≤ ux 8)
    (hua' : ∀ k < 4, ua'.getD k 0 ≤ ux 8) (hub' : ∀ k < 4, ub'.getD k 0 ≤ ux 8)
    (ho : o < U.length) (ho' : o' < U.length) (hoo : o ≠ o') (hU : U.length ≤ S) (h : PInv P 8 pS ps s₀ t U x) :
    WP isa (VG.Impl.Fe48.X86_64.SlotProg.pairC P.al pS (.block mz) a b o a' b' o') t fun t' =>
      PInv P 8 pS ps s₀ t' ((U.set o' (some [1, 1, 1, 1])).set o (some [1, 1, 1, 1]))
        fun q k => if q = o' then x a' k * x b' k else if q = o then x a k * x b k else x q k := by
  have hlt : ∀ {i us}, U[i]? = some (some us) → i < S := fun hi => by
    have := (List.getElem?_eq_some_iff.1 hi).1; omega
  have hpo : ∀ (o : Nat), o < S → poff P.al (pS + 8 * o) < 2 ^ 31 := fun o h => by
    have := hS.small; have : 8 * o ≤ 8 * S := Nat.mul_le_mul_left 8 (Nat.le_of_lt h); unfold poff; omega
  let l1 : List (Reg × Nat) := [(.rbx, poff P.al (pS + 8 * a)), (.rdx, poff P.al (pS + 8 * b)), (.rcx, poff P.al (pS + 8 * a')),
    (.r8, poff P.al (pS + 8 * b'))]
  let l2 : List (Reg × Nat) := [(.rbx, poff P.al (pS + 8 * o)), (.rdx, poff P.al (pS + 8 * o'))]
  show WP isa (.seq (.block (ptrs l1 ++ ldV .rbx 0 8 ++ ldV .rdx 8 8 ++ insV .rcx 0 8 ++ insV .r8 8 8))
    (.seq (.block mz) (.block (ptrs l2 ++ extV .rdx 0 8 ++ stV .rbx 0 8)))) t _
  rw [WP.seq_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  have hl1 : ∀ e ∈ l1, e.1 ≠ .rdi ∧ e.2 < 2 ^ 31 := by
    simp only [l1, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl) <;> exact ⟨by simp, hpo _ (hlt ‹_›)⟩
  refine WP.mono (ptrs_ok l1 hl1) fun t1 p1 => ?_
  -- the registers but the pointers, and the pointers
  have g1 : ∀ r, r ∉ ps → t1.gpr r = s₀.gpr r := fun r hr => by
    refine (p1.other r fun e he h' => hr ?_).trans (h.gpr r hr)
    simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> (rw [← h']; exact hps _ (by simp))
  have grdi : t1.gpr .rdi = t.gpr .rdi := p1.other _ (by simp [l1])
  have gcb : t1.gpr P.cb = t.gpr P.cb := p1.other _ fun e he h' => hcb (by
    simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> (rw [← h']; exact hps _ (by simp)))
  have pset : ∀ r d, (r, d) ∈ l1 → t1.gpr r = t1.gpr .rdi + BitVec.ofNat 64 d := fun r d he => by
    rw [p1.set _ he fun e' he' h' => by
      simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with he | he | he | he <;> cases he <;> rcases he' with rfl | rfl | rfl | rfl <;> first | rfl | simp at h', grdi]
  have i0 : RInv P 8 pS t1 t1 U x [] (fun _ => 0) := by
    refine ⟨ctx_of_ptrs hlim h.ctx grdi gcb p1.rd p1.wr p1.mem, rfl, rfl, rfl, ?_,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun e he => absurd he List.not_mem_nil⟩
    refine h.sl.congr fun i _ _ j _ k _ => ?_
    rw [pl_slotA _ _ (by have := hS.p; omega), pl_slotA _ _ (by have := hS.p; omega), p1.mem, grdi]
  have hr1 := pset _ _ (by simp [l1] : (Reg.rbx, poff P.al (pS + 8 * a)) ∈ l1)
  have hr2 := pset _ _ (by simp [l1] : (Reg.rdx, poff P.al (pS + 8 * b)) ∈ l1)
  have hr3 := pset _ _ (by simp [l1] : (Reg.rcx, poff P.al (pS + 8 * a')) ∈ l1)
  have hr4 := pset _ _ (by simp [l1] : (Reg.r8, poff P.al (pS + 8 * b')) ∈ l1)
  -- the first product's factors into the low halves
  refine WP.mono (RInv.ld hS i0 ha (fun k _ => Nat.le_refl _) (hlt ha) (by decide) (fun e he => absurd he List.not_mem_nil) hr1)
    fun t2 r2 => ?_
  refine WP.mono (RInv.ld hS r2 hb (fun k _ => Nat.le_refl _) (hlt hb) (by decide) (fun e he => by
    simp only [entV, List.nil_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact Or.inl (Nat.le_refl _)) hr2) fun t3 r3 => ?_
  -- the second's into the high halves
  refine WP.mono (insV_ok 8 (by decide) (ld_regions r3.ctx (by rw [r3.gpr]; exact hr3) (hS.ofs (hlt ha')).1)) fun t4 q4 => ?_
  have g4 : t4.gpr = t3.gpr := by rw [← q4.vm]; rfl
  have rw4 : t4.rd = t3.rd ∧ t4.wr = t3.wr := by rw [← q4.vm]; exact ⟨rfl, rfl⟩
  have c4 : Ctx P t4 := ctx_of_eq r3.ctx g4 rw4.1 rw4.2 q4.mem
  refine WP.mono (insV_ok 8 (by decide) (ld_regions c4 (by rw [g4, r3.gpr]; exact hr4) (hS.ofs (hlt hb')).1)) fun t5 q5 => ?_
  have g5 : t5.gpr = t3.gpr := by rw [← q5.vm, ← g4]; rfl
  have rw5 : t5.rd = t3.rd ∧ t5.wr = t3.wr := by rw [← q5.vm, ← rw4.1, ← rw4.2]; exact ⟨rfl, rfl⟩
  have m5 : t5.mem = t3.mem := q5.mem.trans q4.mem
  have c5 : Ctx P t5 := ctx_of_eq r3.ctx g5 rw5.1 rw5.2 m5
  have pl5 : ∀ p k, pl P.al t5 p k = pl P.al t3 p k := pl_lo g5 m5 fun q i hi => (q5.lo q i hi).trans (q4.lo q i hi)
  -- each half's factors
  have H0 : Holds P.al 8 (hv 0 t5) (entV 0 ua ++ entV 8 ub) fun i => if i < 4 then x a i else x b (i - 4) := by
    refine holds_hv0.2 (Holds.congr_pl ?_ pl5)
    have := r3.rg
    simp only [List.nil_append] at this
    refine this.of_eq fun i hi => ?_
    simp [entV]
  have H1 : Holds P.al 8 (hv 1 t5) (entV 0 ua' ++ entV 8 ub') fun i => if i < 4 then x a' i else x b' (i - 4) := by
    have hA := ins_hd (u := t5) hS.p (by decide : 0 + 8 ≤ 32) ha' r3.sl fun j hj k hk => by
      rw [show qv (hv 1 t5) (vreg (0 + j)) k = qv (hv 1 t4) (vreg (0 + j)) k by
        unfold qv; rw [hv_vy, hv_vy, q5.keep _ (by omega) (by omega) 3 (by decide), q5.keep _ (by omega) (by omega) 2 (by decide)],
        q4.ld j hj k hk, r3.gpr, hr3]
    have hB := ins_hd (u := t5) hS.p (by decide : 8 + 8 ≤ 32) hb' r3.sl fun j hj k hk => by
      rw [q5.ld j hj k hk, q4.mem, g4, r3.gpr, hr4]
    intro i hi
    have hi8 : i < 8 := by simpa [entV] using hi
    rw [entV2_getD ua' ub' hi8]
    by_cases h4 : i < 4
    · simp only [h4, ite_true]
      rw [show i % 4 = i from Nat.mod_eq_of_lt h4]
      exact hA i h4
    · simp only [h4, ite_false]
      rw [show i % 4 = i - 4 by omega]
      exact hB (i - 4) (by omega)
  -- the products
  rw [WP.seq_iff]
  refine WP.mono (simR hmz (s := t5) (Q := fun h u => Holds P.al 8 u one4 fun i => if h = 0 then x a i * x b i else x a' i * x b' i)
    fun h hh => ?_) fun t6 ⟨vm6, m6, q6⟩ => ?_
  · have hd8 : ∀ (u v : List Nat), (entV 0 u ++ entV 8 v).drop 8 = [] := fun _ _ => rfl
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · refine WP.mono (hP.mul_ok (ctx_of_eq (t := hv 0 t5) c5 rfl rfl rfl rfl) (args2 hua hub) H0) fun u ⟨_, hu⟩ => ?_
      rw [hd8, List.append_nil] at hu
      refine hu.of_eq fun i hi => ?_
      have : i < 4 := by simpa [one4] using hi
      simp [this, show ¬ 4 + i < 4 by omega]
    · refine WP.mono (hP.mul_ok (ctx_of_eq (t := hv 1 t5) c5 rfl rfl rfl rfl) (args2 hua' hub') H1) fun u ⟨_, hu⟩ => ?_
      rw [hd8, List.append_nil] at hu
      refine hu.of_eq fun i hi => ?_
      have : i < 4 := by simpa [one4] using hi
      simp [this, show ¬ 4 + i < 4 by omega]
  have g6 : t6.gpr = t5.gpr := by rw [← vm6]; rfl
  have rw6 : t6.rd = t5.rd ∧ t6.wr = t5.wr := by rw [← vm6]; exact ⟨rfl, rfl⟩
  have c6 : Ctx P t6 := ctx_of_eq c5 g6 rw6.1 rw6.2 m6
  -- the results stored
  rw [WP.block_append_iff, WP.block_append_iff]
  have hl2 : ∀ e ∈ l2, e.1 ≠ .rdi ∧ e.2 < 2 ^ 31 := by
    simp only [l2, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact ⟨by simp, hpo _ (by omega)⟩
  refine WP.mono (wp_and (ptrs_ok l2 hl2) (ptrs_vz l2)) fun t7 ⟨p2, v7⟩ => ?_
  have grdi7 : t7.gpr .rdi = t6.gpr .rdi := p2.other _ (by simp [l2])
  have hnot2 : ∀ r, r ∉ ps → ∀ e ∈ l2, e.1 ≠ r := fun r hr e he h' => hr (by
    simp only [l2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (rw [← h']; exact hps _ (by simp)))
  have gcb7 : t7.gpr P.cb = t6.gpr P.cb := p2.other _ (hnot2 _ hcb)
  have pset2 : ∀ r d, (r, d) ∈ l2 → t7.gpr r = t7.gpr .rdi + BitVec.ofNat 64 d := fun r d he => by
    rw [p2.set _ he fun e' he' h' => by
      simp only [l2, List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with he | he <;> cases he <;> rcases he' with rfl | rfl <;> first | rfl | simp at h', grdi7]
  have hro := pset2 _ _ (by simp [l2] : (Reg.rbx, poff P.al (pS + 8 * o)) ∈ l2)
  have hro' := pset2 _ _ (by simp [l2] : (Reg.rdx, poff P.al (pS + 8 * o')) ∈ l2)
  have g7 : ∀ r, r ∉ ps → t7.gpr r = s₀.gpr r := fun r hr => by
    rw [p2.other r (hnot2 r hr), g6, g5, r3.gpr]; exact g1 r hr
  have pl7 : ∀ p k, pl P.al t7 p k = pl P.al t6 p k := fun p k => by
    by_cases hp : p < 32
    · rw [pl_reg' _ _ hp, pl_reg' _ _ hp]; unfold qv; rw [p2.vy]
    · rw [pl_slotA _ _ (by omega), pl_slotA _ _ (by omega), p2.mem, grdi7]
  have pl6 : ∀ p, 32 ≤ p → ∀ k, pl P.al t6 p k = pl P.al t3 p k := fun p hp k => by
    rw [pl_slotA _ _ hp, pl_slotA _ _ hp, m6, m5, g6, g5]
  have c7 : Ctx P t7 := ctx_of_ptrs hlim c6 grdi7 gcb7 p2.rd p2.wr p2.mem
  have sl7 : SHolds P.al 8 t7 pS U x := r3.sl.congr fun i _ _ j _ k _ => by rw [pl7, pl6 _ (by have := hS.p; omega)]
  have hcs7 : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (t7.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (t7.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8) := by
    rw [gcb7, grdi7, g6, g5, r3.gpr, g1 _ hcb, g1 _ hrdi]; exact hcs
  have hol' : o' < S := by omega
  -- the second product, from the high halves
  refine WP.mono (extV_ok (W := t7.gpr .rdi) (o := poff P.al (pS + 8 * o')) (b := 0) hro' 8
    (by have := (hS.ofs hol').1; have := c7.small; omega)
    (fun j hj => by
      obtain ⟨g, hg, h'⟩ := c7.win (poff P.al (pS + 8 * o') + 32 * j) (by have := (hS.ofs hol').1; omega)
      exact ⟨g, hg, h'⟩)) fun t8 q8 => ?_
  have g8 : t8.gpr = t7.gpr := by rw [q8.eq]
  have rr8 : t8.rd = t7.rd ∧ t8.wr = t7.wr := by rw [q8.eq]; exact ⟨rfl, rfl⟩
  have c8 : Ctx P t8 := by
    refine ⟨?_, c7.small, ?_, ?_, ?_, ?_, ?_, c7.cb⟩
    · intro d hd; rw [rr8.2, g8]; exact c7.win d hd
    · intro b d hb hcb hd; rw [rr8.1, rr8.2, g8]; exact c7.rd b d hb hcb hd
    · intro b d hb hcb hd; rw [g8]; exact c7.sep b d hb hcb hd
    · intro d hd; rw [rr8.1, rr8.2, g8]; exact c7.crd d hd
    · intro d hd; rw [g8]; exact c7.csep d hd
    · intro i hi
      rw [← c7.cst i hi, g8]
      refine Mem.readW_congr fun j hj => q8.unch _ fun w hw => ?_
      rw [List.mem_singleton.1 hw]
      have hs := hcs7 o' hol' i hi (t7.gpr P.cb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
        (by rw [Mem.sub_ofNat_toNat _ (by omega)]; omega)
      rw [VG.Offset.lt_iff _ _ (by have := (hS.ofs hol').1; have := c7.small; omega)] at hs
      simp only [VG.Proof.Mont.ofs]
      omega
  have sl8 : SHolds P.al 8 t8 pS (U.set o' (some [1, 1, 1, 1])) fun q k => if q = o' then x a' k * x b' k else x q k := by
    refine ⟨fun i us hi k hk => ?_⟩
    rw [List.getElem?_set] at hi
    by_cases e : o' = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left ho'] at hi
      cases hi
      rw [ite_eq_left rfl]
      have h1 := q6 1 (by decide) k (by simpa [one4] using hk)
      rw [one4_getD hk] at h1
      simp only [Nat.one_ne_zero, ite_false] at h1
      refine extV_hd (e := ⟨0, k, ([1, 1, 1, 1] : List Nat).getD k 0⟩) hS.p rfl (by show 0 + 8 ≤ 32; decide) hk q8 ?_
      refine Hd.congr rfl (fun j hj => ?_) h1
      show pl P.al (hv 1 t7) (0 + j) k = pl P.al (hv 1 t6) (0 + j) k
      rw [pl_reg' _ _ (by omega), pl_reg' _ _ (by omega)]
      unfold qv
      rw [hv_vy, hv_vy, v7, v7]
    · rw [ite_eq_right e] at hi
      rw [ite_eq_right (Ne.symm e)]
      have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
      exact Hd.congr (a := ⟨pS + 8 * i, k, us.getD k 0⟩) (a' := ⟨pS + 8 * i, k, us.getD k 0⟩) rfl
        (extV_keep hS.p (hS.ofs hol').2 q8 (Ne.symm e) (hS.ofs hil).2 · · k hk) (sl7.hd i us hi k hk)
  -- the first product, from the low halves
  have i8 : RInv P 8 pS t8 t8 (U.set o' (some [1, 1, 1, 1])) (fun q k => if q = o' then x a' k * x b' k else x q k) one4
      fun i => x a i * x b i := by
    refine ⟨c8, rfl, rfl, rfl, sl8, ?_, ?_⟩
    · intro i hi
      have hi4 : i < 4 := by simpa [one4] using hi
      have h0 := holds_hv0.1 (q6 0 (by decide)) i hi
      rw [one4_getD hi4] at h0 ⊢
      simp only [ite_true] at h0
      refine Hd.congr rfl (fun j hj => ?_) h0
      show pl P.al t8 (0 + j) i = pl P.al t6 (0 + j) i
      rw [pl_reg' _ _ (by omega), pl_reg' _ _ (by omega)]
      unfold qv
      rw [q8.eq]
      show (qword256 (t7.vy (vreg (0 + j))) i).toInt = _
      rw [p2.vy]
    · intro e he
      simp only [one4, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
  have hro8 : t8.gpr .rbx = t8.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o)) := by rw [g8]; exact hro
  refine WP.mono (RInv.st hS (by rw [List.length_set]; exact hU) i8 (us := [1, 1, 1, 1]) (j := 0) (b := 0)
    (fun k hk => by rw [Nat.zero_add]; exact one4_getD hk) (by decide) (by decide) (by rw [List.length_set]; exact ho) hro8
    (by rw [g8]; exact hcs7 o (by omega))) fun t9 r9 => ?_
  refine ⟨r9.ctx, fun r hr => by rw [r9.gpr, g8]; exact g7 r hr, ?_, ?_, ?_⟩
  · rw [r9.rd, rr8.1, p2.rd, rw6.1, rw5.1, r3.rd, p1.rd, h.rd]
  · rw [r9.wr, rr8.2, p2.wr, rw6.2, rw5.2, r3.wr, p1.wr, h.wr]
  · refine ⟨fun i us hi k hk => ?_⟩
    have := r9.sl.hd i us hi k hk
    by_cases e : i = o
    · subst e
      rw [ite_eq_right hoo, ite_eq_left rfl]
      simpa using this
    · simpa [e] using this

end

end VG.Proof.Fe48.X86_64
