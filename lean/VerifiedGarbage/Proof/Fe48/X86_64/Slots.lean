module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Vectors of field elements loaded and stored through pointers

Shared routines take their operands at addresses in registers, places of the working space at `rdi`: they load
them into registers, compute, and store the result through another register. Loading through a register that
points to a place gives the registers what the place held (`loads_hd`), and storing gives the place what the
registers held (`stores_hd`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy gpr_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

theorem rd_setVy (s : State) (d : VReg) (x : BitVec 256) : (s.setVy d x).rd = s.rd := by cases d <;> rfl
theorem wr_setVy (s : State) (d : VReg) (x : BitVec 256) : (s.setVy d x).wr = s.wr := by cases d <;> rfl

/-- What loads through `r` leave. -/
def loadsTo (s : State) (r : Reg) (l : List (VReg × Nat)) (t : State) : State :=
  l.foldl (fun t e => t.setVy e.1 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256)) t

theorem loadsTo_mem (s : State) (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State), (loadsTo s r l t).mem = t.mem
  | [], _ => rfl
  | e :: l, t => by
    show (loadsTo s r l _).mem = _
    rw [loadsTo_mem s r l, mem_setVy]

theorem loadsTo_gpr (s : State) (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State), (loadsTo s r l t).gpr = t.gpr
  | [], _ => rfl
  | e :: l, t => by
    show (loadsTo s r l _).gpr = _
    rw [loadsTo_gpr s r l]; funext q; exact gpr_setVy ..

theorem loadsTo_rd (s : State) (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State), (loadsTo s r l t).rd = t.rd ∧ (loadsTo s r l t).wr = t.wr
  | [], _ => ⟨rfl, rfl⟩
  | e :: l, t => by
    show (loadsTo s r l _).rd = _ ∧ (loadsTo s r l _).wr = _
    rw [(loadsTo_rd s r l _).1, (loadsTo_rd s r l _).2, rd_setVy, wr_setVy]; exact ⟨rfl, rfl⟩

theorem loadsTo_vm (s : State) (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State), vm t (loadsTo s r l t) = loadsTo s r l t
  | [], t => rfl
  | e :: l, t => by
    show vm t (loadsTo s r l (t.setVy e.1 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256))) =
      loadsTo s r l (t.setVy e.1 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256))
    have := loadsTo_vm s r l (t.setVy e.1 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256))
    generalize loadsTo s r l (t.setVy e.1 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256)) = u at this ⊢
    rw [← this]
    generalize s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256 = x
    cases e.1 <;> rfl

/-- A register's quadwords after the loads: the last load into it, or what it was. -/
theorem loadsTo_qv (s : State) (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State) (d : VReg) (k : Nat),
    qv (loadsTo s r l t) d k = match (l.reverse.find? (·.1 == d)) with
      | some e => qword256 (s.mem.readW (s.gpr r + BitVec.ofNat 64 e.2) 256) k
      | none => qv t d k
  | [], _, _, _ => rfl
  | e :: l, t, d, k => by
    show qv (loadsTo s r l _) d k = _
    rw [loadsTo_qv s r l, List.reverse_cons, List.find?_append]
    cases h : l.reverse.find? (·.1 == d) with
    | some e' => rfl
    | none =>
      rw [Option.none_or, List.find?_singleton, qv_setVy]
      by_cases hd : d = e.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd), show (e.1 == d) = true from beq_iff_eq.2 hd.symm]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd), show (e.1 == d) = false from beq_eq_false_iff_ne.2 (Ne.symm hd)]; rfl

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d :=
  VG.Proof.Bignum.X86_64.AmmSym.baseOff_ok (m := at_ b d) rfl s

theorem evLoads_ok (r : Reg) : ∀ (l : List (VReg × Nat)) (t : State), t.gpr r = s.gpr r → t.mem = s.mem →
    (∀ e ∈ l, InRegions (t.rd ++ t.wr) (s.gpr r + BitVec.ofNat 64 e.2) 32) →
    WP isa (.block (l.map fun e => Instr.evLoad e.1 (at_ r e.2))) t fun u => u = loadsTo s r l t
  | [], _, _, _, _ => WP.block_nil rfl
  | (d, o) :: l, t, hg, hm, hin => by
    have h0 := hin (d, o) List.mem_cons_self
    refine WP.block_cons_iff.2 ⟨t.setVy d (s.mem.readW (s.gpr r + BitVec.ofNat 64 o) 256), ?_, ?_⟩
    · simp only [exec, ea_at, hg, State.load256, h0, ite_true, Option.map_some, hm]
    · refine evLoads_ok r l _ (by rw [gpr_setVy, hg]) (by rw [mem_setVy, hm]) fun e he => ?_
      rw [rd_setVy, wr_setVy]; exact hin e (List.mem_cons_of_mem _ he)


theorem qword256_readW (m : Mem) (a : Addr) {k : Nat} (hk : k < 4) :
    qword256 (m.readW a 256) k = m.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  rw [qword256, show 64 * k = 8 * (8 * k) by omega_using []]
  exact VG.X86_64.readW_extract _ _ (k := 8 * k) (n := 8) (by omega_using [hk])

/-- `n` limbs loaded through `r` into the registers from `b` on. -/
def ldV (r : Reg) (b n : Nat) : List Instr := (List.range n).map fun j => .evLoad (vreg (b + j)) (at_ r (32 * j))

theorem vreg_inj32 : ∀ i < 32, ∀ j < 32, vreg i = vreg j → i = j := by decide

/-- What the loads leave: the registers' quadwords those of memory through `r`, and the other registers as they were. -/
structure LdInv (s : State) (r : Reg) (b n : Nat) (t : State) : Prop where
  vm : vm s t = t
  mem : t.mem = s.mem
  ld : ∀ j < n, ∀ k < 4, qv t (vreg (b + j)) k = s.mem.readW (s.gpr r + BitVec.ofNat 64 (32 * j + 8 * k)) 64
  keep : ∀ q < 32, (q < b ∨ b + n ≤ q) → ∀ k, qv t (vreg q) k = qv s (vreg q) k

theorem ldV_ok {r : Reg} {b : Nat} {s : State} : ∀ (n : Nat), b + n ≤ 32 →
    (∀ j < n, InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 (32 * j)) 32) →
    WP isa (.block (ldV r b n)) s (LdInv s r b n)
  | 0, _, _ => WP.block_nil ⟨by cases s; rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ _ => rfl⟩
  | n + 1, hb, hin => by
    unfold ldV
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ldV_ok n (by omega) fun j hj => hin j (by omega)) fun t ht => ?_
    have hg : t.gpr = s.gpr := by rw [← ht.vm]; rfl
    have hm : t.mem = s.mem := ht.mem
    have hrd : t.rd = s.rd ∧ t.wr = s.wr := by rw [← ht.vm]; exact ⟨rfl, rfl⟩
    refine WP.block_cons_iff.2 ⟨t.setVy (vreg (b + n)) (s.mem.readW (s.gpr r + BitVec.ofNat 64 (32 * n)) 256), ?_, WP.block_nil ⟨?_, by rw [mem_setVy, hm], fun j hj k hk => ?_, fun q hq hq' k => ?_⟩⟩
    · have h0 := hin n (Nat.lt_succ_self n)
      rw [← hrd.1, ← hrd.2] at h0
      simp only [List.map_cons, List.map_nil, exec, ea_at, hg, hm, State.load256, h0, ite_true, Option.map_some]
    · rw [← ht.vm]
      generalize s.mem.readW (s.gpr r + BitVec.ofNat 64 (32 * n)) 256 = x
      cases vreg (b + n) <;> rfl
    · rw [qv_setVy]
      by_cases e : j = n
      · subst e
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), qword256_readW _ _ hk, BitVec.add_assoc, ← BitVec.ofNat_add]
      · have ne : vreg (b + j) ≠ vreg (b + n) := fun h => e (by have := vreg_inj32 _ (by omega) _ (by omega) h; omega)
        rw [ite_eq_right_of_eq_false _ _ (eq_false ne)]
        exact ht.ld j (by omega) k hk
    · rw [qv_setVy]
      have ne : vreg q ≠ vreg (b + n) := fun h => by have := vreg_inj32 _ hq _ (by omega) h; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false ne)]
      exact ht.keep q hq (by omega) k


/-- `n` limbs stored through `r` from the registers from `b` on. -/
def stV (r : Reg) (b n : Nat) : List Instr := (List.range n).map fun j => .evStore (at_ r (32 * j)) (vreg (b + j))

/-- What the stores leave, through `r` at `o` from `W`: the quadwords stored, and the others as they were. -/
structure StInv (s : State) (W : Addr) (o b n : Nat) (t : State) : Prop where
  eq : t = { s with mem := t.mem }
  st : ∀ j < n, ∀ k < 4, t.mem.readW (W + BitVec.ofNat 64 (o + 32 * j + 8 * k)) 64 = qv s (vreg (b + j)) k
  keep : ∀ d, d + 8 < 2 ^ 62 → (d + 8 ≤ o ∨ o + 32 * n ≤ d) → t.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64
  unch : VG.Proof.Weierstrass.Unch W [(o, 32 * n)] s.mem t.mem

theorem stV_ok {r : Reg} {b : Nat} {s : State} {W : Addr} {o : Nat} (hr : s.gpr r = W + BitVec.ofNat 64 o) : ∀ (n : Nat),
    o + 32 * n < 2 ^ 62 → (∀ j < n, InRegions s.wr (W + BitVec.ofNat 64 (o + 32 * j)) 32) →
    WP isa (.block (stV r b n)) s (StInv s W o b n)
  | 0, _, _ => WP.block_nil ⟨by cases s; rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ => rfl, fun _ _ => rfl⟩
  | n + 1, ho, hin => by
    unfold stV
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (stV_ok hr n (by omega) fun j hj => hin j (by omega)) fun t ht => ?_
    have hg : t.gpr = s.gpr := by rw [ht.eq]
    have hv : t.vy (vreg (b + n)) = s.vy (vreg (b + n)) := by rw [ht.eq]; rfl
    have hw : t.wr = s.wr := by rw [ht.eq]
    have h0 := hin n (Nat.lt_succ_self n)
    rw [← hw] at h0
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (W + BitVec.ofNat 64 (o + 32 * n)) (s.vy (vreg (b + n))) }, ?_, WP.block_nil ⟨?_, fun j hj k hk => ?_, fun d hd hd' => ?_, fun y hy => ?_⟩⟩
    · simp only [List.map_cons, List.map_nil, exec, ea_at, hg, hr, VG.Offset.add_add, State.store256, h0, ite_true, hv]
    · rw [ht.eq]
    · show (t.mem.writeW _ _).readW _ 64 = _
      by_cases e : j = n
      · subst e
        have := readW_writeW_inside t.mem (W + BitVec.ofNat 64 (o + 32 * j)) (s.vy (vreg (b + j))) (k := 8 * k) (n := 8) (by omega) (by decide)
        rw [VG.Offset.add_add] at this
        rw [this, qv, qword256, show 64 * k = 8 * (8 * k) by omega]
      · have := readW_writeW_off t.mem W (s.vy (vreg (b + n))) (d := o + 32 * j + 8 * k) (e := o + 32 * n) (n := 8) (by omega) (by omega) (by omega)
        exact this.trans (ht.st j (by omega) k hk)
    · show (t.mem.writeW _ _).readW _ 64 = _
      have := readW_writeW_off t.mem W (s.vy (vreg (b + n))) (d := d) (e := o + 32 * n) (n := 8) (by omega) (by omega) (by omega)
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


/-! ## Places -/

theorem pl_slotA (al : Nat) (s : State) {p : Nat} (hp : 32 ≤ p) (k : Nat) :
    pl al s p k = (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (al + 32 * (p - 32) + 8 * k)) 64).toInt := by
  unfold pl leafP
  rw [show Nat.blt p 32 = false from Bool.eq_false_iff.2 fun h => absurd (Nat.blt_eq.mp h) (by omega)]
  rfl

theorem pl_reg' (al : Nat) (s : State) {p : Nat} (hp : p < 32) (k : Nat) : pl al s p k = (qv s (vreg p) k).toInt := by
  unfold pl leafP
  rw [Nat.blt_eq.mpr hp]
  rfl

/-- An element held where the limbs are the same. -/
theorem Hd.congr {m : Nat} [NeZero m] {al n : Nat} {s t : State} {a a' : Ent} {x : Fin m} (hu : a'.u = a.u)
    (h : ∀ j < n, pl al t (a'.b + j) a'.k = pl al s (a.b + j) a.k) (hd : Hd al n s a x) : Hd al n t a' x where
  bd j hj := by rw [h j hj, hu]; exact hd.bd j hj
  val := by
    rw [← hd.val]
    unfold numL
    exact congrArg _ (sumL_congr fun j hj => h j (List.mem_range.1 hj))


/-! ## A table of slots -/

/-- The offset of place `p` in the working space. -/
def poff (al p : Nat) : Nat := al + 32 * (p - 32)

/-- The slots: slot `i`, at place `pS + n i`, holds the four elements `x i`, with the bounds `us` if `U` has them. -/
structure SHolds {m : Nat} [NeZero m] (al n : Nat) (s : State) (pS : Nat) (U : List (Option (List Nat))) (x : Nat → Nat → Fin m) : Prop where
  hd : ∀ i us, U[i]? = some (some us) → ∀ k < 4, Hd al n s ⟨pS + n * i, k, us.getD k 0⟩ (x i k)

/-- Slots hold what they held where their limbs are the same. -/
theorem SHolds.congr {m : Nat} [NeZero m] {al n pS : Nat} {s t : State} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m}
    (h : ∀ i us, U[i]? = some (some us) → ∀ j < n, ∀ k < 4, pl al t (pS + n * i + j) k = pl al s (pS + n * i + j) k)
    (hs : SHolds al n s pS U x) : SHolds al n t pS U x :=
  ⟨fun i us hi k hk => Hd.congr (a := ⟨pS + n * i, k, us.getD k 0⟩) (a' := ⟨pS + n * i, k, us.getD k 0⟩) rfl (fun j hj => h i us hi j hj k hk) (hs.hd i us hi k hk)⟩

/-- A slot's limbs loaded into the registers from `b`. -/
theorem ldV_hd {m : Nat} [NeZero m] {al n pS : Nat} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {r : Reg} {b i : Nat}
    {us : List Nat} {s t : State} (hpS : 32 ≤ pS) (hr : s.gpr r = s.gpr .rdi + BitVec.ofNat 64 (poff al (pS + n * i)))
    (hi : U[i]? = some (some us)) (hb : b + n ≤ 32) (hs : SHolds al n s pS U x) (ht : LdInv s r b n t) :
    ∀ k < 4, Hd al n t ⟨b, k, us.getD k 0⟩ (x i k) := by
  intro k hk
  refine Hd.congr (a := ⟨pS + n * i, k, us.getD k 0⟩) (a' := ⟨b, k, us.getD k 0⟩) rfl (fun j hj => ?_) (hs.hd i us hi k hk)
  show pl al t (b + j) k = pl al s (pS + n * i + j) k
  rw [pl_reg' al t (by omega), ht.ld j hj k hk, pl_slotA al s (by omega), hr, VG.Offset.add_add]
  unfold poff
  congr 4
  omega


/-- What a slot holds after the registers from `b` are stored to it. -/
theorem stV_hd {m : Nat} [NeZero m] {al n pS o b : Nat} {s t : State} {e : Ent} {y : Fin m}
    (hpS : 32 ≤ pS) (hb : e.b = b) (hb' : b + n ≤ 32) (hk : e.k < 4) (ht : StInv s (s.gpr .rdi) (poff al (pS + n * o)) b n t)
    (hd : Hd al n s e y) : Hd al n t ⟨pS + n * o, e.k, e.u⟩ y := by
  refine Hd.congr (a := e) (a' := ⟨pS + n * o, e.k, e.u⟩) rfl (fun j hj => ?_) hd
  show pl al t (pS + n * o + j) e.k = pl al s (e.b + j) e.k
  have hg : t.gpr = s.gpr := by rw [ht.eq]
  rw [pl_slotA al t (by omega), hg, hb, pl_reg' al s (by omega)]
  have := ht.st j hj e.k hk
  unfold poff at this
  rw [show al + 32 * (pS + n * o + j - 32) + 8 * e.k = al + 32 * (pS + n * o - 32) + 32 * j + 8 * e.k by omega, this]

/-- A store to slot `o` leaves the other slots as they were. -/
theorem stV_keep {al n pS o : Nat} {s t : State} {b : Nat} (hpS : 32 ≤ pS) (hw : al + 32 * (pS - 32 + n * (o + 1)) < 2 ^ 61)
    (ht : StInv s (s.gpr .rdi) (poff al (pS + n * o)) b n t) {i : Nat} (hi : i ≠ o) (hiw : al + 32 * (pS - 32 + n * (i + 1)) < 2 ^ 61) :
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


/-! ## Products of slots -/

open VG.Proof.Weierstrass (Unch)

theorem ctx_of_eq {P : Par} {s t : State} (hc : Ctx P s) (hg : t.gpr = s.gpr) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr)
    (hm : t.mem = s.mem) : Ctx P t where
  win d hd := by rw [hwr, hg]; exact hc.win d hd
  small := hc.small
  rd b d h1 h2 h3 := by rw [hrd, hwr, hg]; exact hc.rd b d h1 h2 h3
  sep b d h1 h2 h3 := by rw [hg]; exact hc.sep b d h1 h2 h3
  crd d hd := by rw [hrd, hwr, hg]; exact hc.crd d hd
  csep d hd := by rw [hg]; exact hc.csep d hd
  cst i hi := by rw [hm, hg]; exact hc.cst i hi
  cb := hc.cb

/-- The slots: at places from `pS` on, in the working space, and apart from the parts `zs`. -/
structure SlotsOk (P : Par) (n pS S : Nat) (zs : List (Nat × Nat)) : Prop where
  p : 32 ≤ pS
  win : P.al + 32 * (pS - 32 + n * S) ≤ P.win
  small : P.al + 32 * (pS - 32 + n * S) < 2 ^ 20
  z : ∀ z ∈ zs, P.al + 32 * (pS - 32 + n * S) ≤ z.1 ∨ z.1 + z.2 ≤ P.al + 32 * (pS - 32)

theorem SlotsOk.slot {P : Par} {n pS S : Nat} {zs : List (Nat × Nat)} (h : SlotsOk P n pS S zs) {i : Nat} (hi : i < S)
    {k u : Nat} (hk : k < 4) : Slot P.al n zs ⟨pS + n * i, k, u⟩ := by
  have e : n * (i + 1) ≤ n * S := Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at e
  have := h.p; have := h.small
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun z hz => ?_, hk⟩
  dsimp only
  rcases h.z z hz with h' | h'
  · left; omega
  · right; omega

theorem SlotsOk.ofs {P : Par} {n pS S : Nat} {zs : List (Nat × Nat)} (h : SlotsOk P n pS S zs) {i : Nat} (hi : i < S) :
    poff P.al (pS + n * i) + 32 * n ≤ P.win ∧ P.al + 32 * (pS - 32 + n * (i + 1)) < 2 ^ 61 := by
  have e : n * (i + 1) ≤ n * S := Nat.mul_le_mul_left n hi
  have := h.win; have := h.small; have := h.p
  unfold poff
  rw [Nat.mul_succ] at e ⊢
  omega

/-- A routine's product of the slots `a` and `b` into slot `o`: the operands loaded through `rsi` and `rdx`, the
result stored through `rcx`. -/
def mulS (n : Nat) (ml : List Instr) : List Instr := ldV .rsi 0 n ++ ldV .rdx n n ++ ml ++ stV .rcx 0 n

theorem ld_regions {P : Par} {s : State} (hc : Ctx P s) {r : Reg} {o n : Nat} (hr : s.gpr r = s.gpr .rdi + BitVec.ofNat 64 o)
    (hw : o + 32 * n ≤ P.win) : ∀ j < n, InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 (32 * j)) 32 := by
  intro j hj
  obtain ⟨g, hg, h⟩ := hc.win (o + 32 * j) (by omega)
  refine ⟨g, List.mem_append_right _ hg, ?_⟩
  rw [hr, VG.Offset.add_add]; exact h

theorem mulS_ok {P : Par} {m n : Nat} [NeZero m] {zs : List (Nat × Nat)} {sq ml : List Instr} (hP : Prods P m n n zs sq ml)
    (hn : 2 * n ≤ 32) (hz : P.zs = zs) {pS S : Nat} (hS : SlotsOk P n pS S zs) {U : List (Option (List Nat))} (hU : U.length ≤ S)
    {x : Nat → Nat → Fin m} {s : State} (hc : Ctx P s) (hH : SHolds P.al n s pS U x)
    {a b o : Nat} {ua ub : List Nat} (ha : U[a]? = some (some ua)) (hb : U[b]? = some (some ub))
    (hua : ∀ k < 4, ua.getD k 0 ≤ ux n) (hub : ∀ k < 4, ub.getD k 0 ≤ ux n) (ho : o < U.length)
    (hsi : s.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * a)))
    (hdx : s.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * b)))
    (hcx : s.gpr .rcx = s.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) :
    WP isa (.block (mulS n ml)) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      SHolds P.al n t pS (U.set o (some [1, 1, 1, 1])) (fun i k => if i = o then x a k * x b k else x i k) := by
  have hal : a < S := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
  have hbl : b < S := by have := (List.getElem?_eq_some_iff.1 hb).1; omega
  have hol : o < S := by omega
  unfold mulS
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldV_ok n (by omega) (ld_regions hc hsi (hS.ofs hal).1)) fun s1 h1 => ?_
  have g1 : s1.gpr = s.gpr := by rw [← h1.vm]; rfl
  have r1 : s1.rd = s.rd ∧ s1.wr = s.wr := by rw [← h1.vm]; exact ⟨rfl, rfl⟩
  have hc1 := ctx_of_eq hc g1 r1.1 r1.2 h1.mem
  refine WP.mono (ldV_ok n (by omega) (ld_regions hc1 (by rw [g1]; exact hdx) (hS.ofs hbl).1)) fun s2 h2 => ?_
  have g2 : s2.gpr = s.gpr := by rw [← h2.vm, ← g1]; rfl
  have r2 : s2.rd = s.rd ∧ s2.wr = s.wr := by rw [← h2.vm, ← r1.1, ← r1.2]; exact ⟨rfl, rfl⟩
  have m2 : s2.mem = s.mem := h2.mem.trans h1.mem
  have hc2 := ctx_of_eq hc g2 r2.1 r2.2 m2
  -- the slots as they were
  have slot2 : ∀ p, 32 ≤ p → ∀ k, pl P.al s2 p k = pl P.al s p k := fun p hp k => by
    rw [pl_slotA _ _ hp, pl_slotA _ _ hp, g2, m2]
  have hH2 : SHolds P.al n s2 pS U x := hH.congr fun i _ _ j _ k _ => slot2 _ (by have := hS.p; omega) k
  -- the factors in the registers
  have fa : ∀ k < 4, Hd P.al n s2 ⟨0, k, ua.getD k 0⟩ (x a k) := by
    intro k hk
    have := ldV_hd hS.p (by rw [hsi]) ha (by omega) hH h1 k hk
    exact Hd.congr (a := ⟨0, k, ua.getD k 0⟩) (a' := ⟨0, k, ua.getD k 0⟩) rfl (fun j hj => by
      show pl P.al s2 (0 + j) k = pl P.al s1 (0 + j) k
      rw [pl_reg' _ _ (by omega), pl_reg' _ _ (by omega), h2.keep _ (by omega) (by omega)]) this
  have fb : ∀ k < 4, Hd P.al n s2 ⟨n, k, ub.getD k 0⟩ (x b k) := by
    have hH1 : SHolds P.al n s1 pS U x := hH.congr fun i _ _ j _ k _ => by
      rw [pl_slotA _ _ (by have := hS.p; omega), pl_slotA _ _ (by have := hS.p; omega), g1, h1.mem]
    exact ldV_hd hS.p (by rw [g1]; exact hdx) hb (by omega) hH1 h2
  let K8 : List Ent := [⟨0, 0, ua.getD 0 0⟩, ⟨0, 1, ua.getD 1 0⟩, ⟨0, 2, ua.getD 2 0⟩, ⟨0, 3, ua.getD 3 0⟩,
    ⟨n, 0, ub.getD 0 0⟩, ⟨n, 1, ub.getD 1 0⟩, ⟨n, 2, ub.getD 2 0⟩, ⟨n, 3, ub.getD 3 0⟩]
  let xs : Nat → Fin m := fun i => if i < 4 then x a i else x b (i - 4)
  have hK : Holds P.al n s2 K8 xs := by
    intro i hi
    rcases (by simp only [K8, List.length_cons, List.length_nil] at hi; omega : i < 4 ∨ (4 ≤ i ∧ i < 8)) with h | h
    · have e : K8.getD i .zero = ⟨0, i, ua.getD i 0⟩ := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
      rw [e, show xs i = x a i from if_pos h]; exact fa i h
    · have e : K8.getD i .zero = ⟨n, i - 4, ub.getD (i - 4) 0⟩ := by
        rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl <;> rfl
      rw [e, show xs i = x b (i - 4) from if_neg (by omega)]; exact fb (i - 4) (by omega)
  have hA : Args P.al n n zs 8 K8 := by
    refine ⟨by simp [K8], fun i hi => ?_, fun e he => by simp [K8] at he⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, rfl, hua _ (by decide)⟩
      | exact ⟨rfl, rfl, hub _ (by decide)⟩
  refine WP.mono (hP.mul_ok hc2 hA hK) fun s3 ⟨hv3, h3⟩ => ?_
  have g3 : s3.gpr = s.gpr := hv3.gpr.trans g2
  have r3 : s3.rd = s.rd ∧ s3.wr = s.wr := ⟨hv3.rd.trans r2.1, (by rw [← hv3.eq]; exact r2.2)⟩
  refine WP.mono (stV_ok (W := s3.gpr .rdi) (o := poff P.al (pS + n * o)) (by rw [g3]; exact hcx) n
    (by have := (hS.ofs hol).1; have := hc.small; omega)
    (fun j hj => by
      obtain ⟨g, hg, h⟩ := hc.win (poff P.al (pS + n * o) + 32 * j) (by have := (hS.ofs hol).1; omega)
      exact ⟨g, by rw [r3.2]; exact hg, by rw [g3]; exact h⟩)) fun t ht => ?_
  have gt : t.gpr = s3.gpr := by rw [ht.eq]
  refine ⟨gt.trans g3, by rw [ht.eq]; exact r3.1, by rw [ht.eq]; exact r3.2, ⟨fun i us hi k hk => ?_⟩⟩
  rw [List.getElem?_set] at hi
  by_cases e : o = i
  · subst e
    rw [if_pos rfl, if_pos ho] at hi
    cases hi
    rw [if_pos rfl]
    have := h3 k (by simp [one4]; omega)
    have e1 : (one4 ++ K8.drop 8).getD k .zero = ⟨0, k, 1⟩ := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e1] at this
    have h' := stV_hd (e := ⟨0, k, 1⟩) hS.p rfl (by dsimp only; omega) hk ht this
    have e2 : ([1, 1, 1, 1] : List Nat).getD k 0 = 1 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e2]
    simpa [xs, hk, show ¬ (4 + k < 4) by omega] using h'
  · rw [if_neg e] at hi
    rw [if_neg (Ne.symm e)]
    have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    have h2' := hH2.hd i us hi k hk
    have h3' : Hd P.al n s3 ⟨pS + n * i, k, us.getD k 0⟩ (x i k) := Hd.keep (zs := P.zs) hv3 ?_ h2'
    · exact Hd.congr (a := ⟨pS + n * i, k, us.getD k 0⟩) (a' := ⟨pS + n * i, k, us.getD k 0⟩) rfl
        (stV_keep hS.p (hS.ofs hol).2 ht (Ne.symm e) (hS.ofs hil).2 · · k hk |>.trans (by rfl)) h3'
    · rw [hz]; exact hS.slot hil hk

/-- A routine's square of slot `a` into slot `o`: loaded through `rsi`, stored through `rcx`. -/
def sqrS (n : Nat) (sq : List Instr) : List Instr := ldV .rsi 0 n ++ sq ++ stV .rcx 0 n

theorem sqrS_ok {P : Par} {m n : Nat} [NeZero m] {zs : List (Nat × Nat)} {sq ml : List Instr} (hP : Prods P m n n zs sq ml)
    (hn : 2 * n ≤ 32) (hz : P.zs = zs) {pS S : Nat} (hS : SlotsOk P n pS S zs) {U : List (Option (List Nat))} (hU : U.length ≤ S)
    {x : Nat → Nat → Fin m} {s : State} (hc : Ctx P s) (hH : SHolds P.al n s pS U x)
    {a o : Nat} {ua : List Nat} (ha : U[a]? = some (some ua))
    (hua : ∀ k < 4, ua.getD k 0 ≤ ux n) (ho : o < U.length)
    (hsi : s.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * a)))
    (hcx : s.gpr .rcx = s.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) :
    WP isa (.block (sqrS n sq)) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      SHolds P.al n t pS (U.set o (some [1, 1, 1, 1])) (fun i k => if i = o then x a k * x a k else x i k) := by
  have hal : a < S := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
  have hol : o < S := by omega
  unfold sqrS
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldV_ok n (by omega) (ld_regions hc hsi (hS.ofs hal).1)) fun s2 h2 => ?_
  have g2 : s2.gpr = s.gpr := by rw [← h2.vm]; rfl
  have r2 : s2.rd = s.rd ∧ s2.wr = s.wr := by rw [← h2.vm]; exact ⟨rfl, rfl⟩
  have m2 : s2.mem = s.mem := h2.mem
  have hc2 := ctx_of_eq hc g2 r2.1 r2.2 m2
  have hH2 : SHolds P.al n s2 pS U x := hH.congr fun i _ _ j _ k _ => by
    rw [pl_slotA _ _ (by have := hS.p; omega), pl_slotA _ _ (by have := hS.p; omega), g2, m2]
  have fa : ∀ k < 4, Hd P.al n s2 ⟨0, k, ua.getD k 0⟩ (x a k) := ldV_hd hS.p (by rw [hsi]) ha (by omega) hH h2
  let K4 : List Ent := [⟨0, 0, ua.getD 0 0⟩, ⟨0, 1, ua.getD 1 0⟩, ⟨0, 2, ua.getD 2 0⟩, ⟨0, 3, ua.getD 3 0⟩]
  have hK : Holds P.al n s2 K4 (x a) := by
    intro i hi
    have hi : i < 4 := by simpa [K4] using hi
    have e : K4.getD i .zero = ⟨0, i, ua.getD i 0⟩ := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e]; exact fa i hi
  have hA : Args P.al n n zs 4 K4 := by
    refine ⟨by simp [K4], fun i hi => ?_, fun e he => by simp [K4] at he⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, rfl, hua _ (by decide)⟩
  refine WP.mono (hP.sqr_ok hc2 hA hK) fun s3 ⟨hv3, h3⟩ => ?_
  have g3 : s3.gpr = s.gpr := hv3.gpr.trans g2
  have r3 : s3.rd = s.rd ∧ s3.wr = s.wr := ⟨hv3.rd.trans r2.1, (by rw [← hv3.eq]; exact r2.2)⟩
  refine WP.mono (stV_ok (W := s3.gpr .rdi) (o := poff P.al (pS + n * o)) (by rw [g3]; exact hcx) n
    (by have := (hS.ofs hol).1; have := hc.small; omega)
    (fun j hj => by
      obtain ⟨g, hg, h⟩ := hc.win (poff P.al (pS + n * o) + 32 * j) (by have := (hS.ofs hol).1; omega)
      exact ⟨g, by rw [r3.2]; exact hg, by rw [g3]; exact h⟩)) fun t ht => ?_
  have gt : t.gpr = s3.gpr := by rw [ht.eq]
  refine ⟨gt.trans g3, by rw [ht.eq]; exact r3.1, by rw [ht.eq]; exact r3.2, ⟨fun i us hi k hk => ?_⟩⟩
  rw [List.getElem?_set] at hi
  by_cases e : o = i
  · subst e
    rw [if_pos rfl, if_pos ho] at hi
    cases hi
    rw [if_pos rfl]
    have := h3 k (by simp [one4]; omega)
    have e1 : (one4 ++ K4.drop 4).getD k .zero = ⟨0, k, 1⟩ := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e1] at this
    have h' := stV_hd (e := ⟨0, k, 1⟩) hS.p rfl (by dsimp only; omega) hk ht this
    have e2 : ([1, 1, 1, 1] : List Nat).getD k 0 = 1 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e2]
    simpa [hk] using h'
  · rw [if_neg e] at hi
    rw [if_neg (Ne.symm e)]
    have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    have h3' : Hd P.al n s3 ⟨pS + n * i, k, us.getD k 0⟩ (x i k) :=
      Hd.keep (zs := P.zs) hv3 (by rw [hz]; exact hS.slot hil hk) (hH2.hd i us hi k hk)
    exact Hd.congr (a := ⟨pS + n * i, k, us.getD k 0⟩) (a' := ⟨pS + n * i, k, us.getD k 0⟩) rfl
      (stV_keep hS.p (hS.ofs hol).2 ht (Ne.symm e) (hS.ofs hil).2 · · k hk) h3'

/-! ## Routines: loads, blocks and stores -/

/-- The four lanes of a vector at place `b`, with the bounds `us`. -/
def entV (b : Nat) (us : List Nat) : List Ent := [0, 1, 2, 3].map fun k => ⟨b, k, us.getD k 0⟩

theorem entV_getD (b : Nat) (us : List Nat) {k : Nat} (hk : k < 4) : (entV b us).getD k .zero = ⟨b, k, us.getD k 0⟩ := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem Hd.mono {m : Nat} [NeZero m] {al n : Nat} {s : State} {b k u u' : Nat} {x : Fin m} (h : u ≤ u') (hd : Hd al n s ⟨b, k, u⟩ x) :
    Hd al n s ⟨b, k, u'⟩ x :=
  ⟨fun j hj => bd_le (D := un n) h (hd.bd j hj), hd.val⟩

/-- What holds while a routine runs, from `s₀` on: the slots, and the elements `KR` in the registers. -/
structure RInv {m : Nat} [NeZero m] (P : Par) (n pS : Nat) (s₀ t : State) (U : List (Option (List Nat))) (x : Nat → Nat → Fin m)
    (KR : List Ent) (xr : Nat → Fin m) : Prop where
  ctx : Ctx P t
  gpr : t.gpr = s₀.gpr
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sl : SHolds P.al n t pS U x
  rg : Holds P.al n t KR xr
  regs : ∀ e ∈ KR, e.b + n ≤ 32

section
variable {P : Par} {m n : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S : Nat}

theorem RInv.ld (hS : SlotsOk P n pS S zs) {s₀ t : State} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {KR : List Ent}
    {xr : Nat → Fin m} (h : RInv P n pS s₀ t U x KR xr) {r : Reg} {a b : Nat} {ua us : List Nat}
    (ha : U[a]? = some (some ua)) (hle : ∀ k < 4, ua.getD k 0 ≤ us.getD k 0) (haS : a < S) (hb : b + n ≤ 32)
    (hd : ∀ e ∈ KR, e.b + n ≤ b ∨ b + n ≤ e.b)
    (hr : s₀.gpr r = s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * a))) :
    WP isa (.block (ldV r b n)) t fun t' => RInv P n pS s₀ t' U x (KR ++ entV b us)
      (fun i => if i < KR.length then xr i else x a (i - KR.length)) := by
  have hr' : t.gpr r = t.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * a)) := by rw [h.gpr]; exact hr
  refine WP.mono (ldV_ok n hb (ld_regions h.ctx hr' (hS.ofs haS).1)) fun t' h' => ?_
  have g : t'.gpr = t.gpr := by rw [← h'.vm]; rfl
  have rw' : t'.rd = t.rd ∧ t'.wr = t.wr := by rw [← h'.vm]; exact ⟨rfl, rfl⟩
  refine ⟨ctx_of_eq h.ctx g rw'.1 rw'.2 h'.mem, g.trans h.gpr, rw'.1.trans h.rd, rw'.2.trans h.wr, ?_, ?_, ?_⟩
  · exact h.sl.congr fun i _ _ j _ k _ => by
      rw [pl_slotA _ _ (by have := hS.p; omega), pl_slotA _ _ (by have := hS.p; omega), g, h'.mem]
  · refine Holds.mk (y := x a) (fun i hi => ?_) (fun k hk => ?_)
    · have hm : KR.getD i .zero ∈ KR := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      have hreg := h.regs _ hm
      have hdis := hd _ hm
      exact Hd.congr (a := KR.getD i .zero) (a' := KR.getD i .zero) rfl (fun j hj => by
        rw [pl_reg' _ _ (by omega), pl_reg' _ _ (by omega), h'.keep _ (by omega) (by omega)]) (h.rg i hi)
    · have hk : k < 4 := by simpa [entV] using hk
      rw [entV_getD b us hk]
      exact Hd.mono (hle k hk) (ldV_hd hS.p hr' ha hb h.sl h' k hk)
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact h.regs e he
    · simp only [entV, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact hb

theorem RInv.run {yb : Nat} {sq ml : List Instr} (hP : Prods P m n yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs)
    (hS : SlotsOk P n pS S zs) {U : List (Option (List Nat))} (hU : U.length ≤ S) {s₀ t : State} {x : Nat → Nat → Fin m}
    {KR : List Ent} {xr : Nat → Fin m} (h : RInv P n pS s₀ t U x KR xr) {l : List Blk} {K' : List Ent}
    (hr : Run P n yb zs KR l K') (hreg : ∀ e ∈ K', e.b + n ≤ 32) :
    WP isa (seqC sq ml l) t fun t' => RInv P n pS s₀ t' U x K' (seqX xr l) := by
  refine WP.mono (run_ok hP hal hr h.ctx h.rg fun _ _ => rfl) fun t' ⟨hv, hc, hH⟩ => ?_
  refine ⟨hc, hv.gpr.trans h.gpr, hv.rd.trans h.rd, (by rw [← hv.eq]; exact h.wr), ⟨fun i us hi k hk => ?_⟩, hH, hreg⟩
  have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
  exact Hd.keep (zs := P.zs) hv (by rw [hz]; exact hS.slot hil hk) (h.sl.hd i us hi k hk)

theorem RInv.st (hS : SlotsOk P n pS S zs) {U : List (Option (List Nat))} (hU : U.length ≤ S) {s₀ t : State}
    {x : Nat → Nat → Fin m} {KR : List Ent} {xr : Nat → Fin m} (h : RInv P n pS s₀ t U x KR xr) {r : Reg} {o b j : Nat}
    {us : List Nat} (hj : ∀ k < 4, KR.getD (j + k) .zero = ⟨b, k, us.getD k 0⟩) (hjl : j + 4 ≤ KR.length) (hb : b + n ≤ 32)
    (ho : o < U.length) (hr : s₀.gpr r = s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o)))
    (hcs : ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n)) :
    WP isa (.block (stV r b n)) t fun t' => RInv P n pS s₀ t' (U.set o (some us))
      (fun i k => if i = o then xr (j + k) else x i k) KR xr := by
  have hol : o < S := by omega
  have hr' : t.gpr r = t.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o)) := by rw [h.gpr]; exact hr
  refine WP.mono (stV_ok (W := t.gpr .rdi) (o := poff P.al (pS + n * o)) hr' n
    (by have := (hS.ofs hol).1; have := h.ctx.small; omega)
    (fun j hj => by
      obtain ⟨g, hg, h'⟩ := h.ctx.win (poff P.al (pS + n * o) + 32 * j) (by have := (hS.ofs hol).1; omega)
      exact ⟨g, hg, h'⟩)) fun t' ht => ?_
  have g : t'.gpr = t.gpr := by rw [ht.eq]
  have rr : t'.rd = t.rd ∧ t'.wr = t.wr := by rw [ht.eq]; exact ⟨rfl, rfl⟩
  have hc' : Ctx P t' := by
    have hc := h.ctx
    refine ⟨?_, hc.small, ?_, ?_, ?_, ?_, ?_, hc.cb⟩
    · intro d hd; rw [rr.2, g]; exact hc.win d hd
    · intro b d hb hcb hd; rw [rr.1, rr.2, g]; exact hc.rd b d hb hcb hd
    · intro b d hb hcb hd; rw [g]; exact hc.sep b d hb hcb hd
    · intro d hd; rw [rr.1, rr.2, g]; exact hc.crd d hd
    · intro d hd; rw [g]; exact hc.csep d hd
    · intro i hi
      rw [← hc.cst i hi, g]
      refine Mem.readW_congr fun j hj => ht.unch _ fun w hw => ?_
      rw [List.mem_singleton.1 hw]
      have hs := hcs i hi (t.gpr P.cb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
        (by rw [← h.gpr, Mem.sub_ofNat_toNat _ (by omega)]; omega)
      rw [← h.gpr, VG.Offset.lt_iff _ _ (by have := (hS.ofs hol).1; have := hc.small; omega)] at hs
      simp only [VG.Proof.Mont.ofs]
      omega
  refine ⟨hc', g.trans h.gpr, rr.1.trans h.rd, rr.2.trans h.wr, ⟨fun i us' hi k hk => ?_⟩, ?_, h.regs⟩
  · rw [List.getElem?_set] at hi
    by_cases e : o = i
    · subst e
      rw [if_pos rfl, if_pos ho] at hi
      cases hi
      rw [if_pos rfl]
      have := h.rg (j + k) (by omega)
      rw [hj k hk] at this
      exact stV_hd (e := ⟨b, k, us.getD k 0⟩) hS.p rfl hb hk ht this
    · rw [if_neg e] at hi
      rw [if_neg (Ne.symm e)]
      have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
      exact Hd.congr (a := ⟨pS + n * i, k, us'.getD k 0⟩) (a' := ⟨pS + n * i, k, us'.getD k 0⟩) rfl
        (stV_keep hS.p (hS.ofs hol).2 ht (Ne.symm e) (hS.ofs hil).2 · · k hk) (h.sl.hd i us' hi k hk)
  · intro i hi
    have hm : KR.getD i .zero ∈ KR := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hreg := h.regs _ hm
    exact Hd.congr (a := KR.getD i .zero) (a' := KR.getD i .zero) rfl (fun j' hj' => by
      rw [pl_reg' _ _ (by omega), pl_reg' _ _ (by omega), ht.eq]; rfl) (h.rg i hi)

end

/-! ## Routines -/

/-- A step of a routine: load argument `i` into the registers from `b` (with the bounds `us`); run blocks and keep
the elements `K'`; store the four elements from `j` on, at place `b`, to argument `i`. -/
inductive RS where
  | ld (i b : Nat) (us : List Nat)
  | run (l : List Blk) (K' : List Ent)
  | st (i j b : Nat)

def RS.code (ps : List Reg) (n : Nat) (sq ml : List Instr) : RS → Prog isa
  | .ld i b _ => .block (ldV (ps.getD i .rsi) b n)
  | .run l _ => seqC sq ml l
  | .st i _ b => .block (stV (ps.getD i .rsi) b n)

def rsCode (ps : List Reg) (n : Nat) (sq ml : List Instr) : List RS → Prog isa
  | [] => .block []
  | [r] => r.code ps n sq ml
  | r :: l => .seq (r.code ps n sq ml) (rsCode ps n sq ml l)

/-- The elements in the registers after a step. -/
def RS.ents (KR : List Ent) : RS → List Ent
  | .ld _ b us => KR ++ entV b us
  | .run _ K' => K'
  | .st .. => KR

/-- The checks of a step that do not depend on where it is called. -/
def RS.Ok (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (KR : List Ent) : RS → Prop
  | .ld _ b _ => b + n ≤ 32 ∧ ∀ e ∈ KR, e.b + n ≤ b ∨ b + n ≤ e.b
  | .run l K' => Run P n yb zs KR l K' ∧ ∀ e ∈ K', e.b + n ≤ 32
  | .st _ j b => b + n ≤ 32 ∧ j + 4 ≤ KR.length ∧ ∀ k < 4, (KR.getD (j + k) .zero).b = b ∧ (KR.getD (j + k) .zero).k = k

def RoutOk (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) : List Ent → List RS → Prop
  | _, [] => True
  | KR, r :: l => r.Ok P n yb zs KR ∧ RoutOk P n yb zs (r.ents KR) l

/-- The bounds of the slots after a step called with the arguments `as`. -/
def RS.slots (as : List Nat) (KR : List Ent) (U : List (Option (List Nat))) : RS → List (Option (List Nat))
  | .st i j _ => U.set (as.getD i 0) (some ((List.range 4).map fun k => (KR.getD (j + k) .zero).u))
  | _ => U

/-- The checks of a step where it is called with the arguments `as` and the slots' bounds `U`. -/
def RS.CallOk (S : Nat) (as : List Nat) (U : List (Option (List Nat))) : RS → Prop
  | .ld i _ us => i < as.length ∧ as.getD i 0 < S ∧ ∃ ua, U[as.getD i 0]? = some (some ua) ∧ ∀ k < 4, ua.getD k 0 ≤ us.getD k 0
  | .run .. => True
  | .st i .. => i < as.length ∧ as.getD i 0 < U.length

def CallOk (S : Nat) (as : List Nat) : List Ent → List (Option (List Nat)) → List RS → Prop
  | _, _, [] => True
  | KR, U, r :: l => r.CallOk S as U ∧ CallOk S as (r.ents KR) (r.slots as KR U) l

section
variable {m : Nat} [NeZero m]

/-- The values: of the slots and of the registers' elements, after a step. -/
def RS.vals (as : List Nat) (KR : List Ent) (x : Nat → Nat → Fin m) (xr : Nat → Fin m) : RS → (Nat → Nat → Fin m) × (Nat → Fin m)
  | .ld i _ _ => (x, fun q => if q < KR.length then xr q else x (as.getD i 0) (q - KR.length))
  | .run l _ => (x, seqX xr l)
  | .st i j _ => (fun q k => if q = as.getD i 0 then xr (j + k) else x q k, xr)

def rsVals (as : List Nat) : List Ent → (Nat → Nat → Fin m) → (Nat → Fin m) → List RS → (Nat → Nat → Fin m)
  | _, x, _, [] => x
  | KR, x, xr, r :: l => rsVals as (r.ents KR) (r.vals as KR x xr).1 (r.vals as KR x xr).2 l

def rsSlots (as : List Nat) : List Ent → List (Option (List Nat)) → List RS → List (Option (List Nat))
  | _, U, [] => U
  | KR, U, r :: l => rsSlots as (r.ents KR) (r.slots as KR U) l

end

section
variable {P : Par} {m n : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S yb : Nat} {sq ml : List Instr}

theorem RS.step_ok (hP : Prods P m n yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P n pS S zs)
    {ps : List Reg} {as : List Nat} {s₀ : State}
    (hps : ∀ i < as.length, s₀.gpr (ps.getD i .rsi) = s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * as.getD i 0)))
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n))
    (r : RS) {KR : List Ent} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {xr : Nat → Fin m} {t : State}
    (hr : r.Ok P n yb zs KR) (hc : r.CallOk S as U) (hU : U.length ≤ S) (h : RInv P n pS s₀ t U x KR xr) :
    WP isa (r.code ps n sq ml) t fun t' => RInv P n pS s₀ t' (r.slots as KR U) (r.vals as KR x xr).1 (r.ents KR) (r.vals as KR x xr).2 :=
  match r, hr, hc with
  | .ld i b us, ⟨hb, hd⟩, ⟨hi, haS, ua, ha, hle⟩ => RInv.ld hS h ha hle haS hb hd (hps i hi)
  | .run l K', ⟨hrun, hreg⟩, _ => RInv.run hP hal hz hS hU h hrun hreg
  | .st i j b, ⟨hb, hjl, hj⟩, ⟨hi, ho⟩ => by
    have hol : as.getD i 0 < S := by omega
    refine WP.mono (RInv.st hS hU h (us := (List.range 4).map fun k => (KR.getD (j + k) .zero).u) (j := j) (b := b) (fun k hk => ?_) hjl hb ho (hps i hi) (hcs _ hol)) fun t' h' => h'
    obtain ⟨e1, e2⟩ := hj k hk
    have e3 : ((List.range 4).map fun k => (KR.getD (j + k) .zero).u).getD k 0 = (KR.getD (j + k) .zero).u := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e3]
    generalize KR.getD (j + k) .zero = e at e1 e2
    cases e; cases e1; cases e2; rfl

theorem RS.slots_len (as : List Nat) (KR : List Ent) (U : List (Option (List Nat))) : ∀ r : RS, (r.slots as KR U).length = U.length
  | .ld .. => rfl
  | .run .. => rfl
  | .st .. => List.length_set

/-- What a routine does. -/
theorem rs_ok (hP : Prods P m n yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P n pS S zs)
    {ps : List Reg} {as : List Nat} {s₀ : State}
    (hps : ∀ i < as.length, s₀.gpr (ps.getD i .rsi) = s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * as.getD i 0)))
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n)) :
    ∀ (l : List RS) {KR : List Ent} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {xr : Nat → Fin m} {t : State},
    RoutOk P n yb zs KR l → CallOk S as KR U l → U.length ≤ S → RInv P n pS s₀ t U x KR xr →
    WP isa (rsCode ps n sq ml l) t fun t' => ∃ KR' xr', RInv P n pS s₀ t' (rsSlots as KR U l) (rsVals as KR x xr l) KR' xr'
  | [], _, _, _, _, _, _, _, _, h => WP.block_nil ⟨_, _, h⟩
  | [r], _, _, _, _, _, ⟨hr, _⟩, ⟨hc, _⟩, hU, h => WP.mono (RS.step_ok hP hal hz hS hps hcs r hr hc hU h) fun _ h' => ⟨_, _, h'⟩
  | r :: r' :: l, _, _, _, _, _, ⟨hr, hl⟩, ⟨hc, hcl⟩, hU, h =>
    WP.seq (WP.mono (RS.step_ok hP hal hz hS hps hcs r hr hc hU h) fun _ h' =>
      rs_ok hP hal hz hS hps hcs (r' :: l) hl hcl (by rw [RS.slots_len]; exact hU) h')

end

/-! ## Pointers -/

/-- `r := rdi + o` for each `(r, o)`. -/
def ptrs (l : List (Reg × Nat)) : List Instr :=
  l.flatMap fun e => [.mov e.1 (.reg .rdi), .alu .add e.1 (.imm (BitVec.ofNat 32 e.2))]

/-- What setting pointers leaves: the registers set, and the rest of the state but the flags. -/
structure PtrInv (s : State) (l : List (Reg × Nat)) (t : State) : Prop where
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  vy : t.vy = s.vy
  other : ∀ r, (∀ e ∈ l, e.1 ≠ r) → t.gpr r = s.gpr r
  set : ∀ e ∈ l, (∀ e' ∈ l, e'.1 = e.1 → e' = e) → t.gpr e.1 = s.gpr .rdi + BitVec.ofNat 64 e.2

theorem ptrs_ok {s : State} : ∀ (l : List (Reg × Nat)), (∀ e ∈ l, e.1 ≠ .rdi ∧ e.2 < 2 ^ 31) →
    WP isa (.block (ptrs l)) s (PtrInv s l)
  | [], _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ he => absurd he List.not_mem_nil⟩
  | (r, o) :: l, hl => by
    obtain ⟨hr, ho⟩ := hl (r, o) List.mem_cons_self
    let s1 := s.setReg r (s.gpr .rdi)
    let s2 := (arithFlags s1 (s1.gpr r + (BitVec.ofNat 32 o).signExtend 64) (2 ^ 64 ≤ (s1.gpr r).toNat + ((BitVec.ofNat 32 o).signExtend 64).toNat)
      (addOverflow (s1.gpr r) ((BitVec.ofNat 32 o).signExtend 64) (s1.gpr r + (BitVec.ofNat 32 o).signExtend 64))).setReg r
      (s1.gpr r + (BitVec.ofNat 32 o).signExtend 64)
    have e2 : (BitVec.ofNat 32 o).signExtend 64 = BitVec.ofNat 64 o := by
      have hm : (BitVec.ofNat 32 o).msb = false := by
        rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (show o < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
    unfold ptrs
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.block_cons_iff.2 ⟨s1, rfl, WP.block_cons_iff.2 ⟨s2, rfl, WP.block_nil ?_⟩⟩
    refine WP.mono (ptrs_ok (s := s2) l fun e he => hl e (List.mem_cons_of_mem _ he)) fun t ht => ?_
    obtain ⟨hm, hrd, hwr, hvy, hot, hset⟩ := ht
    have g2 : ∀ x, s2.gpr x = if x = r then s.gpr .rdi + BitVec.ofNat 64 o else s.gpr x := by
      intro x
      simp only [s2, s1, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, e2]
      by_cases hx : x = r
      · simp [hx]
      · simp only [hx, if_false]; exact RegUpd.gpr_setReg_of_ne _ _ hx
    have grdi : s2.gpr .rdi = s.gpr .rdi := by rw [g2, if_neg (Ne.symm hr)]
    refine ⟨hm, hrd, hwr, hvy, fun x hx => ?_, fun e he hu => ?_⟩
    · rw [hot x fun e he => hx e (List.mem_cons_of_mem _ he), g2, if_neg (Ne.symm (hx _ List.mem_cons_self))]
    · rcases List.mem_cons.1 he with rfl | he
      · by_cases hin : ∃ e' ∈ l, e'.1 = r
        · obtain ⟨e', he', h1⟩ := hin
          have h' := hu e' (List.mem_cons_of_mem _ he') h1
          subst h'
          rw [hset _ he' (fun e'' h'' h1' => hu e'' (List.mem_cons_of_mem _ h'') h1'), grdi]
        · rw [hot r (fun e he h => hin ⟨e, he, h⟩), g2, if_pos rfl]
      · rw [hset e he (fun e' he' h => hu e' (List.mem_cons_of_mem _ he') h), grdi]

/-- The context holds where the window's and the constants' pointers and the memory are the same, when no other pointer has a region. -/
theorem ctx_of_ptrs {P : Par} {s t : State} (hlim : ∀ b, P.lim b = 0) (hc : Ctx P s) (hrdi : t.gpr .rdi = s.gpr .rdi)
    (hcb : t.gpr P.cb = s.gpr P.cb) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hm : t.mem = s.mem) : Ctx P t where
  win d hd := by rw [hwr, hrdi]; exact hc.win d hd
  small := hc.small
  rd b d _ _ h := absurd h (by rw [hlim]; omega)
  sep b d _ _ h := absurd h (by rw [hlim]; omega)
  crd d hd := by rw [hrd, hwr, hcb]; exact hc.crd d hd
  csep d hd z hz := by rw [hcb, hrdi]; exact hc.csep d hd z hz
  cst i hi := by rw [hm, hcb]; exact hc.cst i hi
  cb := hc.cb

/-! ## Programs of calls -/

/-- A call of a routine on the slots `as`. -/
structure Call where
  rout : List RS
  as : List Nat

/-- The pointers to a call's slots. -/
def Call.pts (al n pS : Nat) (ps : List Reg) (c : Call) : List (Reg × Nat) :=
  ps.zip (c.as.map fun a => poff al (pS + n * a))

def Call.code (al n pS : Nat) (ps : List Reg) (sq ml : List Instr) (c : Call) : Prog isa :=
  .seq (.block (ptrs (c.pts al n pS ps))) (rsCode ps n sq ml c.rout)

def progCode (al n pS : Nat) (ps : List Reg) (sq ml : List Instr) : List Call → Prog isa
  | [] => .block []
  | [c] => c.code al n pS ps sq ml
  | c :: l => .seq (c.code al n pS ps sq ml) (progCode al n pS ps sq ml l)

def ProgOk (P : Par) (n yb S : Nat) (zs : List (Nat × Nat)) (ps : List Reg) : List (Option (List Nat)) → List Call → Prop
  | _, [] => True
  | U, c :: l => RoutOk P n yb zs [] c.rout ∧ CallOk S c.as [] U c.rout ∧ c.as.length ≤ ps.length ∧ (∀ a ∈ c.as, a < S) ∧
      ProgOk P n yb S zs ps (rsSlots c.as [] U c.rout) l

def progSlots : List (Option (List Nat)) → List Call → List (Option (List Nat))
  | U, [] => U
  | U, c :: l => progSlots (rsSlots c.as [] U c.rout) l

def progVals {m : Nat} [NeZero m] : (Nat → Nat → Fin m) → List Call → (Nat → Nat → Fin m)
  | x, [] => x
  | x, c :: l => progVals (rsVals c.as [] x (fun _ => 0) c.rout) l

/-- Between calls: the context, the registers but the pointers, and the slots. -/
structure PInv {m : Nat} [NeZero m] (P : Par) (n pS : Nat) (ps : List Reg) (s₀ t : State) (U : List (Option (List Nat)))
    (x : Nat → Nat → Fin m) : Prop where
  ctx : Ctx P t
  gpr : ∀ r, r ∉ ps → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sl : SHolds P.al n t pS U x

section
variable {P : Par} {m n : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S yb : Nat} {sq ml : List Instr}

theorem RS.slots_len' {as : List Nat} {KR : List Ent} : ∀ {l : List RS} {U : List (Option (List Nat))},
    (rsSlots as KR U l).length = U.length := by
  intro l; induction l generalizing KR with
  | nil => intro U; rfl
  | cons r l ih => intro U; rw [rsSlots, ih, RS.slots_len]

theorem call_ok (hP : Prods P m n yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P n pS S zs)
    (hlim : ∀ b, P.lim b = 0) {ps : List Reg} (hnd : ps.Nodup) (hrdi : Reg.rdi ∉ ps) (hcb : P.cb ∉ ps) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n))
    {c : Call} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State}
    (hr : RoutOk P n yb zs [] c.rout) (hc : CallOk S c.as [] U c.rout) (hlen : c.as.length ≤ ps.length) (has : ∀ a ∈ c.as, a < S) (hU : U.length ≤ S)
    (h : PInv P n pS ps s₀ t U x) :
    WP isa (c.code P.al n pS ps sq ml) t fun t' =>
      PInv P n pS ps s₀ t' (rsSlots c.as [] U c.rout) (rsVals c.as [] x (fun _ => 0) c.rout) := by
  have hpo : ∀ e ∈ c.pts P.al n pS ps, e.1 ≠ .rdi ∧ e.2 < 2 ^ 31 := by
    intro e he
    obtain ⟨h1, h2⟩ := List.of_mem_zip he
    obtain ⟨a, ha, he2⟩ := List.mem_map.1 h2
    refine ⟨fun h => hrdi (h ▸ h1), ?_⟩
    rw [← he2]
    have h3 := has a ha
    have := hS.small
    have : n * a ≤ n * S := Nat.mul_le_mul_left n (Nat.le_of_lt h3)
    unfold poff
    omega
  refine WP.seq (WP.mono (ptrs_ok _ hpo) fun t1 h1 => ?_)
  have hnot : ∀ r, r ∉ ps → ∀ e ∈ c.pts P.al n pS ps, e.1 ≠ r := fun r hr e he h =>
    hr (h ▸ (List.of_mem_zip he).1)
  have g1 : ∀ r, r ∉ ps → t1.gpr r = s₀.gpr r := fun r hr => (h1.other r (hnot r hr)).trans (h.gpr r hr)
  have grdi : t1.gpr .rdi = t.gpr .rdi := h1.other _ (hnot _ hrdi)
  have i0 : RInv P n pS t1 t1 U x [] (fun _ => 0) := by
    refine ⟨ctx_of_ptrs hlim h.ctx grdi (h1.other _ (hnot _ hcb)) h1.rd h1.wr h1.mem, rfl, rfl, rfl, ?_,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun e he => absurd he List.not_mem_nil⟩
    refine h.sl.congr fun i _ _ j _ k _ => ?_
    rw [pl_slotA _ _ (by have := hS.p; omega), pl_slotA _ _ (by have := hS.p; omega), h1.mem, grdi]
  have hps : ∀ i < c.as.length, t1.gpr (ps.getD i .rsi) = t1.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * c.as.getD i 0)) := by
    intro i hi
    have hip : i < ps.length := Nat.lt_of_lt_of_le hi hlen
    have hmem : (ps.getD i .rsi, poff P.al (pS + n * c.as.getD i 0)) ∈ c.pts P.al n pS ps := by
      unfold Call.pts
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      simp [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hi]
    rw [h1.set _ hmem ?_, grdi]
    intro e' he' h'
    rw [List.mem_iff_getElem] at he'
    obtain ⟨j, hj, rfl⟩ := he'
    simp only [Call.pts, List.length_zip, List.length_map] at hj
    simp only [Call.pts, List.getElem_zip, List.getElem_map] at h' ⊢
    rw [← List.getElem_eq_getD (h := hip)] at h'
    have hji : j = i := (List.Nodup.getElem_inj hnd).1 h'
    subst hji
    simp [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hi]
  have hcs' : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (t1.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (t1.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n) := by
    rw [g1 _ hcb, g1 _ hrdi]; exact hcs
  refine WP.mono (rs_ok hP hal hz hS hps hcs' c.rout hr hc hU i0) fun t' ⟨_, _, h'⟩ => ?_
  exact ⟨h'.ctx, fun r hr => by rw [h'.gpr]; exact g1 r hr, h'.rd.trans (h1.rd.trans h.rd),
    h'.wr.trans (h1.wr.trans h.wr), h'.sl⟩

theorem prog_ok (hP : Prods P m n yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P n pS S zs)
    (hlim : ∀ b, P.lim b = 0) {ps : List Reg} (hnd : ps.Nodup) (hrdi : Reg.rdi ∉ ps) (hcb : P.cb ∉ ps) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + n * o))) (32 * n)) :
    ∀ (l : List Call) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
    ProgOk P n yb S zs ps U l → U.length ≤ S → PInv P n pS ps s₀ t U x →
    WP isa (progCode P.al n pS ps sq ml l) t fun t' => PInv P n pS ps s₀ t' (progSlots U l) (progVals x l)
  | [], _, _, _, _, _, h => WP.block_nil h
  | [_], _, _, _, ⟨hr, hc, hl, ha, _⟩, hU, h => call_ok hP hal hz hS hlim hnd hrdi hcb hcs hr hc hl ha hU h
  | _ :: c' :: l, _, _, _, ⟨hr, hc, hl, ha, hp⟩, hU, h =>
    WP.seq (WP.mono (call_ok hP hal hz hS hlim hnd hrdi hcb hcs hr hc hl ha hU h) fun _ h' =>
      prog_ok hP hal hz hS hlim hnd hrdi hcb hcs (c' :: l) hp (by rw [RS.slots_len']; exact hU) h')

end

end VG.Proof.Fe48.X86_64
