module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Block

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

theorem stV_ok {r : Reg} {b : Nat} {s : State} {W : Addr} {o : Nat} (hr : s.gpr r = W + BitVec.ofNat 64 o) : ∀ (n : Nat),
    o + 32 * n < 2 ^ 62 → (∀ j < n, InRegions s.wr (W + BitVec.ofNat 64 (o + 32 * j)) 32) →
    WP isa (.block (stV r b n)) s (StInv s W o b n)
  | 0, _, _ => WP.block_nil ⟨by cases s; rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ => rfl⟩
  | n + 1, ho, hin => by
    unfold stV
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (stV_ok hr n (by omega) fun j hj => hin j (by omega)) fun t ht => ?_
    have hg : t.gpr = s.gpr := by rw [ht.eq]
    have hv : t.vy (vreg (b + n)) = s.vy (vreg (b + n)) := by rw [ht.eq]; rfl
    have hw : t.wr = s.wr := by rw [ht.eq]
    have h0 := hin n (Nat.lt_succ_self n)
    rw [← hw] at h0
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (W + BitVec.ofNat 64 (o + 32 * n)) (s.vy (vreg (b + n))) }, ?_, WP.block_nil ⟨?_, fun j hj k hk => ?_, fun d hd hd' => ?_⟩⟩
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

end VG.Proof.Fe48.X86_64
