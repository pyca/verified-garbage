module

public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

/-!
# Groups of four blocks on PPC64LE's vector registers

The big-endian words of four blocks to a group (`loadGroup_run`) and back
(`turnGroup_run`, `storeBlock_run`).
-/

@[expose] public section

namespace VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.VBlocks.PPC64LE

/-! ## `vperm` on words -/

theorem rev32_byte (x : BitVec 32) {k : Nat} (hk : k < 4) :
    (rev32 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (3 - k)) 8 := by
  obtain ⟨a, b, c, d⟩ := bytes4 (x.extractLsb' 0 8) (x.extractLsb' 8 8) (x.extractLsb' 16 8) (x.extractLsb' 24 8)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

/-- Word `i` of `vperm` when the control's bytes select word `k` of the operands in reverse. -/
theorem vword_permR (n m c : BitVec 128) {i k : Nat} (hi : i < 4) (hk : k < 8)
    (hc : ∀ t < 4, (vbyte c (4 * i + t)).toNat % 32 = 4 * k + (3 - t)) :
    vword (permV n m c) i = rev32 (if k < 4 then vword n k else vword m (k - 4)) := by
  refine ext_bytes32 fun r hr => ?_
  rw [rev32_byte _ hr, ← vbyte_vword _ hi hr, permV, vbyte_packed _ (by omega)]
  simp only [hc (3 - r) (by omega)]
  by_cases h : k < 4
  · simp only [h, ite_true, show 4 * k + (3 - (3 - r)) < 16 by omega]
    rw [← vbyte_vword _ h (by omega : 3 - r < 4)]
  · simp only [h, ite_false, show ¬ 4 * k + (3 - (3 - r)) < 16 by omega]
    rw [← vbyte_vword _ (by omega : k - 4 < 4) (by omega : 3 - r < 4)]
    congr 1; omega

/-- The controls' registers. -/
def ctlRegs : List VSR := [.v .v3, .v .v4, .v .v5, .v .v6]

/-- The controls in their registers. -/
structure Ctls (f : VSR → BitVec 128) : Prop where
  c0 : TabOk (f (.v .v3)) ctl0
  c1 : TabOk (f (.v .v4)) ctl1
  hi : TabOk (f (.v .v5)) ctlHi
  lo : TabOk (f (.v .v6)) ctlLo

theorem Ctls.congr {f g : VSR → BitVec 128} (h : Ctls f) (e : ∀ x ∈ ctlRegs, g x = f x) : Ctls g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)]
  exacts [h.c0, h.c1, h.hi, h.lo]

theorem ctl_vals : ∀ i < 4, ∀ t < 4,
    (ctl0.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 2 + i % 2 * 4) + (3 - t) ∧
    (ctl1.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 2 + 1 + i % 2 * 4) + (3 - t) ∧
    (ctlHi.getD (4 * i + t) 0).toNat % 32 = 4 * (i % 2 + i / 2 * 4) + t ∧
    (ctlLo.getD (4 * i + t) 0).toNat % 32 = 4 * (2 + i % 2 + i / 2 * 4) + t := by decide

theorem perm0 {c : BitVec 128} (h : TabOk c ctl0) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = rev32 (if i % 2 = 0 then vword a i else vword b (i - 1)) := by
  rw [vword_permR a b c hi (by omega : i / 2 * 2 + i % 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem perm1 {c : BitVec 128} (h : TabOk c ctl1) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = rev32 (if i % 2 = 0 then vword a (i + 1) else vword b i) := by
  rw [vword_permR a b c hi (by omega : i / 2 * 2 + 1 + i % 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem permHi {c : BitVec 128} (h : TabOk c ctlHi) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = if i < 2 then vword a i else vword b (i - 2) := by
  rw [vword_permV a b c hi (by omega : i % 2 + i / 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.2.1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem permLo {c : BitVec 128} (h : TabOk c ctlLo) (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV a b c) i = if i < 2 then vword a (i + 2) else vword b i := by
  rw [vword_permV a b c hi (by omega : 2 + i % 2 + i / 2 * 4 < 8) fun t ht => by
    rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2.2.2]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-! ## The words of four blocks -/

/-- Word `w` of block `e` of group `j`. -/
def lane (f : VSR → BitVec 128) (j e w : Nat) : BitVec 32 := vword (f (xr (4 * j + w))) e

theorem xr_inj : ∀ a < 16, ∀ b < 16, xr a = xr b → a = b := by decide

/-- The registers of the blocks and the transposes. -/
def bch : List VSR := [.v .v0, .v .v1, .v .v2, .v .v16, .v .v17]

theorem breg_inj : ∀ a < 4, ∀ b < 4, breg a = breg b → a = b := by decide
theorem breg_mem : ∀ a < 4, VSR.v (breg a) ∈ bch := by decide

theorem loads_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) (s : State)
    (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun k => [.li .r11 (off k), .lxvd2x (breg k) base .r11]) s = some t ∧
      Same [.r11] bch s t ∧ t.mem = s.mem ∧
      ∀ k < n, t.readX (.v (breg k)) = swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 (off k)) 16) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega)
    let b := a.write .r11 (BitVec.ofNat 64 (off n))
    have hbase : b.gpr base + b.gpr .r11 = s.gpr base + BitVec.ofNat 64 (off n) := by
      rw [gpr_write_self, gpr_write_of_ne _ _ hb.2, sa.gpr _ (by simpa using hb.2)]
    have eb := exec_lxvd2x (breg n) base .r11 b hb.1 (by
      rw [hbase]; show InRegions (a.rd ++ a.wr) _ _; rw [sa.rd, sa.wr]; exact hr n (by omega))
    rw [hbase, show b.mem = s.mem from ma, writeV_eq] at eb
    refine ⟨b.writeX (.v (breg n)) (swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 (off n)) 16)), ?_,
      sa.trans (((Same.write a _ _).imp (fun _ h => h) nil_sub).trans
        ((Same.writeX b (.v (breg n)) _).imp nil_sub fun x hx => by
          rw [List.mem_singleton.mp hx]; exact breg_mem n (by omega))),
      (OnlyX.writeX b _ _).mem.trans ma, fun k hk => ?_⟩
    rotate_left
    · by_cases e : k = n
      · subst e; exact readX_writeX_self _ _ _
      · rw [readX_writeX_of_ne _ _ fun h => e (breg_inj k (by omega) n (by omega) (VSR.v.inj h)), readX_write]
        exact va k (by omega)
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine run_append ea ?_
      rw [runBlock_cons, exec_li (ho n (by omega)), runStep_some, runBlock_cons, eb, runStep_some, runBlock_nil]

/-- The transpose of four blocks, to the registers `a b c d`. -/
theorem transpose_run {s : State} (h : Ctls s.readX) {a b c d : VSR}
    (ha : a ∉ bch ∧ a ∉ ctlRegs) (hb : b ∉ bch ∧ b ∉ ctlRegs) (hc : c ∉ bch ∧ c ∉ ctlRegs)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    VRun ([vperm .v17 .v0 .v1 .v4, vperm .v0 .v0 .v1 .v3, vperm .v1 .v2 .v16 .v4, vperm .v2 .v2 .v16 .v3,
      vperm .v16 .v17 .v1 .v5, vmov a (.v .v16), vperm .v16 .v0 .v2 .v5, vmov b (.v .v16),
      vperm .v16 .v17 .v1 .v6, vmov c (.v .v16), vperm .v16 .v0 .v2 .v6, vmov d (.v .v16)]) s ([a, b, c, d] ++ bch) fun t =>
      ∀ e < 4, vword (t.readX a) e = rev32 (vword (s.readX (.v (breg e))) 1) ∧
        vword (t.readX b) e = rev32 (vword (s.readX (.v (breg e))) 0) ∧
        vword (t.readX c) e = rev32 (vword (s.readX (.v (breg e))) 3) ∧
        vword (t.readX d) e = rev32 (vword (s.readX (.v (breg e))) 2) := by
  have na : ∀ {x r}, x ∉ bch → .v r ∈ bch → VSR.v r ≠ x := fun h m e => h (e ▸ m)
  have nc : ∀ {x r}, x ∉ ctlRegs → .v r ∈ ctlRegs → VSR.v r ≠ x := fun h m e => h (e ▸ m)
  have M : ∀ x ∈ bch, x ∈ [a, b, c, d] ++ bch := fun x h => List.mem_append_right _ h
  refine .one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide))
    (.one exec_perm (M _ (by decide)) (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp)
      (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp) (.one exec_perm (M _ (by decide))
        (.one exec_mov (by simp) (.one exec_perm (M _ (by decide)) (.one exec_mov (by simp) (.nil fun e he => ?_))))))))))))
  simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, hab, hac, had, hbc, hbd, hcd,
    na ha.1 (r := .v0) (by decide), na ha.1 (r := .v1) (by decide), na ha.1 (r := .v2) (by decide), na ha.1 (r := .v17) (by decide),
    na hb.1 (r := .v0) (by decide), na hb.1 (r := .v1) (by decide), na hb.1 (r := .v2) (by decide), na hb.1 (r := .v17) (by decide),
    na hc.1 (r := .v0) (by decide), na hc.1 (r := .v2) (by decide),
    (na ha.1 (r := .v16) (by decide)).symm, (na hb.1 (r := .v16) (by decide)).symm, (na hc.1 (r := .v16) (by decide)).symm,
    nc ha.2 (r := .v5) (by decide), nc ha.2 (r := .v6) (by decide),
    nc hb.2 (r := .v6) (by decide), nc hc.2 (r := .v6) (by decide)]
  rw [permHi h.hi _ _ he, permHi h.hi _ _ he, permLo h.lo _ _ he, permLo h.lo _ _ he]
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, perm0 h.c0 _ _ (i := 0) (by decide),
      perm0 h.c0 _ _ (i := 1) (by decide), perm0 h.c0 _ _ (i := 2) (by decide), perm0 h.c0 _ _ (i := 3) (by decide),
      perm1 h.c1 _ _ (i := 0) (by decide), perm1 h.c1 _ _ (i := 1) (by decide), perm1 h.c1 _ _ (i := 2) (by decide),
      perm1 h.c1 _ _ (i := 3) (by decide)] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The registers of group `j`'s words. -/
def gregs (j : Nat) : List VSR := [xr (4 * j), xr (4 * j + 1), xr (4 * j + 2), xr (4 * j + 3)]

theorem xr_bch : ∀ a < 16, xr a ∉ bch ∧ xr a ∉ ctlRegs := by decide

theorem loadGroup_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (off : Nat → Nat) {j : Nat} (hj : j < 4) (s : State)
    (h : Ctls s.readX) (ho : ∀ k < 4, off k < 2 ^ 15)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (off k)) 16) :
    ∃ t, runBlock isa (loadGroup base off j) s = some t ∧ Same [.r11] (gregs j ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (off e) + BitVec.ofNat 64 (4 * w)) 32) := by
  obtain ⟨a, ea, sa, ma, va⟩ := loads_run hb off s ho hr 4 (by decide)
  have ne : ∀ x < 4, ∀ y < 4, x ≠ y → xr (4 * j + x) ≠ xr (4 * j + y) := fun x hx y hy h e =>
    h (by have := xr_inj _ (by omega) _ (by omega) e; omega)
  obtain ⟨b, eb, sb, mb, vb⟩ := (transpose_run (s := a) (h.congr fun x hx => sa.vec x fun hm =>
      (show ∀ x ∈ ctlRegs, x ∉ bch by decide) x hx hm) (xr_bch (4 * j + 0) (by omega)) (xr_bch (4 * j + 1) (by omega))
    (xr_bch (4 * j + 2) (by omega)) (ne 0 (by decide) 1 (by decide) (by decide))
    (ne 0 (by decide) 2 (by decide) (by decide)) (ne 0 (by decide) 3 (by decide) (by decide))
    (ne 1 (by decide) 2 (by decide) (by decide)) (ne 1 (by decide) 3 (by decide) (by decide))
    (ne 2 (by decide) 3 (by decide) (by decide))).same
  refine ⟨b, run_append ea eb, (sa.imp (fun _ h => h) fun _ h => List.mem_append_right _ h).trans
    (sb.imp nil_sub fun _ h => h), mb.trans ma, fun e he w hw => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := vb e he
  have key : ∀ i < 4, rev32 (vword (a.readX (.v (breg e))) (i ^^^ 1)) =
      rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (off e) + BitVec.ofNat 64 (4 * i)) 32) := fun i hi => by
    rw [va e he, vword_load _ _ (xor1_lt hi), xor1_xor1]
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
  · exact h0.trans (key 0 (by decide))
  · exact h1.trans (key 1 (by decide))
  · exact h2.trans (key 2 (by decide))
  · exact h3.trans (key 3 (by decide))

/-! ## And back -/

/-- What `turnGroup` leaves, for the words `z e` of block `e` in order. -/
def Turned (f : VSR → BitVec 128) (z : Nat → Nat → BitVec 32) : Prop :=
  ∀ e < 4, ∀ i < 2, vword (f (.v (if e < 2 then .v2 else .v1))) (2 * i + e % 2) = z e (2 * i + 1) ∧
    vword (f (.v (if e < 2 then .v17 else .v0))) (2 * i + e % 2) = z e (2 * i)

theorem turnGroup_run {s : State} (h : Ctls s.readX) {j : Nat} (hj : j < 4) {w : Nat → Nat}
    (hw : ∀ i < 4, w i < 4) :
    VRun (turnGroup w j) s bch fun t => Turned t.readX fun e i => lane s.readX j e (w i) := by
  have na : ∀ k < 4, ∀ r, .v r ∈ bch → xr (4 * j + k) ≠ .v r := fun k hk r m e => (xr_bch (4 * j + k) (by omega)).1 (e ▸ m)
  refine .one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide)
    (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide)
      (.nil fun e he i hi => ?_))))))))
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, Nat.reduceLT, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, na _ (hw 1 (by decide)) .v0 (by decide), na _ (hw 2 (by decide)) .v0 (by decide),
      na _ (hw 2 (by decide)) .v1 (by decide), na _ (hw 3 (by decide)) .v0 (by decide),
      na _ (hw 3 (by decide)) .v1 (by decide), na _ (hw 3 (by decide)) .v2 (by decide),
      permHi h.hi _ _ (i := 0) (by decide), permHi h.hi _ _ (i := 1) (by decide), permHi h.hi _ _ (i := 2) (by decide),
      permHi h.hi _ _ (i := 3) (by decide), permLo h.lo _ _ (i := 0) (by decide), permLo h.lo _ _ (i := 1) (by decide),
      permLo h.lo _ _ (i := 2) (by decide), permLo h.lo _ _ (i := 3) (by decide)] <;>
    exact ⟨rfl, rfl⟩

/-- The last `vperm` of a block, from the words it takes of its operands. -/
theorem storePerm {x : BitVec 128} {z : Nat → BitVec 32} {a b c d : BitVec 32} (h3 : b = z 0) (h2 : a = z 1) (h1 : d = z 2)
    (h0 : c = z 3) (x0 : vword x 0 = rev32 a) (x1 : vword x 1 = rev32 b) (x2 : vword x 2 = rev32 c)
    (x3 : vword x 3 = rev32 d) : ∀ i < 4, vword x (i ^^^ 1) = rev32 (z i) := by
  subst h3 h2 h1 h0
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  exacts [x1, x0, x3, x2]

theorem storeBlock_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {off k : Nat} (hk : k < 4) {s : State}
    (h : Ctls s.readX) {z : Nat → Nat → BitVec 32} (hz : Turned s.readX z) (ho : off < 2 ^ 15)
    (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 off) 16) :
    ∃ t, runBlock isa (storeBlock base off k) s = some t ∧ Same [.r11] [.v .v16] s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 off, 16⟩] s.mem t.mem ∧
      ∀ i < 4, t.mem.readW (s.gpr base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z k i) := by
  obtain ⟨x, ex, hx⟩ : ∃ x, exec (if k < 2 then vperm .v16 .v2 .v17 (if k = 0 then .v3 else .v4)
      else vperm .v16 .v1 .v0 (if k = 2 then .v3 else .v4)) s = some (s.writeX (.v .v16) x) ∧
      ∀ i < 4, vword x (i ^^^ 1) = rev32 (z k i) := by
    have t0 := hz k hk 0 (by decide)
    have t1 := hz k hk 1 (by decide)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, ite_true, ite_false,
        show (1 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 2 by decide] at t0 t1 ⊢
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))
        (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))
        (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))
        (perm0 h.c0 _ _ (by decide)) (perm0 h.c0 _ _ (by decide))⟩
    · exact ⟨_, exec_perm, storePerm t0.2 t0.1 t1.2 t1.1 (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))
        (perm1 h.c1 _ _ (by decide)) (perm1 h.c1 _ _ (by decide))⟩
  let a := s.writeX (.v .v16) x
  let b := a.write .r11 (BitVec.ofNat 64 off)
  have hbase : b.gpr base + b.gpr .r11 = s.gpr base + BitVec.ofNat 64 off := by
    rw [gpr_write_self, gpr_write_of_ne _ _ hb.2]; rfl
  have ec := exec_stxvd2x .v16 base .r11 b hb.1 (by rw [hbase]; exact hw)
  rw [hbase, show b.vpr .v16 = x from readX_writeX_self s (.v .v16) x] at ec
  refine ⟨_, by rw [storeBlock, runBlock_cons, ex, runStep_some, runBlock_cons, exec_li ho, runStep_some, runBlock_cons, ec,
    runStep_some, runBlock_nil], ?_, ?_, ?_⟩
  · have sa := ((Same.writeX s (.v .v16) x).imp (gs' := [.r11]) nil_sub fun _ h => h).trans
      ((Same.write a .r11 (BitVec.ofNat 64 off)).imp (fun _ h => h) nil_sub)
    exact ⟨sa.gpr, fun y hy => (by cases y <;> rfl : _ = b.readX y).trans (sa.vec y hy), sa.rd, sa.wr, sa.sp, sa.lr, sa.syms⟩
  · intro y hy
    exact ite_eq_right (fun h => hy _ List.mem_cons_self h)
  · exact fun i hi => (readW_store _ _ _ hi).trans (hx i hi)

end VG.Proof.VBlocks.PPC64LE
