module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoopN
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.Fe48.X86_64.FldL

-- separate module: the lookup's constant-time selection, built in parallel with the chain's steps

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's lookup, one limb

The registers' quadwords after each `EVEX.256` instruction of the lookup (`qv_*`), and what a limb of the lookup
(`P521C6.selLimb`) leaves: the chosen entry's `x` and `n` (or `B8 - n`) in lanes 2 and 3 of its slot.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy qword256_lanes qword_lane256 qword256_ternF8 qword256_bcast qword256_low)
open VG.Proof.Poly1305.X86_64.Avx2 (qword_and qword_or qword256_perm sel4)

/-! ## Quadwords after each instruction -/

section
variable (s : State) (d a b r : VReg) {k : Nat}

theorem qword256_qw (f : BitVec 128 → BitVec 128 → BitVec 128) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ x y, ∀ i < 2, qword (f x y) i = g (qword x i) (qword y i)) (x y : BitVec 256) (hk : k < 4) :
    qword256 (lanes256 f x y) k = g (qword256 x k) (qword256 y k) := by
  rw [qword256_lanes f x y hk, hf _ _ _ (Nat.mod_lt _ (by decide)), qword_lane256, qword_lane256]

end

/-! ## Registers by number -/

open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- `vreg n` holds `E n` (its four quadwords), for each of the 32. -/
def RA (s : State) (E : Nat → Nat → BitVec 64) : Prop := ∀ n < 32, ∀ k < 4, qv s (vreg n) k = E n k

/-- `E` with register `d` holding `v`. -/
def updE (E : Nat → Nat → BitVec 64) (d : Nat) (v : Nat → BitVec 64) : Nat → Nat → BitVec 64 :=
  fun n => if n = d then v else E n

theorem vreg_inj' : ∀ r < 32, ∀ k < 32, (vreg r = vreg k ↔ r = k) := by decide

theorem vreg_inj {r k : Nat} (hr : r < 32) (hk : k < 32) : vreg r = vreg k ↔ r = k := vreg_inj' r hr k hk

/-- What a vector instruction leaves as it was: all but the vector registers. -/
structure Same (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : t.kreg = s.kreg
  syms : t.syms = s.syms
  eq : vmL s t = t

theorem vmL_mem {a b : State} (h : vmL a b = b) (m : Mem) : vmL a { b with mem := m } = { b with mem := m } := by
  rw [← h]; rfl

theorem vmL_trans {a b c : State} (h : vmL a b = b) (h' : vmL b c = c) : vmL a c = c := by
  rw [← h', ← h]; rfl

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s t u : State} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.kreg.trans h.kreg,
    h'.syms.trans h.syms, vmL_trans h.eq h'.eq⟩

theorem same_setVy (s : State) (d : VReg) (v : BitVec 256) : Same s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : Same s (s.setVz d a b c e) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ra_setVy {s : State} {E : Nat → Nat → BitVec 64} (h : RA s E) {d : Nat} (hd : d < 32) (val : BitVec 256)
    {v : Nat → BitVec 64} (hv : ∀ k < 4, qword256 val k = v k) : RA (s.setVy (vreg d) val) (updE E d v) :=
  fun n hn k hk => by
    rw [qv_setVy, updE]
    by_cases e : n = d
    · rw [ite_eq_left ((vreg_inj hn hd).2 e), ite_eq_left e]; exact hv k hk
    · rw [ite_eq_right (fun h => e ((vreg_inj hn hd).1 h)), ite_eq_right e]; exact h n hn k hk

/-- An instruction that writes `vreg d` (as `ymm`), quadword `k` with `v k`, and nothing else. -/
theorem stepY {i : Instr} {s₀ s : State} {E : Nat → Nat → BitVec 64} {d : Nat} (hd : d < 32) {val : BitVec 256}
    (hx : exec i s = some (s.setVy (vreg d) val)) {v : Nat → BitVec 64} (hv : ∀ k < 4, qword256 val k = v k)
    (h0 : Same s₀ s) (h : RA s E) {is : List Instr} {P : State → Prop}
    (k : ∀ t, Same s₀ t → RA t (updE E d v) → WP isa (.block is) t P) : WP isa (.block (i :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, hx, k _ (h0.trans (same_setVy _ _ _)) (ra_setVy h hd val hv)⟩

section Ops
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {d a b : Nat} {is : List Instr} {P : State → Prop}

theorem eop_exec (o : EOp) (s : State) : exec (.eop o) s = some (o.exec s) := rfl

/-- An instruction that writes `f` on the lanes of `vreg a` and `vreg b` into `vreg d`, quadword by quadword `g`. -/
theorem stLanes {i : Instr} (f : BitVec 128 → BitVec 128 → BitVec 128) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ x y, ∀ j < 2, qword (f x y) j = g (qword x j) (qword y j)) (hd : d < 32) (ha : a < 32) (hb : b < 32)
    (hx : exec i s = some (s.setVy (vreg d) (lanes256 f (s.vy (vreg a)) (s.vy (vreg b))))) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => g (E a q) (E b q)) → WP isa (.block is) t P) :
    WP isa (.block (i :: is)) s P :=
  stepY hd hx (fun q hq => by rw [← h a ha q hq, ← h b hb q hq]; exact qword256_qw f g hf _ _ hq) h0 h k

theorem stAnd (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => E a q &&& E b q) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.bin .vpandq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stLanes _ _ (fun x y j _ => qword_and x y j) hd ha hb rfl h0 h k

theorem stOr (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => E a q ||| E b q) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.bin .vporq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stLanes _ _ (fun x y j _ => qword_or x y j) hd ha hb rfl h0 h k

theorem stSub (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => E a q - E b q) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.bin .vpsubq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stLanes _ _ (fun x y _ hj => VG.Proof.X25519.X86_64.Ifma.qword_psubq x y hj) hd ha hb rfl h0 h k

theorem stZero (hd : d < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun _ => 0) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.bin .vpxorq (vreg d) (vreg d) (vreg d)) :: is)) s P :=
  stepY hd rfl (fun _ hq =>
    (qword256_qw _ (fun x y => x ^^^ y) (fun x y i _ => VG.Proof.X25519.X86_64.Ifma.qword_xor x y i) _ _ hq).trans
      BitVec.xor_self) h0 h k

theorem stSra (hd : d < 32) (ha : a < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => (E a q).sshiftRight 63) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.vpsraq (vreg d) (vreg a) 63) :: is)) s P :=
  stLanes (b := a) _ (fun x _ => x.sshiftRight 63) (fun x _ j hj => VG.Proof.P256.X86_64.Ifma.qword_sraq x (by decide) hj)
    hd ha ha rfl h0 h k

theorem stTern (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => E d q ||| (E a q &&& E b q)) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.vpternlogq (vreg d) (vreg a) (vreg b) 248) :: is)) s P :=
  stepY hd rfl (fun q hq => by
    rw [← h d hd q hq, ← h a ha q hq, ← h b hb q hq]; exact qword256_ternF8 _ _ _ hq) h0 h k

theorem stPerm (o : BitVec 8) (hd : d < 32) (ha : a < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => E a (sel4 o.toNat q)) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.vpermq (vreg d) (vreg a) o) :: is)) s P :=
  stepY hd rfl (fun q hq => by
    rw [← h a ha _ (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _)]; exact qword256_perm _ _ hq) h0 h k

theorem stBcast (hd : d < 32) (ha : a < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun _ => E a 0) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.vpbroadcastq (vreg d) (vreg a)) :: is)) s P :=
  stepY hd rfl (fun q hq => by rw [← h a ha 0 (by decide)]; exact qword256_bcast _ hq) h0 h k

theorem stMovq (g : Reg) (hd : d < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => if q = 0 then s.gpr g else 0) → WP isa (.block is) t P) :
    WP isa (.block (.eop (.vmovq (vreg d) g) :: is)) s P :=
  stepY hd rfl (fun _ hq => qword256_low _ hq) h0 h k

theorem stLoad {m : MemOp} (hd : d < 32) (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * q)) 64) →
      WP isa (.block is) t P) :
    WP isa (.block (.evLoad (vreg d) m :: is)) s P :=
  stepY hd (by simp only [exec, State.load256, hr, ite_true, Option.map_some]) (fun q hq => qword256_readW _ _ hq) h0 h k

theorem stBLoad {m : MemOp} (hd : d < 32) (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun _ => s.mem.readW (s.ea m) 64) → WP isa (.block is) t P) :
    WP isa (.block (.evBroadcastLoad (vreg d) m :: is)) s P :=
  stepY hd (by simp only [exec, State.load64, hr, ite_true, Option.map_some]) (fun q hq => qword256_bcast _ hq) h0 h k

/-- Quadword `k` of a register from its 128-bit lanes. -/
theorem qv_vz (s : State) (r : VReg) {k : Nat} (hk : k < 4) : qv s r k = qword (s.vz r (k / 2)) (k % 2) := by
  rw [vz_lo s r (by omega)]
  show qword256 _ _ = _
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_eq]; rfl

theorem ra_setVz {s : State} {E : Nat → Nat → BitVec 64} (h : RA s E) {d : Nat} (hd : d < 32) (L : Nat → BitVec 128)
    {v : Nat → BitVec 64} (hv : ∀ k < 4, qword (L (k / 2)) (k % 2) = v k) :
    RA (s.setVz (vreg d) (L 0) (L 1) (L 2) (L 3)) (updE E d v) := fun n hn k hk => by
  rw [qv_vz _ _ hk, vz_setVz _ _ _ L (by omega), updE]
  by_cases e : n = d
  · rw [ite_eq_left ((vreg_inj hn hd).2 e), ite_eq_left e]; exact hv k hk
  · rw [ite_eq_right (fun h => e ((vreg_inj hn hd).1 h)), ite_eq_right e, ← qv_vz _ _ hk]; exact h n hn k hk

theorem qword_blend (m : BitVec 64) (x y : BitVec 128) {k : Nat} (hk : k < 4) :
    qword (maskBlendQ m x y (k / 2)) (k % 2) = if m.getLsbD k then qword y (k % 2) else qword x (k % 2) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [maskBlendQ, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd,
      VG.X86_64.StraightY.qword_app _ _ (by decide : (0 : Nat) < 2), VG.X86_64.StraightY.qword_app _ _ (by decide : (1 : Nat) < 2),
      ↓reduceIte, Nat.one_ne_zero] <;> split <;> rfl

theorem stBlend (m : KReg) (hm : m ≠ .k0) (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q => if (s.kreg m).getLsbD q then E b q else E a q) →
      WP isa (.block is) t P) :
    WP isa (.block (.vpblendmq (vreg d) m (vreg a) (vreg b) :: is)) s P := by
  let F : Nat → BitVec 128 := fun i => maskBlendQ (s.kreg m) (s.vz (vreg a) i) (s.vz (vreg b) i) i
  have hx : exec (.vpblendmq (vreg d) m (vreg a) (vreg b)) s = some (s.setVz (vreg d) (F 0) (F 1) (F 2) (F 3)) := by
    cases m with
    | k0 => exact absurd rfl hm
    | _ => rfl
  refine WP.block_cons_iff.2 ⟨_, hx, k _ (h0.trans (same_setVz s (vreg d) (F 0) (F 1) (F 2) (F 3)))
    (ra_setVz h hd F fun q hq => ?_)⟩
  show qword (maskBlendQ (s.kreg m) (s.vz (vreg a) (q / 2)) (s.vz (vreg b) (q / 2)) (q / 2)) (q % 2) = _
  rw [qword_blend _ _ _ hq, ← qv_vz _ _ hq, ← qv_vz _ _ hq, h a ha q hq, h b hb q hq]

theorem qword_kAdd (sub : Bool) (m : BitVec 64) (x a b : BitVec 256) {j : Nat} (hj : j < 4) :
    qword256 (maskArithQ sub m x a b) j =
      if m.getLsbD j then (if sub then qword256 a j - qword256 b j else qword256 a j + qword256 b j) else qword256 x j := by
  rw [maskArithQ, VG.Proof.Poly1305.X86_64.Avx2.qword256_cat _ _ _ _ hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem add0 (x : BitVec 64) : x + 0 = x := BitVec.add_zero x

theorem stKAdd (sub : Bool) (m : KReg) (hm : m ≠ .k0) (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s)
    (h : RA s E)
    (k : ∀ t, Same s₀ t → RA t (updE E d fun q =>
      if (s.kreg m).getLsbD q then (if sub then E a q - E b q else E a q + E b q) else E d q) → WP isa (.block is) t P) :
    WP isa (.block (.kAddSub sub (vreg d) m (vreg a) (vreg b) :: is)) s P := by
  refine stepY hd (val := maskArithQ sub (s.kreg m) (s.vy (vreg d)) (s.vy (vreg a)) (s.vy (vreg b))) ?_
    (fun q hq => ?_) h0 h k
  · cases m with
    | k0 => exact absurd rfl hm
    | _ => rfl
  · have ea : qword256 (s.vy (vreg a)) q = E a q := h a ha q hq
    have eb : qword256 (s.vy (vreg b)) q = E b q := h b hb q hq
    have ed : qword256 (s.vy (vreg d)) q = E d q := h d hd q hq
    rw [qword_kAdd _ _ _ _ _ hq, ea, eb, ed]

theorem stStore {m : MemOp} {r : Nat} (hw : InRegions s.wr (s.ea m) 32)
    (k : WP isa (.block is) { s with mem := s.mem.writeW (s.ea m) (s.vy (vreg r)) } P) :
    WP isa (.block (.evStore m (vreg r) :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, by simp only [exec, State.store256, hw, ite_true], k⟩

end Ops

/-! ## One limb -/

section Limb
open VG.Impl.Fe48.X86_64.P521C6 (selTerm selRed selLimb tab CS MK selScal selMask selMasks selOff)
variable {s₀ : State} {is : List Instr} {P : State → Prop}

theorem Same.ea {s t : State} (h : Same s t) (m : MemOp) : t.ea m = s.ea m := by
  unfold State.ea; rw [h.gpr]

/-- The or, over the slot pairs `l`, of each pair's quadword `X t q` under its mask `M t q`. -/
def scanQ (M X : Nat → Nat → BitVec 64) (a : Nat → BitVec 64) (l : List Nat) (q : Nat) : BitVec 64 :=
  l.foldl (fun c t => c ||| (M t q &&& X t q)) (a q)

/-- Quadword `q` of slot pair `t`'s `x`, at limb `δ`. -/
def tabX (s₀ : State) (δ : Int) (t q : Nat) : BitVec 64 :=
  s₀.mem.readW (s₀.ea (rbM δ (at_ .r11 (tab.getD t (0, 0)).1)) + BitVec.ofNat 64 (8 * q)) 64

/-- Quadword `q` of slot pair `t`'s `n`, at limb `δ`. -/
def tabN (s₀ : State) (δ : Int) (t q : Nat) : BitVec 64 :=
  s₀.mem.readW (s₀.ea (rbM δ (at_ .r11 (tab.getD t (0, 0)).2)) + BitVec.ofNat 64 (8 * q)) 64

/-- The slot pairs' places can be read. -/
def TabRd (s₀ : State) (δ : Int) : Prop :=
  ∀ t < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM δ (at_ .r11 (tab.getD t (0, 0)).1))) 32 ∧
    InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM δ (at_ .r11 (tab.getD t (0, 0)).2))) 32

theorem scan_ok {δ : Int} (M : Nat → Nat → BitVec 64) (hR : TabRd s₀ δ) : ∀ (l : List Nat), (∀ t ∈ l, t < 8) →
    ∀ {s : State} {E : Nat → Nat → BitVec 64}, Same s₀ s → RA s E → (∀ t < 8, E (21 + t) = M t) →
    (∀ t E', Same s₀ t → RA t E' → (∀ n, n ≠ 16 → n ≠ 17 → n ≠ 18 → E' n = E n) →
      E' 16 = scanQ M (tabX s₀ δ) (E 16) l → E' 17 = scanQ M (tabN s₀ δ) (E 17) l → WP isa (.block is) t P) →
    WP isa (.block ((l.flatMap fun t => (selTerm t).map (rbI δ)) ++ is)) s P
  | [], _, s, E, h0, h, _, k => k s E h0 h (fun _ _ _ _ => rfl) rfl rfl
  | t :: l, hl, s, E, h0, h, hM, k => by
    have ht : t < 8 := hl t List.mem_cons_self
    simp only [List.flatMap_cons, selTerm, List.map_cons, List.map_nil, rbI, List.cons_append,
      List.nil_append]
    refine stLoad (d := 18) (by decide) (by rw [h0.rd, h0.wr, h0.ea]; exact (hR t ht).1) h0 h fun s1 h1 r1 => ?_
    refine stTern (d := 16) (a := 21 + t) (b := 18) (by decide) (by omega) (by decide) h1 r1 fun s2 h2 r2 => ?_
    refine stLoad (d := 18) (by decide) (by rw [h2.rd, h2.wr, h2.ea]; exact (hR t ht).2) h2 r2 fun s3 h3 r3 => ?_
    refine stTern (d := 17) (a := 21 + t) (b := 18) (by decide) (by omega) (by decide) h3 r3 fun s4 h4 r4 => ?_
    refine scan_ok M hR l (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) h4 r4 (fun t' ht' => ?_)
      fun u E' hu hE' hf h16 h17 => k u E' hu hE' (fun n a b c => ?_) ?_ ?_
    · simp only [updE, show 21 + t' ≠ 17 by omega, show 21 + t' ≠ 18 by omega, show 21 + t' ≠ 16 by omega, ↓reduceIte]
      exact hM t' ht'
    · rw [hf n (by omega) (by omega) (by omega)]; simp only [updE, a, b, c, ↓reduceIte]
    · rw [h16]
      show scanQ _ _ _ l = scanQ _ _ (fun q => E 16 q ||| (M t q &&& tabX s₀ δ t q)) l
      congr 1; funext q
      simp only [updE, show 21 + t ≠ 18 by omega, show (16 : Nat) ≠ 17 by decide, show (16 : Nat) ≠ 18 by decide,
        ↓reduceIte, hM t ht, tabX, h0.mem, h0.ea]
    · rw [h17]
      show scanQ _ _ _ l = scanQ _ _ (fun q => E 17 q ||| (M t q &&& tabN s₀ δ t q)) l
      congr 1; funext q
      simp only [updE, show 21 + t ≠ 18 by omega, show 21 + t ≠ 16 by omega, show (17 : Nat) ≠ 18 by decide,
        show (17 : Nat) ≠ 16 by decide, ↓reduceIte, hM t ht, tabN, h2.mem, h2.ea]

/-- The or of a register's four quadwords, as `selRed` leaves it in quadword `q`. -/
def redQ (R : Nat → BitVec 64) (q : Nat) : BitVec 64 :=
  (R q ||| R (sel4 (78 : BitVec 8).toNat q)) |||
    (R (sel4 (177 : BitVec 8).toNat q) ||| R (sel4 (78 : BitVec 8).toNat (sel4 (177 : BitVec 8).toNat q)))

theorem red_ok {δ : Int} {r : Nat} (hr : r < 18) {s : State} {E : Nat → Nat → BitVec 64} (h0 : Same s₀ s) (h : RA s E)
    (k : ∀ t E', Same s₀ t → RA t E' → (∀ n, n ≠ r → n ≠ 18 → E' n = E n) → E' r = redQ (E r) →
      WP isa (.block is) t P) :
    WP isa (.block ((selRed r).map (rbI δ) ++ is)) s P := by
  simp only [selRed, List.map_cons, List.map_nil, rbI, List.cons_append, List.nil_append]
  refine stPerm (d := 18) (a := r) 78 (by decide) (by omega) h0 h fun s1 h1 r1 => ?_
  refine stOr (d := r) (a := r) (b := 18) (by omega) (by omega) (by decide) h1 r1 fun s2 h2 r2 => ?_
  refine stPerm (d := 18) (a := r) 177 (by decide) (by omega) h2 r2 fun s3 h3 r3 => ?_
  refine stOr (d := r) (a := r) (b := 18) (by omega) (by omega) (by decide) h3 r3 fun s4 h4 r4 => ?_
  refine k s4 _ h4 r4 (fun n a b => ?_) ?_
  · simp only [updE, a, b, ↓reduceIte]
  · funext q
    simp only [updE, show r ≠ 18 by omega, ↓reduceIte, redQ]

/-- Quadword `q` of the slot `d` after a limb at `δ`: lane 2 the chosen `x`, lane 3 the chosen `n` (or `B8 - n` under
`k7`), lanes 0 and 1 as they were (with `k4 = 4`, `k5 = 8`). -/
def limbQ (s₀ : State) (δ : Int) (d : Nat) (M : Nat → Nat → BitVec 64) (q : Nat) : BitVec 64 :=
  if (s₀.kreg .k5).getLsbD q then
    (if (s₀.kreg .k7).getLsbD q then
      s₀.mem.readW (s₀.ea (rbM δ (at_ .r11 (CS + 8)))) 64 - redQ (scanQ M (tabN s₀ δ) (fun _ => 0) (List.range 8)) q
     else redQ (scanQ M (tabN s₀ δ) (fun _ => 0) (List.range 8)) q)
  else if (s₀.kreg .k4).getLsbD q then redQ (scanQ M (tabX s₀ δ) (fun _ => 0) (List.range 8)) q
  else s₀.mem.readW (s₀.ea (rbM δ (at_ .r11 d)) + BitVec.ofNat 64 (8 * q)) 64

theorem limb_ok {δ : Int} {d : Nat} (M : Nat → Nat → BitVec 64) {E : Nat → Nat → BitVec 64} (hR : TabRd s₀ δ)
    (h : RA s₀ E) (hM : ∀ t < 8, E (21 + t) = M t)
    (hB : InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM δ (at_ .r11 (CS + 8)))) 8)
    (hDr : InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM δ (at_ .r11 d))) 32) (hDw : InRegions s₀.wr (s₀.ea (rbM δ (at_ .r11 d))) 32)
    (k : ∀ t, t.gpr = s₀.gpr → t.rd = s₀.rd → t.wr = s₀.wr → t.kreg = s₀.kreg → t.syms = s₀.syms → vmL s₀ t = t →
      (∃ E', RA t E' ∧ ∀ n, n ≠ 16 → n ≠ 17 → n ≠ 18 → n ≠ 19 → E' n = E n) →
      (∃ v : BitVec 256, t.mem = s₀.mem.writeW (s₀.ea (rbM δ (at_ .r11 d))) v ∧ ∀ q < 4, qword256 v q = limbQ s₀ δ d M q) →
      WP isa (.block is) t P) :
    WP isa (.block ((selLimb d).map (rbI δ) ++ is)) s₀ P := by
  simp only [selLimb, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, rbI, List.append_assoc,
    List.cons_append, List.nil_append]
  refine stZero (d := 16) (by decide) (Same.refl _) h fun s1 h1 r1 => ?_
  refine stZero (d := 17) (by decide) h1 r1 fun s2 h2 r2 => ?_
  refine scan_ok M hR (List.range 8) (fun t ht => List.mem_range.1 ht) h2 r2 (fun t ht => ?_)
    fun s3 E3 h3 r3 f3 x3 n3 => ?_
  · simp only [updE, show 21 + t ≠ 17 by omega, show 21 + t ≠ 16 by omega, ↓reduceIte]; exact hM t ht
  refine red_ok (r := 16) (by decide) h3 r3 fun s4 E4 h4 r4 f4 x4 => ?_
  refine red_ok (r := 17) (by decide) h4 r4 fun s5 E5 h5 r5 f5 x5 => ?_
  refine stBLoad (d := 18) (by decide) (by rw [h5.rd, h5.wr, h5.ea]; exact hB) h5 r5 fun s6 h6 r6 => ?_
  refine stKAdd (d := 17) (a := 18) (b := 17) true .k7 (by decide) (by decide) (by decide) (by decide) h6 r6
    fun s7 h7 r7 => ?_
  refine stLoad (d := 19) (by decide) (by rw [h7.rd, h7.wr, h7.ea]; exact hDr) h7 r7 fun s8 h8 r8 => ?_
  refine stZero (d := 18) (by decide) h8 r8 fun s9 h9 r9 => ?_
  refine stKAdd (d := 19) (a := 16) (b := 18) false .k4 (by decide) (by decide) (by decide) (by decide) h9 r9
    fun s10 h10 r10 => ?_
  refine stKAdd (d := 19) (a := 17) (b := 18) false .k5 (by decide) (by decide) (by decide) (by decide) h10 r10
    fun s11 h11 r11 => ?_
  refine stStore (by rw [h11.wr, h11.ea]; exact hDw) ?_
  refine k _ h11.gpr h11.rd h11.wr h11.kreg h11.syms (vmL_mem h11.eq _) ⟨_, r11, fun n a b c e => ?_⟩ ⟨_, by rw [h11.mem, h11.ea], fun q hq => ?_⟩
  · simp only [updE, b, c, e, ↓reduceIte]
    rw [f5 n b c, f4 n a c, f3 n a b c]; simp only [updE, a, b, ↓reduceIte]
  · show qv s11 (vreg 19) q = _
    rw [r11 19 (by decide) q hq]
    have e16 : E5 16 = redQ (scanQ M (tabX s₀ δ) (fun _ => 0) (List.range 8)) := by
      rw [f5 16 (by decide) (by decide), x4, x3]; rfl
    have e17 : E5 17 = redQ (scanQ M (tabN s₀ δ) (fun _ => 0) (List.range 8)) := by
      rw [x5, f4 17 (by decide) (by decide), n3]; rfl
    simp only [updE, ↓reduceIte, show (16 : Nat) ≠ 18 by decide, show (16 : Nat) ≠ 19 by decide,
      show (16 : Nat) ≠ 17 by decide, show (17 : Nat) ≠ 18 by decide, show (17 : Nat) ≠ 19 by decide, e16, e17,
      h10.kreg, h9.kreg, h6.kreg, h7.mem, h7.ea, h5.mem, h5.ea, limbQ, Bool.false_eq_true,
      show (19 : Nat) ≠ 18 by decide, show (18 : Nat) ≠ 19 by decide, add0]

/-! ## The masks choose one entry -/

/-- The mask of slot pair `t`, lane `q`, for entry `idx`. -/
def oneHot (idx t q : Nat) : BitVec 64 := if 4 * t + q = idx then BitVec.allOnes 64 else 0

theorem z_and (x : BitVec 64) : (0 : BitVec 64) &&& x = 0 := BitVec.zero_and

theorem foldl_one (g : Nat → BitVec 64) (t0 : Nat) (hg : ∀ t, t ≠ t0 → g t = 0) :
    ∀ (l : List Nat), l.Nodup → ∀ a, l.foldl (fun c t => c ||| g t) a = a ||| (if t0 ∈ l then g t0 else 0)
  | [], _, a => by simp
  | t :: l, hn, a => by
    rw [List.foldl_cons, foldl_one g t0 hg l hn.of_cons]
    by_cases e : t = t0
    · subst e
      simp [(List.nodup_cons.1 hn).1]
    · rw [hg t e]
      simp [Ne.symm e]

theorem scan_one (X : Nat → Nat → BitVec 64) {idx : Nat} (hi : idx < 32) {q : Nat} (hq : q < 4) :
    scanQ (fun t q => oneHot idx t q) X (fun _ => 0) (List.range 8) q = if q = idx % 4 then X (idx / 4) q else 0 := by
  have e : (fun c t => c ||| (oneHot idx t q &&& X t q)) =
      fun c t => c ||| (if 4 * t + q = idx then X t q else 0) := by
    funext c t
    by_cases h : 4 * t + q = idx <;> simp only [oneHot, h, ↓reduceIte, BitVec.allOnes_and, z_and]
  unfold scanQ
  rw [e, foldl_one _ (idx / 4) (fun t ht => by rw [ite_eq_right_iff]; omega) _ List.nodup_range]
  simp only [List.mem_range, show idx / 4 < 8 by omega, ↓reduceIte]
  by_cases h : q = idx % 4
  · rw [ite_eq_left (by omega), ite_eq_left h]; simp
  · rw [ite_eq_right (by omega), ite_eq_right h]; simp

theorem s78_2 : sel4 (78 : BitVec 8).toNat 2 = 0 := by decide
theorem s78_3 : sel4 (78 : BitVec 8).toNat 3 = 1 := by decide
theorem s177_2 : sel4 (177 : BitVec 8).toNat 2 = 3 := by decide
theorem s177_3 : sel4 (177 : BitVec 8).toNat 3 = 2 := by decide

theorem pick (X : Nat → Nat → BitVec 64) {idx : Nat} (hi : idx < 32) {q : Nat} (hq : q = 2 ∨ q = 3) :
    redQ (scanQ (fun t q => oneHot idx t q) X (fun _ => 0) (List.range 8)) q = X (idx / 4) (idx % 4) := by
  have L := fun q' (h : q' < 4) => scan_one X hi h
  have hm : idx % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases hq with rfl | rfl <;>
    simp only [redQ, s78_2, s78_3, s177_2, s177_3, L 0 (by decide), L 1 (by decide), L 2 (by decide), L 3 (by decide)] <;>
    rcases (by omega : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3) with h | h | h | h <;>
    simp [h]

/-! ## The masks -/

theorem qv_setReg (t : State) (r : Reg) (x : BitVec 64) (d : VReg) (k : Nat) : qv (t.setReg r x) d k = qv t d k := by
  cases d <;> rfl

theorem qv_setK (t : State) (kr : KReg) (x : BitVec 64) (d : VReg) (k : Nat) : qv (t.setK kr x) d k = qv t d k := by
  cases d <;> rfl

theorem qv_setFlags (t : State) (c o z g : Option Bool) (d : VReg) (k : Nat) : qv (t.setFlags c o z g) d k = qv t d k := by
  cases d <;> rfl

theorem setK_gpr (t : State) (kr : KReg) (x : BitVec 64) : (t.setK kr x).gpr = t.gpr := rfl
theorem setK_mem (t : State) (kr : KReg) (x : BitVec 64) : (t.setK kr x).mem = t.mem := rfl
theorem setK_rd (t : State) (kr : KReg) (x : BitVec 64) : (t.setK kr x).rd = t.rd := rfl
theorem setK_wr (t : State) (kr : KReg) (x : BitVec 64) : (t.setK kr x).wr = t.wr := rfl
theorem setK_kreg (t : State) (kr k' : KReg) (x : BitVec 64) : (t.setK kr x).kreg k' = if k' = kr then x else t.kreg k' := rfl
theorem setReg_kreg (t : State) (r : Reg) (x : BitVec 64) : (t.setReg r x).kreg = t.kreg := by cases r <;> rfl
theorem setR_gpr (t : State) (r r' : Reg) (x : BitVec 64) : (t.setReg r x).gpr r' = if r' = r then x else t.gpr r' := rfl
theorem setR_mem (t : State) (r : Reg) (x : BitVec 64) : (t.setReg r x).mem = t.mem := rfl
theorem setR_rd (t : State) (r : Reg) (x : BitVec 64) : (t.setReg r x).rd = t.rd := rfl
theorem setR_wr (t : State) (r : Reg) (x : BitVec 64) : (t.setReg r x).wr = t.wr := rfl
theorem setK_syms (t : State) (kr : KReg) (x : BitVec 64) : (t.setK kr x).syms = t.syms := rfl
theorem setReg_syms (t : State) (r : Reg) (x : BitVec 64) : (t.setReg r x).syms = t.syms := by cases r <;> rfl
theorem setFlags_syms (t : State) (c o z g : Option Bool) : (t.setFlags c o z g).syms = t.syms := rfl
theorem setFlags_kreg (t : State) (c o z g : Option Bool) : (t.setFlags c o z g).kreg = t.kreg := rfl

/-- The digit byte's place. -/
def dgM : MemOp := { base := .rdi, index := some .rcx, disp := MK }

theorem scal_ok {s : State} {v : Nat} (hv64 : v < 64) (hrd : InRegions (s.rd ++ s.wr) (s.ea dgM) 1)
    (hv : s.mem (s.ea dgM) = BitVec.ofNat 8 v) :
    WP isa (.block selScal) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 (2 ^ (v % 32)) ∧ (∀ q < 4, (t.kreg .k7).getLsbD q = decide (v < 32)) ∧
      (∀ kr, kr ≠ .k7 → t.kreg kr = s.kreg kr) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.gpr r = s.gpr r) ∧ (∀ d k, qv t d k = qv s d k) ∧ vmL s t = t := by
  have e1 : ∀ v < 64, ∀ q < 4, (kmovw (BitVec.setWidth 64 (BitVec.ofNat 8 v) >>> 5 - 1 &&& BitVec.signExtend 64
      (15 : BitVec 32))).getLsbD q = decide (v < 32) := by decide +kernel
  have e2 : ∀ v < 64, VarShiftOp.shl.eval (BitVec.setWidth 64 (1 : BitVec 32))
      ((BitVec.setWidth 64 (BitVec.ofNat 8 v) &&& BitVec.signExtend 64 (31 : BitVec 32)).toNat % 64) =
      BitVec.ofNat 64 (2 ^ (v % 32)) := by decide +kernel
  simp only [selScal, dgM] at hrd hv ⊢
  xrun [hrd, hv, setK_gpr, setK_mem, setK_rd, setK_wr, setK_kreg, setReg_kreg, setFlags_kreg, qv_setReg, qv_setK,
    qv_setFlags, execShiftCl, setK_syms, setReg_syms, setFlags_syms]
  exact ⟨e2 v hv64, e1 v hv64, fun kr h => by simp only [h, ↓reduceIte], fun r h1 h2 h3 => by simp only [h1, h2, h3, ↓reduceIte],
    fun _ _ => trivial, rfl⟩

theorem oneHot_eq : ∀ j < 32, ∀ i < 32, (0 - (BitVec.ofNat 64 (2 ^ i) &&& BitVec.ofNat 64 (2 ^ j))).sshiftRight 63 =
    if i = j then BitVec.allOnes 64 else 0 := by decide +kernel

/-- The select table, `selOff` past the constants at `r10`: word `i` is `2 ^ i`, readable. -/
def SelOk (s : State) : Prop :=
  (∀ t < 8, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (selOff + 32 * t)) 32) ∧
    ∀ i < 32, s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (selOff + 8 * i)) 64 = BitVec.ofNat 64 (2 ^ i)

theorem maskT_ok {j : Nat} (hj : j < 32) {s₀ : State} (hS : SelOk s₀)
    (h9 : s₀.gpr .r9 = s₀.gpr .r10 + BitVec.ofNat 64 selOff) :
    ∀ (l : List Nat), (∀ t ∈ l, t < 8) →
    ∀ {s : State} {E : Nat → Nat → BitVec 64}, Same s₀ s → RA s E → (∀ q < 4, E 20 q = BitVec.ofNat 64 (2 ^ j)) →
    (∀ q, E 19 q = 0) →
    (∀ t E', Same s₀ t → RA t E' → (∀ n, (∀ u ∈ l, n ≠ 21 + u) → E' n = E n) →
      (∀ u ∈ l, ∀ q < 4, E' (21 + u) q = oneHot j u q) → WP isa (.block is) t P) →
    WP isa (.block ((l.flatMap selMask) ++ is)) s P
  | [], _, s, E, h0, h, _, _, k => k s E h0 h (fun _ _ => rfl) (fun _ h => absurd h List.not_mem_nil)
  | t :: l, hl, s, E, h0, h, h20, h19, k => by
    have ht : t < 8 := hl t List.mem_cons_self
    simp only [List.flatMap_cons, selMask, List.cons_append, List.nil_append]
    have ea : s.ea (at_ .r9 (32 * t)) = s₀.gpr .r10 + BitVec.ofNat 64 (selOff + 32 * t) := by
      rw [ea_at, h0.gpr, h9, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine stLoad (d := 21 + t) (by omega) (by rw [ea, h0.rd, h0.wr]; exact hS.1 t ht) h0 h fun s1 h1 r1 => ?_
    refine stAnd (d := 21 + t) (a := 21 + t) (b := 20) (by omega) (by omega) (by decide) h1 r1 fun s2 h2 r2 => ?_
    refine stSub (d := 21 + t) (a := 19) (b := 21 + t) (by omega) (by decide) (by omega) h2 r2 fun s3 h3 r3 => ?_
    refine stSra (d := 21 + t) (a := 21 + t) (by omega) (by omega) h3 r3 fun s4 h4 r4 => ?_
    refine maskT_ok hj hS h9 l (fun u hu => hl u (List.mem_cons_of_mem _ hu)) h4 r4 (fun q hq => ?_) (fun q => ?_)
      fun u E' hu hE' hf hv => k u E' hu hE' (fun n hn => ?_) (fun u' hu' q hq => ?_)
    · simp only [updE, show (20 : Nat) ≠ 21 + t by omega, ↓reduceIte]; exact h20 q hq
    · simp only [updE, show (19 : Nat) ≠ 21 + t by omega, ↓reduceIte]; exact h19 q
    · rw [hf n fun u hu => hn u (List.mem_cons_of_mem _ hu)]
      simp only [updE, hn t List.mem_cons_self, ↓reduceIte]
    · rcases List.mem_cons.1 hu' with rfl | hu'
      · by_cases e : u' ∈ l
        · exact hv u' e q hq
        · rw [hf _ fun w hw h => e (by rw [show u' = w by omega]; exact hw)]
          simp only [updE, ↓reduceIte, show (20 : Nat) ≠ 21 + u' by omega, show (19 : Nat) ≠ 21 + u' by omega, h0.mem,
            ea, h19, h20 q hq]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show selOff + 32 * u' + 8 * q = selOff + 8 * (4 * u' + q) by omega,
            hS.2 _ (by omega), oneHot_eq j hj _ (by omega)]
          rfl
      · exact hv u' hu' q hq

theorem ra_self (s : State) : RA s fun n k => qv s (vreg n) k := fun _ _ _ _ => rfl

/-- The masks: `k7`'s lanes set for a digit below 32 (a negated entry), `ymm21 + u` the one-hot masks of entry
`v % 32`. -/
theorem masks_ok {s : State} {v : Nat} (hv64 : v < 64) (hrd : InRegions (s.rd ++ s.wr) (s.ea dgM) 1)
    (hv : s.mem (s.ea dgM) = BitVec.ofNat 8 v) (hS : SelOk s) :
    WP isa (.block selMasks) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧
      (∀ q < 4, (t.kreg .k7).getLsbD q = decide (v < 32)) ∧ (∀ kr, kr ≠ .k7 → t.kreg kr = s.kreg kr) ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r9 → t.gpr r = s.gpr r) ∧ vmL s t = t ∧
      ∀ u < 8, ∀ q < 4, qv t (vreg (21 + u)) q = oneHot (v % 32) u q := by
  rw [selMasks, List.append_assoc, WP.block_append_iff]
  refine WP.mono (scal_ok hv64 hrd hv) fun t1 ⟨c1, k71, ko1, m1, d1, w1, y1, g1, _, e1⟩ => ?_
  simp only [List.cons_append]
  refine stMovq (g := .rcx) (d := 20) (by decide) (Same.refl t1) (ra_self t1) fun t2 h2 r2 => ?_
  refine stBcast (d := 20) (a := 20) (by decide) (by decide) h2 r2 fun t3 h3 r3 => ?_
  refine stZero (d := 19) (by decide) h3 r3 fun t4 h4 r4 => ?_
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  have g10 : t4.gpr .r10 = s.gpr .r10 := by rw [h4.gpr]; exact g1 .r10 (by decide) (by decide) (by decide)
  have hS5 : SelOk (t4.setReg .r9 (t4.ea (at_ .r10 selOff))) := by
    simp only [SelOk, setR_rd, setR_wr, setR_mem, setR_gpr, show Reg.r10 ≠ Reg.r9 by decide, ↓reduceIte, g10, h4.rd,
      h4.wr, h4.mem, m1, d1, w1]
    exact hS
  have r5 := fun n (hn : n < 32) k (hk : k < 4) =>
    (qv_setReg t4 .r9 (t4.ea (at_ .r10 selOff)) (vreg n) k).trans (r4 n hn k hk)
  rw [← List.append_nil ((List.range 8).flatMap selMask)]
  refine maskT_ok (j := v % 32) (Nat.mod_lt _ (by decide)) hS5
    (by simp only [setR_gpr, show Reg.r10 ≠ Reg.r9 by decide, ↓reduceIte]; exact ea_at _ _ _)
    (List.range 8) (fun t ht => List.mem_range.1 ht) (Same.refl _) r5 (fun q hq => ?_) (fun q => ?_)
    fun u E' hu hE' _ hv' => WP.block_nil ?_
  · simp only [updE, ↓reduceIte, Nat.reduceEqDiff, c1]
  · simp only [updE, ↓reduceIte]
  · refine ⟨by rw [hu.mem, setR_mem, h4.mem, m1], by rw [hu.rd, setR_rd, h4.rd, d1],
      by rw [hu.wr, setR_wr, h4.wr, w1], by rw [hu.syms, setReg_syms, h4.syms, y1], fun q hq => ?_, fun kr hk => ?_,
      fun r a b c e => ?_, vmL_trans e1 (vmL_trans h4.eq (vmL_trans rfl hu.eq)), fun u' hu' q hq => ?_⟩
    · rw [hu.kreg, setReg_kreg, h4.kreg]; exact k71 q hq
    · rw [hu.kreg, setReg_kreg, h4.kreg]; exact ko1 kr hk
    · rw [hu.gpr, setR_gpr, ite_eq_right e, h4.gpr]; exact g1 r a b c
    · rw [hE' _ (by omega) q hq]; exact hv' u' (List.mem_range.2 hu') q hq

/-! ## A limb's values, from the memory before the lookup -/

theorem ea_rbM (s : State) (o j : Nat) :
    s.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 o)) = s.gpr .rdi + BitVec.ofNat 64 (o + 32 * j) := by
  simp only [State.ea, rbM, at_]
  rw [show ((o : Int) + ((32 * j : Nat) : Int)) = ((o + 32 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]

theorem off_sep (W : Addr) {a d n : Nat} (ha : a < 2 ^ 20) (hd : d < 2 ^ 20) (hn : n ≤ 11) (h : d + 32 * n ≤ a ∨ a < d) :
    ¬ ((W + BitVec.ofNat 64 a) - (W + BitVec.ofNat 64 d)).toNat < 32 * n := by
  have := W.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Memory `m'` is `m` but in the first `n` limbs (32 bytes each) of the slot at `W + d`. -/
def Out (W : Addr) (d n : Nat) (m m' : Mem) : Prop :=
  ∀ x, ¬ (x - (W + BitVec.ofNat 64 d)).toNat < 32 * n → m' x = m x

theorem readW_off {W : Addr} {d n : Nat} {m m' : Mem} (hO : Out W d n m m') {a w : Nat} (hd : d < 2 ^ 20) (hn : n ≤ 11)
    (ha : a + w / 8 ≤ 2 ^ 20) (h : d + 32 * n ≤ a ∨ a + w / 8 ≤ d) :
    m'.readW (W + BitVec.ofNat 64 a) w = m.readW (W + BitVec.ofNat 64 a) w :=
  Mem.readW_congr fun i hi => hO (W + BitVec.ofNat 64 a + BitVec.ofNat 64 i) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact off_sep W (by omega) hd hn (by omega))

theorem scanQ_congr {M M' X : Nat → Nat → BitVec 64} (hM : ∀ t q, q < 4 → M t q = M' t q) (a : Nat → BitVec 64)
    (l : List Nat) {q : Nat} (hq : q < 4) : scanQ M X a l q = scanQ M' X a l q := by
  have e : (fun c t => c ||| (M t q &&& X t q)) = fun c t => c ||| (M' t q &&& X t q) := by
    funext c t; rw [hM t q hq]
  unfold scanQ; rw [e]

theorem redQ_congr {M M' X : Nat → Nat → BitVec 64} (hM : ∀ t q, q < 4 → M t q = M' t q) (a : Nat → BitVec 64)
    (l : List Nat) {q : Nat} (hq : q < 4) : redQ (scanQ M X a l) q = redQ (scanQ M' X a l) q := by
  unfold redQ
  rw [scanQ_congr hM a l hq, scanQ_congr hM a l (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _),
    scanQ_congr hM a l (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _), scanQ_congr hM a l (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _)]

/-- The slot `d` lies apart from the table's slots and from the constants. -/
def SepOk (d : Nat) : Prop :=
  d + 352 ≤ 2 ^ 20 ∧ CS + 352 ≤ d ∧ ∀ t < 8, ((tab.getD t (0, 0)).1 + 352 ≤ d ∨ d + 352 ≤ (tab.getD t (0, 0)).1) ∧
    ((tab.getD t (0, 0)).2 + 352 ≤ d ∨ d + 352 ≤ (tab.getD t (0, 0)).2) ∧ (tab.getD t (0, 0)).1 + 352 ≤ 2 ^ 20 ∧
    (tab.getD t (0, 0)).2 + 352 ≤ 2 ^ 20

/-- Quadword `q` of limb `j` of the slot after the lookup of entry `idx` (negated where `neg`), from the memory `m`
before it. -/
def limbV (m : Mem) (W : Addr) (d idx : Nat) (neg : Bool) (j q : Nat) : BitVec 64 :=
  if q = 2 then m.readW (W + BitVec.ofNat 64 ((tab.getD (idx / 4) (0, 0)).1 + 32 * j + 8 * (idx % 4))) 64
  else if q = 3 then
    (if neg then m.readW (W + BitVec.ofNat 64 (CS + 8 + 32 * j)) 64 -
        m.readW (W + BitVec.ofNat 64 ((tab.getD (idx / 4) (0, 0)).2 + 32 * j + 8 * (idx % 4))) 64
     else m.readW (W + BitVec.ofNat 64 ((tab.getD (idx / 4) (0, 0)).2 + 32 * j + 8 * (idx % 4))) 64)
  else m.readW (W + BitVec.ofNat 64 (d + 32 * j + 8 * q)) 64

theorem bit4 : (4 : BitVec 64).getLsbD 0 = false ∧ (4 : BitVec 64).getLsbD 1 = false ∧ (4 : BitVec 64).getLsbD 2 = true ∧
    (4 : BitVec 64).getLsbD 3 = false := by decide
theorem bit8 : (8 : BitVec 64).getLsbD 0 = false ∧ (8 : BitVec 64).getLsbD 1 = false ∧ (8 : BitVec 64).getLsbD 2 = false ∧
    (8 : BitVec 64).getLsbD 3 = true := by decide

/-- The low four bits of `k4` and `k5`, the lanes the lookup's blends take. -/
def K45 (s : State) : Prop :=
  ∀ q < 4, (s.kreg .k4).getLsbD q = (4 : BitVec 64).getLsbD q ∧ (s.kreg .k5).getLsbD q = (8 : BitVec 64).getLsbD q

theorem K45.of_eq {s t : State} (h : K45 s) (e4 : t.kreg .k4 = s.kreg .k4) (e5 : t.kreg .k5 = s.kreg .k5) : K45 t :=
  fun q hq => by rw [e4, e5]; exact h q hq

theorem limb_val {m : Mem} {W : Addr} {s : State} {d j n idx : Nat} {neg : Bool} {M : Nat → Nat → BitVec 64}
    (hj : n ≤ j) (hj8 : j < 11) (hidx : idx < 32) (hM : ∀ t q, q < 4 → M t q = oneHot idx t q)
    (h45 : K45 s) (h7 : (s.kreg .k7).getLsbD 3 = neg) (hg : s.gpr .rdi = W)
    (hO : Out W d n m s.mem) (hS : SepOk d) {q : Nat} (hq : q < 4) :
    limbQ s ((32 * j : Nat) : Int) d M q = limbV m W d idx neg j q := by
  obtain ⟨hd, hc, ht⟩ := hS
  have hi4 : idx / 4 < 8 := by omega
  have hm4 : idx % 4 < 4 := Nat.mod_lt _ (by decide)
  have rx : tabX s ((32 * j : Nat) : Int) (idx / 4) (idx % 4) =
      m.readW (W + BitVec.ofNat 64 ((tab.getD (idx / 4) (0, 0)).1 + 32 * j + 8 * (idx % 4))) 64 := by
    rw [tabX, ea_rbM, hg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readW_off hO (by omega) (by omega) (by have := (ht _ hi4).2.2.1; omega) (by have := (ht _ hi4).1; omega)
  have rn : tabN s ((32 * j : Nat) : Int) (idx / 4) (idx % 4) =
      m.readW (W + BitVec.ofNat 64 ((tab.getD (idx / 4) (0, 0)).2 + 32 * j + 8 * (idx % 4))) 64 := by
    rw [tabN, ea_rbM, hg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readW_off hO (by omega) (by omega) (by have := (ht _ hi4).2.2.2; omega) (by have := (ht _ hi4).2.1; omega)
  have rb : s.mem.readW (s.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 (CS + 8)))) 64 =
      m.readW (W + BitVec.ofNat 64 (CS + 8 + 32 * j)) 64 := by
    rw [ea_rbM, hg]
    exact readW_off hO (by omega) (by omega) (by unfold CS at hc ⊢; omega) (by unfold CS at hc ⊢; omega)
  have ro : ∀ q < 2, s.mem.readW (s.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 d)) + BitVec.ofNat 64 (8 * q)) 64 =
      m.readW (W + BitVec.ofNat 64 (d + 32 * j + 8 * q)) 64 := fun q hq => by
    rw [ea_rbM, hg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readW_off hO (by omega) (by omega) (by omega) (by omega)
  unfold limbQ limbV
  simp only [(h45 q hq).1, (h45 q hq).2]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · simp only [bit4, bit8, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff, ro 0 (by decide)]
  · simp only [bit4, bit8, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff, ro 1 (by decide)]
  · simp only [bit4, bit8, Bool.false_eq_true, ↓reduceIte]
    rw [redQ_congr hM _ _ (by decide), pick _ hidx (.inl rfl), rx]
  · simp only [bit8, ↓reduceIte, Nat.reduceEqDiff, h7]
    rw [redQ_congr hM _ _ (by decide), pick _ hidx (.inr rfl), rn, rb]

/-! ## The eleven limbs -/

theorem ea_of_gpr {s t : State} (h : t.gpr = s.gpr) (m : MemOp) : t.ea m = s.ea m := by
  unfold State.ea; rw [h]

theorem out_step {W x : Addr} {d n : Nat} (hd : d + 352 ≤ 2 ^ 20) (hn : n < 11)
    (h : ¬ (x - (W + BitVec.ofNat 64 d)).toNat < 32 * (n + 1)) :
    ¬ (x - (W + BitVec.ofNat 64 (d + 32 * n))).toNat < 32 ∧ ¬ (x - (W + BitVec.ofNat 64 d)).toNat < 32 * n := by
  have := W.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

theorem readW_self256 (m : Mem) (a : Addr) (v : BitVec 256) {q : Nat} (hq : q < 4) :
    (m.writeW a v).readW (a + BitVec.ofNat 64 (8 * q)) 64 = qword256 v q := by
  rw [← qword256_readW _ _ hq]
  exact congrArg (qword256 · q) (Mem.readW_writeW_self m a 32 v (by decide))

theorem readW_other {m : Mem} {W : Addr} {a b : Nat} (v : BitVec 256) (ha : a + 8 ≤ 2 ^ 20) (hb : b + 32 ≤ 2 ^ 20)
    (h : b + 32 ≤ a ∨ a + 8 ≤ b) :
    (m.writeW (W + BitVec.ofNat 64 b) v).readW (W + BitVec.ofNat 64 a) 64 = m.readW (W + BitVec.ofNat 64 a) 64 :=
  Mem.readW_congr fun i hi => by
    show Mem.write m _ 32 _ _ = _
    refine Mem.write_apply ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact off_sep (n := 1) W (by omega) (by omega) (by decide) (by omega)

/-- After `n` limbs of the lookup of entry `idx`. -/
def LInv (s₀ : State) (d idx : Nat) (neg : Bool) (n : Nat) (t : State) : Prop :=
  t.gpr = s₀.gpr ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr ∧ t.kreg = s₀.kreg ∧ t.syms = s₀.syms ∧ vmL s₀ t = t ∧
    (∀ u < 8, ∀ q < 4, qv t (vreg (21 + u)) q = oneHot idx u q) ∧ Out (s₀.gpr .rdi) d n s₀.mem t.mem ∧
    ∀ j < n, ∀ q < 4, t.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (d + 32 * j + 8 * q)) 64 =
      limbV s₀.mem (s₀.gpr .rdi) d idx neg j q

/-- The places a limb reads and writes are in the regions. -/
def LimbRd (s₀ : State) (d : Nat) : Prop :=
  ∀ j < 11, TabRd s₀ ((32 * j : Nat) : Int) ∧
    InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 (CS + 8)))) 8 ∧
    InRegions (s₀.rd ++ s₀.wr) (s₀.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 d))) 32 ∧
    InRegions s₀.wr (s₀.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 d))) 32

theorem limbs_ok {s₀ : State} {d idx : Nat} {neg : Bool} (hidx : idx < 32) (hS : SepOk d) (h45 : K45 s₀)
    (h7 : (s₀.kreg .k7).getLsbD 3 = neg) (hR : LimbRd s₀ d) :
    ∀ m n, n + m = 11 → ∀ t, LInv s₀ d idx neg n t →
      WP isa (.block (unrollFromN 11 (selLimb d) n)) t (LInv s₀ d idx neg 11)
  | 0, n, h, t, ht => by
    obtain rfl : n = 11 := by omega
    rw [unrollFromN_self]; exact WP.block_nil ht
  | m + 1, n, h, t, ht => by
    obtain ⟨tg, td, tw, tk, ty, te, tm, tO, tv⟩ := ht
    have hn : n < 11 := by omega
    obtain ⟨hT, hB, hDr, hDw⟩ := hR n hn
    rw [unrollFromN_succ 11 _ hn, ← List.append_nil (List.map _ (selLimb d)), List.append_assoc, List.nil_append]
    have hd := hS.1
    refine limb_ok (M := fun u q => if u < 8 then qv t (vreg (21 + u)) q else oneHot idx u q)
      (E := fun n k => qv t (vreg n) k)
      (fun u hu => by rw [ea_of_gpr tg, ea_of_gpr tg, td, tw]; exact hT u hu) (ra_self t)
      (fun u hu => funext fun q => by simp only [hu, ↓reduceIte])
      (by rw [ea_of_gpr tg, td, tw]; exact hB) (by rw [ea_of_gpr tg, td, tw]; exact hDr)
      (by rw [ea_of_gpr tg, tw]; exact hDw) fun t' g' d' w' k' y' e' ⟨E', rE, fE⟩ ⟨v, mv, hv⟩ =>
      limbs_ok hidx hS h45 h7 hR m (n + 1) (by omega) t' ⟨g'.trans tg, d'.trans td, w'.trans tw, k'.trans tk,
        y'.trans ty, vmL_trans te e', fun u hu q hq => ?_, fun x hx => ?_, fun j hj q hq => ?_⟩
    · rw [rE _ (by omega) q hq, fE _ (by omega) (by omega) (by omega) (by omega)]; exact tm u hu q hq
    · obtain ⟨o1, o2⟩ := out_step hd hn hx
      rw [mv, ea_rbM, tg]
      show Mem.write _ _ 32 _ _ = _
      rw [Mem.write_apply o1]; exact tO x o2
    · rw [mv, ea_rbM, tg]
      by_cases e : j < n
      · rw [readW_other _ (by omega) (by omega) (by omega)]; exact tv j e q hq
      · obtain rfl : j = n := by omega
        rw [BitVec.ofNat_add (d + 32 * j) (8 * q), ← BitVec.add_assoc, readW_self256 _ _ _ hq, hv q hq]
        exact limb_val (Nat.le_refl _) hn hidx (fun u q' hq' => by
            by_cases hu : u < 8
            · simp only [hu, ↓reduceIte]; exact tm u hu q' hq'
            · simp only [hu, ↓reduceIte])
          (h45.of_eq (by rw [tk]) (by rw [tk])) (by rw [tk]; exact h7) (by rw [tg]) tO hS hq

/-! ## The lookup -/

theorem ea_rbM_congr {s t : State} (h : t.gpr .rdi = s.gpr .rdi) (δ : Int) (r : Reg) (o : Nat) :
    t.ea (rbM δ (at_ r o)) = s.ea (rbM δ (at_ r o)) := by
  simp only [State.ea, rbM, at_, h]

theorem limbRd_congr {s t : State} {d : Nat} (h : t.gpr .rdi = s.gpr .rdi) (hd : t.rd = s.rd) (hw : t.wr = s.wr)
    (hR : LimbRd s d) : LimbRd t d := fun j hj => by
  obtain ⟨hT, hB, hDr, hDw⟩ := hR j hj
  refine ⟨fun u hu => ?_, ?_, ?_, ?_⟩ <;> simp only [ea_rbM_congr h, hd, hw]
  · exact hT u hu
  · exact hB
  · exact hDr
  · exact hDw

theorem selLimb_safe (d : Nat) : (selLimb d).all (safeI .r11) = true := by
  simp [selLimb, selTerm, selRed, safeI, at_]

/-- The lookup of the entry of the digit `v` (at `MK + rcx`) into lanes 2 and 3 of the slot `d`. -/
theorem lookup_ok {s : State} {v d : Nat} (hv64 : v < 64) (hrd : InRegions (s.rd ++ s.wr) (s.ea dgM) 1)
    (hv : s.mem (s.ea dgM) = BitVec.ofNat 8 v) (hSel : SelOk s) (h45 : K45 s)
    (hS : SepOk d) (hR : LimbRd s d) :
    WP isa (.seq (.block (selMasks ++ ([.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)] : List Instr))) (limbLoop (selLimb d))) s
      fun u => u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms ∧ (∀ kr, kr ≠ .k7 → u.kreg kr = s.kreg kr) ∧
        (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r9 → r ≠ .r11 → u.gpr r = s.gpr r) ∧ vmL s u = u ∧
        Out (s.gpr .rdi) d 11 s.mem u.mem ∧ ∀ j < 11, ∀ q < 4,
          u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (d + 32 * j + 8 * q)) 64 =
            limbV s.mem (s.gpr .rdi) d (v % 32) (decide (v < 32)) j q := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (masks_ok hv64 hrd hv hSel) fun t1 ⟨m1, d1, w1, y1, k71, ko1, g1, e1, q1⟩ => ?_
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2
    ⟨(t1.setReg .r11 (t1.ea (at_ .rdi 0))).setReg .rcx (BitVec.ofNat 64 11), rfl, WP.block_nil ?_⟩⟩
  have gr : ∀ r, r ≠ .r11 → r ≠ .rcx → ((t1.setReg .r11 (t1.ea (at_ .rdi 0))).setReg .rcx (BitVec.ofNat 64 11)).gpr r =
      t1.gpr r := fun r a b => by simp only [setR_gpr, a, b, ↓reduceIte]
  have gdi := gr .rdi (by decide) (by decide)
  have k1 : ∀ kr, ((t1.setReg .r11 (t1.ea (at_ .rdi 0))).setReg .rcx (BitVec.ofNat 64 11)).kreg kr = t1.kreg kr :=
    fun kr => by simp only [setReg_kreg]
  have hdi : t1.gpr .rdi = s.gpr .rdi := g1 _ (by decide) (by decide) (by decide) (by decide)
  refine WP.mono (limbLoopN_ok (N := 11) (by decide) (by decide) (selLimb_safe d) ?_ ?_ (unrollN_eq 11 (selLimb d) ▸ limbs_ok (neg := decide (v < 32)) (Nat.mod_lt _ (by decide)) hS
    (h45.of_eq (by rw [k1, ko1 _ (by decide)]) (by rw [k1, ko1 _ (by decide)])) (by rw [k1]; exact k71 3 (by decide))
    (limbRd_congr (by rw [gdi, hdi]) (by rw [setR_rd, setR_rd, d1]) (by rw [setR_wr, setR_wr, w1]) hR)
    11 0 rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun u hu q hq => by rw [qv_setReg, qv_setReg]; exact q1 u hu q hq,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)) ?_
  · simp only [setR_gpr, ↓reduceIte, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rdi ≠ Reg.rcx by decide,
      show Reg.rdi ≠ Reg.r11 by decide, State.ea, at_]
    exact BitVec.add_zero _
  · simp only [setR_gpr, ↓reduceIte]
  · rintro u ⟨t, ⟨tg, td, tw, tk, ty, te, -, tO, tv⟩, ⟨-, g, c, z, sg, o, rfl, -, -, gg⟩⟩
    rw [gdi, hdi] at tO tv
    have mm : ((t1.setReg .r11 (t1.ea (at_ .rdi 0))).setReg .rcx (BitVec.ofNat 64 11)).mem = s.mem := by
      rw [setR_mem, setR_mem, m1]
    rw [mm] at tO tv
    refine ⟨by rw [← d1]; exact td, by rw [← w1]; exact tw, by rw [← y1]; exact ty, fun kr hk => ?_, fun r a b c' e f => ?_,
      vmL_trans e1 (vmL_trans rfl (vmL_trans te rfl)), tO, tv⟩
    · show t.kreg kr = _
      rw [tk, k1, ko1 kr hk]
    · show g r = _
      rw [gg r f b, gr r f b]; exact g1 r a b c' e

end Limb

end VG.Proof.Fe48.X86_64.P521C6
