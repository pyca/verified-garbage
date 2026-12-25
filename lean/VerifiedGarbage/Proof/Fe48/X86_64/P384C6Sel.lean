module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb's lookup, one limb

The registers' quadwords after each `EVEX.256` instruction of the lookup (`qv_*`), and what a limb of the lookup
(`P384C6.selLimb`) leaves: the chosen entry's `x` and `n` (or `B8 - n`) in lanes 2 and 3 of its slot.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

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

theorem qv_and (hk : k < 4) :
    qv ((EOp.bin .vpandq d a b).exec s) r k = if r = d then qv s a k &&& qv s b k else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_qw _ _ (fun x y i _ => qword_and x y i) _ _ hk
  · rfl

theorem qv_or (hk : k < 4) :
    qv ((EOp.bin .vporq d a b).exec s) r k = if r = d then qv s a k ||| qv s b k else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_qw _ _ (fun x y i _ => qword_or x y i) _ _ hk
  · rfl

theorem qv_xor0 (hk : k < 4) : qv ((EOp.bin .vpxorq d a a).exec s) r k = if r = d then 0 else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact (qword256_qw _ (fun x y => x ^^^ y) (fun x y i _ => VG.Proof.X25519.X86_64.Ifma.qword_xor x y i) _ _
      hk).trans BitVec.xor_self
  · rfl

theorem qv_sub (hk : k < 4) :
    qv ((EOp.bin .vpsubq d a b).exec s) r k = if r = d then qv s a k - qv s b k else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_qw _ _ (fun x y i hi => VG.Proof.X25519.X86_64.Ifma.qword_psubq x y hi) _ _ hk
  · rfl

theorem qv_tern (hk : k < 4) :
    qv ((EOp.vpternlogq d a b 248).exec s) r k = if r = d then qv s d k ||| (qv s a k &&& qv s b k) else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_ternF8 _ _ _ hk
  · rfl

theorem qv_perm (o : BitVec 8) (hk : k < 4) :
    qv ((EOp.vpermq d a o).exec s) r k = if r = d then qv s a (sel4 o.toNat k) else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_perm _ _ hk
  · rfl

theorem qv_sra (hk : k < 4) :
    qv ((EOp.vpsraq d a 63).exec s) r k = if r = d then (qv s a k).sshiftRight 63 else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_qw _ (fun x _ => x.sshiftRight 63)
      (fun x _ i hi => VG.Proof.P256.X86_64.Ifma.qword_sraq x (by decide) hi) _ _ hk
  · rfl

theorem qv_bcast (hk : k < 4) :
    qv ((EOp.vpbroadcastq d a).exec s) r k = if r = d then qv s a 0 else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_bcast _ hk
  · rfl

theorem qv_movq (g : Reg) (hk : k < 4) :
    qv ((EOp.vmovq d g).exec s) r k = if r = d then (if k = 0 then s.gpr g else 0) else qv s r k := by
  simp only [EOp.exec, qv_setVy]
  split
  · exact qword256_low _ hk
  · rfl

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

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s t u : State} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.kreg.trans h.kreg⟩

theorem same_setVy (s : State) (d : VReg) (v : BitVec 256) : Same s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem same_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : Same s (s.setVz d a b c e) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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

end Ops

end VG.Proof.Fe48.X86_64.P384C6
