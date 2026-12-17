module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
public import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
public import VerifiedGarbage.Impl.Weave
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The comb's tables (AArch64)

What the multiples of the generator on P-384 and P-521 have in common: products with a table's entries selected meanwhile, and digits.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

variable {b : Addr}

theorem _root_.VG.Proof.Fe58.AArch64.T.env' {c : Prog isa} {m : M} {Q : M → Prop} (h : T b c m Q) : T b c m fun m' => Q m' ∧ m'.e = m.e :=
  T.env (T.mono h fun _ q e => ⟨q, e⟩)

/-! ## A product and loads from the table, woven -/

/-- A scalar instruction that stores only into the area, at `x0` or where the result goes, and writes neither those
nor the table's base `xt`. -/
def scal1 (xt op : Reg) (i : Instr) : Bool :=
  scalOk .x0 xt 4096 i && scalOk .x0 op 4096 i || scalOk op xt 1024 i && scalOk op .x0 1024 i

/-- The table's next `T` bytes, at `xt`, are apart from where the product's instructions store. -/
structure Ap (xt op : Reg) (T : Nat) (s : State) : Prop where
  x0 : TabApart .x0 xt 4096 T s
  op : TabApart op xt 1024 T s

/-- A pair of loads or stores as two. -/
def two : Instr → Option (Instr × Instr)
  | .ldp t t' n o => if t ≠ t' ∧ t ≠ n ∧ o % 8 = 0 ∧ o ≤ 504 then some (.ldr .x t n o, .ldr .x t' n (o + 8)) else none
  | .stp t t' n o => if o % 8 = 0 ∧ o ≤ 504 then some (.str .x t n o, .str .x t' n (o + 8)) else none
  | _ => none

theorem addr_x (s : State) (n : Reg) {o : Nat} (h : o % 8 = 0) (h' : o < 8 * 4096) : addr s Size.x.bytes n o = some (s.gpr n + BitVec.ofNat 64 o) :=
  ite_eq_left ⟨h, h'⟩

theorem two_ok {i x y : Instr} (h : two i = some (x, y)) (s : State) : exec i s = (exec x s).bind (exec y) := by
  unfold two at h
  split at h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      have e2 (x : BitVec 64) : (s.write .x t x).gpr n + BitVec.ofNat 64 (o + 8) = s.gpr n + BitVec.ofNat 64 o + 8 := by
        rw [show (s.write .x t x).gpr n = s.gpr n from ite_eq_right fun e => c.2.1 e.symm, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      refine (ite_eq_left ⟨c.1, c.2.2⟩).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.2.2.1 (by omega)]
      show (s.load (s.gpr n + BitVec.ofNat 64 o) 8).bind _ = ((s.load (s.gpr n + BitVec.ofNat 64 o) 8).map _).bind _
      cases s.load (s.gpr n + BitVec.ofNat 64 o) 8 with
      | none => rfl
      | some v =>
        show _ = (addr _ Size.x.bytes n (o + 8)).bind _
        rw [addr_x _ n (by omega) (by omega)]
        show _ = ((s.write .x t v).load ((s.write .x t v).gpr n + BitVec.ofNat 64 (o + 8)) 8).map _
        rw [e2]
        rfl
    · cases h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      refine (ite_eq_left c).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.1 (by omega)]
      show _ = (s.store (s.gpr n + BitVec.ofNat 64 o) 8 _).bind _
      refine Option.bind_congr fun u hu => ?_
      have k : u.gpr = s.gpr := by
        unfold State.store at hu
        split at hu
        · cases hu; rfl
        · cases hu
      show _ = (addr u Size.x.bytes n (o + 8)).bind _
      rw [addr_x u n (by omega) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
      show _ = u.store _ 8 ((u.gpr t').setWidth 64)
      rw [k]
      rfl
    · cases h
  · cases h

/-- The product's instructions: no vector registers, and stores only into the area. -/
def scal (xt op : Reg) (i : Instr) : Bool := match two i with
  | some (x, y) => scal1 xt op x && scal1 xt op y
  | none => scal1 xt op i

section
variable {xt op : Reg} {T : Nat}

theorem scal1_keeps {i : Instr} (h : scal1 xt op i = true) {s s' : State} (e : exec i s = some s') (a : Ap xt op T s) : Ap xt op T s' := by
  have k : s'.gpr .x0 = s.gpr .x0 ∧ s'.gpr op = s.gpr op ∧ s'.gpr xt = s.gpr xt := by
    simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨(Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxt⟩
    · exact ⟨(Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps p e).hxt⟩
  exact ⟨fun o ho t ht => by rw [k.1, k.2.2]; exact a.x0 o ho t ht, fun o ho t ht => by rw [k.2.1, k.2.2]; exact a.op o ho t ht⟩

theorem scal_keeps {i : Instr} (h : scal xt op i = true) {s s' : State} (e : exec i s = some s') (a : Ap xt op T s) : Ap xt op T s' := by
  unfold scal at h
  split at h
  · rename_i x y t
    rw [two_ok t] at e
    cases k : exec x s with
    | none => rw [k] at e; cases e
    | some u => rw [k] at e; exact scal1_keeps (Bool.and_eq_true_iff.mp h).2 e (scal1_keeps (Bool.and_eq_true_iff.mp h).1 k a)
  · exact scal1_keeps h e a

theorem vec_keeps {i : Instr} (h : vecOk xt T i = true) {s s' : State} (e : exec i s = some s') (a : Ap xt op T s) : Ap xt op T s' :=
  ⟨Interleave.vec_preserves h s s' a.x0 e, Interleave.vec_preserves h s s' a.op e⟩

theorem comm1 {x y : Instr} (hx : scal1 xt op x = true) (hy : vecOk xt T y = true) : VG.Interleave.CommuteOn isa (Ap xt op T) x y := fun s a => by
  simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at hx
  rcases hx with ⟨p, -⟩ | ⟨p, -⟩
  · exact Interleave.comm_tab p hy s a.x0
  · exact Interleave.comm_tab p hy s a.op

theorem comm {x y : Instr} (hx : scal xt op x = true) (hy : vecOk xt T y = true) : VG.Interleave.CommuteOn isa (Ap xt op T) x y := fun s a => by
  unfold scal at hx
  split at hx
  · rename_i x1 x2 t
    have h1 : (exec x1 s).bind (exec y) = (exec y s).bind (exec x1) := comm1 (Bool.and_eq_true_iff.mp hx).1 hy s a
    show (exec x s).bind (exec y) = (exec y s).bind (exec x)
    rw [two_ok t, show exec x = fun u => (exec x1 u).bind (exec x2) from funext (two_ok t)]
    refine Eq.trans ?_ ((congrArg (·.bind (exec x2)) h1).trans (Option.bind_assoc ..))
    cases k : exec x1 s with
    | none => rfl
    | some u => exact comm1 (Bool.and_eq_true_iff.mp hx).2 hy u (scal1_keeps (Bool.and_eq_true_iff.mp hx).1 k a)
  · exact comm1 hx hy s a

/-- A product woven with loads from the table runs as the loads and then the product. -/
theorem weave_ok {x y : List Instr} (hx : x.all (scal xt op) = true) (hy : y.all (vecOk xt T) = true) {s : State} (a : Ap xt op T s) {Q : State → Prop}
    (h : WP isa (.block (y ++ x)) s Q) : WP isa (.block (Impl.Weave.weave x y)) s Q :=
  VG.Interleave.WP.merge (Interleave.merge_swap (VG.Interleave.weave_merge x y))
    ⟨fun y h _ _ a e => vec_keeps (List.all_eq_true.mp hy y h) e a, fun x h _ _ a e => scal_keeps (List.all_eq_true.mp hx x h) e a,
      fun y hy' x hx' s a => (comm (List.all_eq_true.mp hx x hx') (List.all_eq_true.mp hy y hy') s a).symm⟩ a h

end

/-! ## A product woven with loads from a table whose base moves -/

/-- The vector side of a weave whose base `xt` moves, `xt` at byte `u` of the table's `T`: AdvSIMD operations reading
no general register, 16-byte loads at `xt` within the table, and `xt` moved on. -/
def vecM (xt : Reg) (T : Nat) : Nat → List Instr → Bool
  | _, [] => true
  | u, .ldrq _ n off :: r => n == xt && decide (u + off + 16 ≤ T) && vecM xt T u r
  | u, .addImm .x d n k :: r => d == xt && n == xt && decide (k < 4096) && vecM xt T (u + k) r
  | u, .vop op :: r => vecOk xt 0 (.vop op) && vecM xt T u r
  | _, _ :: _ => false

/-- `xt` moved on, as a footprint. -/
def mvFp (xt : Reg) : Interleave.Fp := Interleave.regFp (Interleave.gbit xt) (Interleave.gbit xt)

/-- A product's instruction (`scal1`) that neither reads nor writes `xt`. -/
def scalM (xt op : Reg) (i : Instr) : Bool :=
  scal1 xt op i && ((Interleave.fp .x0 i).any fun F => F.indep .x0 (mvFp xt)) ||
    scal1 xt op i && ((Interleave.fp op i).any fun F => F.indep op (mvFp xt))

/-- The table's `T` bytes at `τ` are apart from the area's 4096 bytes and from the 1024 at `op`, and `xt` is at a
byte `u` of the table from which the rest `r` of the vector side checks. -/
structure ApM (xt op : Reg) (τ : Addr) (T : Nat) (r : List Instr) (s : State) : Prop where
  x0 : ∀ o < 4096, ∀ o' < T, s.gpr .x0 + BitVec.ofNat 64 o ≠ τ + BitVec.ofNat 64 o'
  op : ∀ o < 1024, ∀ o' < T, s.gpr op + BitVec.ofNat 64 o ≠ τ + BitVec.ofNat 64 o'
  u : ∃ u, s.gpr xt = τ + BitVec.ofNat 64 u ∧ vecM xt T u r = true

theorem mergeExpand {c a b : List Instr} (h : VG.Interleave.Merge c a b) :
    VG.Interleave.Merge (c.flatMap expand) (a.flatMap expand) (b.flatMap expand) := by
  induction h with
  | nil => exact .nil
  | @left x c a b _ ih =>
    simp only [List.flatMap_cons]
    induction expand x with
    | nil => exact ih
    | cons z l ihl => exact .left ihl
  | @right y c a b _ ih =>
    simp only [List.flatMap_cons]
    induction expand y with
    | nil => exact ih
    | cons z l ihl => exact .right ihl

/-- A block runs as it does with its pairs split. -/
theorem WP.expand {is : List Instr} {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    WP isa (.block (is.flatMap expand)) s Q := by
  obtain ⟨s', h', hq⟩ := runBlock_of_WP h
  exact WP.of_runBlock ⟨s', (runBlock_expand is s).trans h', hq⟩

section
variable {xt op : Reg} {τ : Addr} {T : Nat}

/-- Where `xt` is, the table's rest is apart. -/
theorem ApM.ap {r : List Instr} {s : State} (h : ApM xt op τ T r s) {u : Nat} (hu : s.gpr xt = τ + BitVec.ofNat 64 u) :
    Ap xt op (T - u) s := by
  have k : ∀ o' < T - u, s.gpr xt + BitVec.ofNat 64 o' = τ + BitVec.ofNat 64 (u + o') := fun o' _ => by
    rw [hu, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨fun o ho o' ho' => by rw [k o' ho']; exact h.x0 o ho _ (by omega),
    fun o ho o' ho' => by rw [k o' ho']; exact h.op o ho _ (by omega)⟩

theorem vecM_vec {u : Nat} {y : Instr} {r : List Instr} (h : vecM xt T u (y :: r) = true) :
    (vecOk xt (T - u) y = true ∧ vecM xt T u r = true) ∨
      ∃ k, y = .addImm .x xt xt k ∧ k < 4096 ∧ vecM xt T (u + k) r = true := by
  cases y
  case ldrq t n off =>
    simp only [vecM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hT⟩, hr⟩ := h
    exact .inl ⟨by simp only [vecOk, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; omega, hr⟩
  case addImm sz d n k =>
    cases sz
    · simp only [vecM, Bool.false_eq_true] at h
    · simp only [vecM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
      exact .inr ⟨k, rfl, hk, hr⟩
  case vop o =>
    simp only [vecM, Bool.and_eq_true] at h
    exact .inl ⟨by simpa only [vecOk] using h.1, h.2⟩
  all_goals simp only [vecM, Bool.false_eq_true] at h

theorem scalM_keeps {i : Instr} (h : scalM xt op i = true) {s s' : State} (e : exec i s = some s') :
    s'.gpr .x0 = s.gpr .x0 ∧ s'.gpr op = s.gpr op ∧ s'.gpr xt = s.gpr xt := by
  have h1 : scal1 xt op i = true := by
    simp only [scalM, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨p, -⟩ | ⟨p, -⟩ <;> exact p
  simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
  · exact ⟨(Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxt⟩
  · exact ⟨(Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps p e).hxt⟩

theorem scalM_mv {i : Instr} (h : scalM xt op i = true) (k : Nat) :
    VG.Interleave.CommuteOn isa (fun _ => True) (.addImm .x xt xt k) i := fun s _ => by
  simp only [scalM, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at h
  rcases h with ⟨-, F, hF, hI⟩ | ⟨-, F, hF, hI⟩
  · exact (exec_comm hF (xb := .x0) (j := .addImm .x xt xt k) rfl (Indep.of hI) s).symm
  · exact (exec_comm hF (xb := op) (j := .addImm .x xt xt k) rfl (Indep.of hI) s).symm

/-- A product woven with the loads from a table, `xt` moving among them: it runs as the loads and then the product.
-/
theorem weave_okM (h0 : Reg.x0 ≠ xt) (hop : op ≠ xt) {x y : List Instr} (hx : (x.flatMap expand).all (scalM xt op) = true)
    {s : State} (a : ApM xt op τ T (y.flatMap expand) s) {Q : State → Prop} (h : WP isa (.block (y ++ x)) s Q) :
    WP isa (.block (Impl.Weave.weave x y)) s Q := by
  have hm : VG.Interleave.Merge ((Impl.Weave.weave x y).flatMap expand) (y.flatMap expand) (x.flatMap expand) :=
    Interleave.merge_swap (mergeExpand (VG.Interleave.weave_merge x y))
  refine WP.of_expand (VG.Interleave.WP.mergeL hm ⟨?_, ?_, ?_⟩ a ?_)
  · intro z r s s' hs he
    change exec z s = some s' at he
    obtain ⟨u, hu, hr⟩ := hs.u
    rcases vecM_vec hr with ⟨hv, hr'⟩ | ⟨k, rfl, hk, hr'⟩
    · have g : s'.gpr = s.gpr := by
        rw [exec_vres hv] at he
        cases ev : vres s z with
        | none => rw [ev] at he; cases he
        | some p => rw [ev] at he; cases he; rfl
      exact ⟨fun o ho o' ho' => by rw [g]; exact hs.x0 o ho o' ho', fun o ho o' ho' => by rw [g]; exact hs.op o ho o' ho',
        ⟨u, by rw [g]; exact hu, hr'⟩⟩
    · have he' : exec (.addImm .x xt xt k) s = some (s.write .x xt (s.read .x xt + BitVec.ofNat 64 k)) :=
        ite_eq_left hk
      rw [he'] at he
      cases he
      have g : ∀ r, r ≠ xt → (s.write .x xt (s.read .x xt + BitVec.ofNat 64 k)).gpr r = s.gpr r :=
        fun r hr => RegUpd.gpr_write_of_ne s .x _ hr
      refine ⟨fun o ho o' ho' => by rw [g _ h0]; exact hs.x0 o ho o' ho',
        fun o ho o' ho' => by rw [g _ hop]; exact hs.op o ho o' ho', ⟨u + k, ?_, hr'⟩⟩
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
      show s.gpr xt + BitVec.ofNat 64 k = _
      rw [hu, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro z hz r s s' hs he
    change exec z s = some s' at he
    obtain ⟨k0, kp, k30⟩ := scalM_keeps (List.all_eq_true.mp hx z hz) he
    obtain ⟨u, hu, hr⟩ := hs.u
    exact ⟨fun o ho o' ho' => by rw [k0]; exact hs.x0 o ho o' ho', fun o ho o' ho' => by rw [kp]; exact hs.op o ho o' ho',
      ⟨u, by rw [k30]; exact hu, hr⟩⟩
  · intro z hz w r s hs
    have hz' := List.all_eq_true.mp hx z hz
    obtain ⟨u, hu, hr⟩ := hs.u
    rcases vecM_vec hr with ⟨hv, -⟩ | ⟨k, rfl, -, -⟩
    · have h1 : scal1 xt op z = true := by
        simp only [scalM, Bool.or_eq_true, Bool.and_eq_true] at hz'
        rcases hz' with ⟨p, -⟩ | ⟨p, -⟩ <;> exact p
      exact (comm1 h1 hv s (hs.ap hu)).symm
    · exact scalM_mv hz' k s trivial
  · rw [← List.flatMap_append]
    exact WP.expand h

end

/-! ## Entries of a table -/

/-- A table of `N` bytes at `τ`, outside the area, which can be read. -/
structure Tn (N : Nat) (b : Addr) (E : Env) (τ : Addr) : Prop where
  rd : ∀ o, o + 16 ≤ N → InRegions E.rg (τ + BitVec.ofNat 64 o) 16
  ap : ∀ o < N, 4096 ≤ ofs b (τ + BitVec.ofNat 64 o)

theorem ldq_ok {m : M} {τ : Addr} {N : Nat} (H : Tn N b m.e τ) {n : Reg} {u o : Nat} (hn : m.g n = τ + BitVec.ofNat 64 u) (h : u + o + 16 ≤ N) (ho : o % 16 = 0 ∧ o < 65536) (t : VReg) :
    ex b (.ldrq t n o) m = some (m.setV t (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16)) := by
  have e : m.g n + BitVec.ofNat 64 o = τ + BitVec.ofNat 64 (u + o) := by rw [hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx : m.ix b n o = none := by
    refine ite_eq_right fun c => ?_
    have k := H.ap (u + o) (by omega)
    rw [← e] at k
    have k' : 4096 ≤ (m.g n + BitVec.ofNat 64 o - b).toNat := k
    have e' : m.g n + BitVec.ofNat 64 o - b = (m.g n - b) + BitVec.ofNat 64 o := by grind
    rw [e', BitVec.toNat_add, BitVec.toNat_ofNat] at k'
    have c2 : (m.g n - b).toNat + o < 4096 := c.2.2
    omega_using [c2, k']
  have ht : m.tab b (τ + BitVec.ofNat 64 (u + o)) = some (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16) :=
    ite_eq_left ⟨H.rd _ h, fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact H.ap _ (by omega)⟩
  simp only [ex, ho.1, ite_true, hx, e, ht, ho.2, Option.map_some]

/-- A load of a pair of vectors, as the two loads. -/
theorem _root_.VG.Proof.Fe58.AArch64.T.ldpq {t t' : VReg} {n : Reg} {o : Nat} {is : List Instr} {m : M} {Q : M → Prop} (h : t ≠ t' ∧ o % 16 = 0 ∧ o ≤ 1008)
    (k : T b (.block (.ldrq t n o :: .ldrq t' n (o + 16) :: is)) m Q) : T b (.block (.ldpq t t' n o :: is)) m Q := fun s hs hm => by
  obtain ⟨s1, e1, w1⟩ := WP.block_cons_iff.mp (k s hs hm)
  obtain ⟨s2, e2, w2⟩ := WP.block_cons_iff.mp w1
  refine WP.block_cons_iff.mpr ⟨s2, ?_, w2⟩
  show exec (.ldpq t t' n o) s = some s2
  rw [← exec_ldpq_two h s]
  change exec (.ldrq t n o) s = some s1 at e1
  rw [e1]
  exact e2

/-! ## Vectors -/

/-- What changes only vector registers. -/
structure Vs (vs : List VReg) (m m' : M) : Prop where
  g : m'.g = m.g
  w : m'.w = m.w
  e : m'.e = m.e
  v : ∀ r, r ∉ vs → m'.v r = m.v r

theorem Vs.trans {vs : List VReg} {m m' m'' : M} (h : Vs vs m m') (k : Vs vs m' m'') : Vs vs m m'' :=
  ⟨k.g.trans h.g, k.w.trans h.w, k.e.trans h.e, fun r hr => (k.v r hr).trans (h.v r hr)⟩

theorem Vs.set {vs : List VReg} {m m' : M} (h : Vs vs m m') {d : VReg} (hd : d ∈ vs) (x : BitVec 128) : Vs vs m (m'.setV d x) :=
  ⟨h.g, h.w, h.e, fun r hr => (M.vn _ _ fun e => hr (by rw [e]; exact hd)).trans (h.v r hr)⟩

/-- The lanes of `v29`, with one written. -/
theorem ln29 (x : BitVec 128) (y : BitVec 64) {i j : Nat} (hi : i < 2) (hj : j < 2) : (setLane x 64 i y).extractLsb' (64 * j) 64 = if i = j then y else x.extractLsb' (64 * j) 64 := by
  exact extract_setLane64 x y hi hj

theorem bif_mask (d n : BitVec 128) (c : Prop) [Decidable c] : VSelOp.bif.eval d n (if c then BitVec.allOnes 128 else 0) = if c then d else n := by
  by_cases h : c
  · simp [VSelOp.eval, h]
  · simp only [VSelOp.eval, h, ite_false]
    rw [show ~~~(0 : BitVec 128) = BitVec.allOnes 128 from rfl, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ## Digits -/

/-- A digit's magnitude. -/
def mag (d : Nat) : Nat := if 128 ≤ d then (256 - d) / 2 else (d + 1) / 2

theorem mag_bv : ∀ d < 256, ((((BitVec.ofNat 64 d ^^^ (0#64 - BitVec.ofNat 64 d >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = BitVec.ofNat 64 (mag d) - 1 := by decide +kernel

theorem mag_le {d : Nat} (hd : d < 256) : mag d ≤ 64 := by unfold mag; split <;> omega

/-- The bits from digit `j` on. -/
abbrev dS (S j : Nat) : Nat := S / 2 ^ (7 * j)

theorem dS_next (S j : Nat) : dS S j / 128 = dS S (j + 1) := by
  rw [dS, dS, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add]

theorem mag_b (k j : Nat) : mag (dS (2 * k) j % 256) = bmag 7 k j := (dbits_mag k j).symm

end VG.Proof.Fe58.AArch64.Comb
