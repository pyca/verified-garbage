module

public import VerifiedGarbage.Impl.X25519.Arm.Ladder
public import VerifiedGarbage.Proof.X25519.Arm.Invert
public import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.X25519.Ladder
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.X25519.Arm.Field

-- separate module: the ladder's and the inversion's loops, which build in parallel with the proofs of
-- the setup (`Proof/X25519/Arm/Setup.lean`)

/-!
# X25519 on 32-bit ARM: the ladder and the inversion

The field operations are calls of the functions of
`Impl/Ed25519/Arm/MulFn.lean` (`callS`), and so updates of the elements `v`
of the slots (`op_ok`, `ops_ok`). One iteration of the ladder (`step_ok`)
takes the elements `x1, x2, z2, x3, z3, a24` from the state after the bits
`254` down to `n` (`ladderAfter k x1 n`) to the state after `n - 1`, with the
swap in `SWAP` and the counter in `r10`; the loop (`ladder_ok`) runs it for
the bits 254 down to 0, and the last swap is by a bit that is 0.

`invert` computes `z^(p-2)` into `R` for the element `z` at `Z2` by
square-and-multiply over the bits of `p - 2` from 254 down to 0 (`invert_ok`):
after the bits down to `n`, `R` holds `z^((p - 2) >> n)`.
-/

@[expose] public section

namespace VG.Proof.X25519.Arm

open VG VG.Arm VG.Impl.X25519.Arm
open VG.Impl.Ed25519.Arm (ACC SAVE mulArgs mulCall addIn subIn mulFn sumFn addFnSrc subFnSrc)
open VG.Proof.Ed25519.Arm (mulFnClob callClob)
open VG.Spec.X25519 (P Fe Ladder ladderStep cswap a24)
open VG.Proof.X25519 (toFe toFe_mul toFe_add toFe_sub ladderAfter ladderAfter_step ladderStep_eq bit bit_le
  ladderAfter_swap_le)

/-! ## A call of a function of the field -/

/-- What a function of the field writes: the element at `o`, and the product's
limbs and the saved registers. -/
abbrev opR (b : BitVec 32) (o : Nat) : List Region :=
  [⟨State.addr b + BitVec.ofNat 64 o, 64⟩, ⟨State.addr b + BitVec.ofNat 64 ACC, 156⟩]

/-- What a call of a function of the field asks of it: `o`, `x` and `y` in
`r1`–`r3`, and `g` of the elements at `x` and `y` into `o`. -/
def callK (g : Fe → Fe → Fe) (b : BitVec 32) (o x y : Nat) : Contract isa where
  pre t := t.rd = [] ∧ t.wr = [⟨State.addr b, 4096⟩] ∧ Ctx b t ∧
    Lim t.mem (State.addr b) x ∧ Lim t.mem (State.addr b) y ∧
    t.gpr .r1 = BitVec.ofNat 32 o ∧ t.gpr .r2 = BitVec.ofNat 32 x ∧ t.gpr .r3 = BitVec.ofNat 32 y
  post t t' := Rest mulFnClob t t' ∧ Frame (opR b o) t.mem t'.mem ∧ Lim t'.mem (State.addr b) o ∧
    FS t'.mem (State.addr b) o = g (FS t.mem (State.addr b) x) (FS t.mem (State.addr b) y)
  pub _ _ := True

theorem callS {n : String} {f : Prog isa} {g : Fe → Fe → Fe} {b : BitVec 32} {o x y : Nat}
    (ho : o < 65536) (hx : x < 65536) (hy : y < 65536)
    (hfn : ∀ t : State, Ctx b t → Lim t.mem (State.addr b) x → Lim t.mem (State.addr b) y →
      t.gpr .r1 = BitVec.ofNat 32 o → t.gpr .r2 = BitVec.ofNat 32 x → t.gpr .r3 = BitVec.ofNat 32 y →
      WP isa f t ((callK g b o x y).post t))
    (hn : f.noCalls = true) {s : State} (hc : Ctx b s)
    (hlx : Lim s.mem (State.addr b) x) (hly : Lim s.mem (State.addr b) y) :
    WP isa (.seq (.block (mulArgs o x y)) (.call n f)) s fun t =>
      Rest callClob s t ∧ Frame (opR b o) s.mem t.mem ∧ Lim t.mem (State.addr b) o ∧
      FS t.mem (State.addr b) o = g (FS s.mem (State.addr b) x) (FS s.mem (State.addr b) y) := by
  unfold mulArgs
  rw [WP.seq_iff]
  refine wp_movw fun s1 u1 => wp_movw fun s2 u2 => wp_movw fun s3 u3 => WP.block_nil ?_
  have hr3 : Rest [.r1, .r2, .r3] s s3 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans (u3.rest (by decide)))
  have hc3 : Ctx b s3 := hc.of_rest hr3 (by decide)
  have hm3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  have e1 : s3.gpr .r1 = BitVec.ofNat 32 o := by
    rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr, Ed25519.Arm.movw_ofNat ho]
  have e2 : s3.gpr .r2 = BitVec.ofNat 32 x := by
    rw [u3.other _ (by decide), u2.gpr, Ed25519.Arm.movw_ofNat hx]
  have e3 : s3.gpr .r3 = BitVec.ofNat 32 y := by rw [u3.gpr, Ed25519.Arm.movw_ofNat hy]
  have hv : ∀ t, (callK g b o x y).pre t → ∃ tr t', Exec isa f t tr t' ∧ abiPreserved t t' ∧
      (callK g b o x y).post t t' := fun t ⟨_, _, ht, hlx, hly, t1, t2, t3⟩ => by
    obtain ⟨tr, t', he, hp⟩ := hfn t ht hlx hly t1 t2 t3
    exact ⟨tr, t', he, ⟨fun r hr => hp.1.gpr r (by revert hr; cases r <;> decide), hp.1.sp⟩, hp⟩
  have hg : ∀ q, q ∉ VG.Arm.linkRegs → (s3.callEntry.withRegions [] [⟨State.addr b, 4096⟩]).gpr q = s3.gpr q :=
    fun q hq => by rw [State.withRegions_gpr, State.callEntry_gpr _ hq]
  have hcov : Covers [⟨State.addr b, 4096⟩] s3.wr :=
    Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr]; exact hc3.wr
  refine WP.call (k := callK g b o x y) hv (rd := []) (wr := [⟨State.addr b, 4096⟩])
    ⟨rfl, rfl, ⟨by rw [hg _ (by decide)]; exact hc3.r0, hc3.fit, List.mem_singleton_self _⟩,
      by rw [State.withRegions_mem, State.callEntry_mem, hm3]; exact hlx,
      by rw [State.withRegions_mem, State.callEntry_mem, hm3]; exact hly,
      by rw [hg _ (by decide)]; exact e1, by rw [hg _ (by decide)]; exact e2,
      by rw [hg _ (by decide)]; exact e3⟩
    (Covers.right hcov) hcov ?_ hn
  intro t hrd hwr hsp _ _ _ ⟨hR, hF, hL, hV⟩
  simp only [State.withRegions_mem, State.callEntry_mem] at hF hL hV
  rw [hm3] at hF hV
  refine ⟨⟨fun q hq => ?_, hrd.trans hr3.rd, hwr.trans hr3.wr, hsp.trans hr3.sp⟩, hF, hL, hV⟩
  have h3 : q ∉ ([.r1, .r2, .r3] : List Reg) := by revert hq; cases q <;> decide
  have hR' := hR.gpr q (by revert hq; cases q <;> decide)
  simp only [State.withRegions_gpr] at hR'
  rw [hR', State.callEntry_gpr _ (by revert hq; cases q <;> decide), hr3.gpr q h3]

/-! ## Sequences of field operations -/

/-- The field area of the working space that the operations write: the
elements, the product and the registers its function saves. -/
abbrev FO (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 64, 1564⟩

/-- `FO`, and `SWAP` before it. -/
abbrev FL (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 40, 1588⟩

theorem ACC_eq : ACC = 1472 := rfl

theorem FO_sub (b : BitVec 32) : (FO b).Sub (FL b) := Offset.sub _ (by decide) (by decide)

theorem FA_sub (b : BitVec 32) : (FA ACC b).Sub (FO b) := Region.sub_prefix (by decide)

theorem Frame.sub1 {m m' : Mem} {r r' : Region} (h : Frame [r] m m') (hs : r.Sub r') : Frame [r'] m m' :=
  h.sub fun q hq => ⟨r', List.mem_singleton_self _, by rw [List.mem_singleton.mp hq]; exact hs⟩

/-- `s'` is `s` but for the registers `r1`–`r10`, `r12`, `lr`, the flags and
the field area with `SWAP`. -/
structure Stp (b : BitVec 32) (s s' : State) : Prop where
  rest : Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr] s s'
  frame : Frame [FL b] s.mem s'.mem

theorem Stp.refl (b : BitVec 32) (s : State) : Stp b s s := ⟨Rest.refl _ _, Frame.refl _ _⟩

theorem Stp.trans {b : BitVec 32} {s₁ s₂ s₃ : State} (h₁ : Stp b s₁ s₂) (h₂ : Stp b s₂ s₃) : Stp b s₁ s₃ :=
  ⟨h₁.rest.trans h₂.rest, h₁.frame.trans h₂.frame⟩

theorem Stp.of_rest {b : BitVec 32} {s s' : State} {ws : List Reg} (hr : Rest ws s s')
    (hws : ∀ r ∈ ws, r ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr])
    (hm : s'.mem = s.mem) : Stp b s s' := ⟨hr.mono hws, by rw [hm]; exact Frame.refl _ _⟩

/-- Between field operations, from `s0`: `r10` holds `a` and `SWAP` holds `c`,
and the slots `qs` the elements `v`. -/
structure Cur (b : BitVec 32) (s0 : State) (a c : BitVec 32) (qs : List Nat) (v : Nat → Fe) (s : State) :
    Prop where
  ctx : Ctx b s
  stp : Stp b s0 s
  r10 : s.gpr .r10 = a
  swap : s.mem.readW (State.addr b + BitVec.ofNat 64 SWAP) 32 = c
  slots : SlotsOk s.mem (State.addr b) qs v

section
variable {b : BitVec 32} {s0 : State} {a c : BitVec 32} {qs : List Nat} {v : Nat → Fe}

theorem Cur.next {s s' : State} (h : Cur b s0 a c qs v s) (hr : Rest callClob s s')
    (hf : Frame [FO b] s.mem s'.mem) {qs' : List Nat} {v' : Nat → Fe}
    (hS : SlotsOk s'.mem (State.addr b) qs' v') : Cur b s0 a c qs' v' s' :=
  ⟨h.ctx.of_rest hr (by decide), h.stp.trans ⟨hr.mono (by decide), Frame.sub1 hf (FO_sub b)⟩,
    by rw [hr.gpr _ (by decide), h.r10],
    by
      rw [hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
      · exact h.swap
      · rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide), hS⟩

theorem Cur.flags {s s' : State} (h : Cur b s0 a c qs v s) (hr : Rest [] s s') (hm : s'.mem = s.mem) :
    Cur b s0 a c qs v s' :=
  h.next (hr.mono (by simp)) (by rw [hm]; exact Frame.refl _ _) (by rw [hm]; exact h.slots)

theorem Cur.congr {s0 s : State} {a c : BitVec 32} {qs qs' : List Nat} {v w : Nat → Fe}
    (h : Cur b s0 a c qs v s) (hq : ∀ q ∈ qs', q ∈ qs) (hv : ∀ q ∈ qs', v q = w q) : Cur b s0 a c qs' w s :=
  ⟨h.ctx, h.stp, h.r10, h.swap, (h.slots.mono hq).congr hv⟩

/-- A field operation: `o = x · y`, `x + y` or `x - y`. -/
inductive FOp
  | mul (o x y : Nat)
  | add (o x y : Nat)
  | sub (o x y : Nat)

/-- The code of an operation. -/
def FOp.code : FOp → Prog isa
  | .mul o x y => mulCall false o x y
  | .add o x y => addIn false o x y
  | .sub o x y => subIn false o x y

def FOp.out : FOp → Nat
  | .mul o _ _ | .add o _ _ | .sub o _ _ => o

def FOp.x : FOp → Nat
  | .mul _ x _ | .add _ x _ | .sub _ x _ => x

def FOp.y : FOp → Nat
  | .mul _ _ y | .add _ _ y | .sub _ _ y => y

def FOp.val : FOp → (Nat → Fe) → Fe
  | .mul _ x y, v => v x * v y
  | .add _ x y, v => v x + v y
  | .sub _ x y, v => v x - v y

/-- The operations `ops`, then `k`. -/
def opsCode : List FOp → Prog isa → Prog isa
  | [], k => k
  | op :: ops, k => .seq op.code (opsCode ops k)

/-- Each operation's slots are separate or equal, below `ACC`, and its inputs
known. -/
def opsOk : List FOp → List Nat → Bool
  | [], _ => true
  | op :: ops, qs => Sep1 ACC op.out qs && 64 ≤ op.out && op.out + 64 ≤ ACC && qs.contains op.x &&
      qs.contains op.y && opsOk ops (op.out :: qs)

/-- The elements after the operations. -/
def runOps : List FOp → (Nat → Fe) → Nat → Fe
  | [], v => v
  | op :: ops, v => runOps ops (upd v op.out (op.val v))

/-- The slots known after the operations. -/
def outsQ : List FOp → List Nat → List Nat
  | [], qs => qs
  | op :: ops, qs => outsQ ops (op.out :: qs)

/-- The slots after a write of `o`, of the product and of the saved registers. -/
theorem slots_op {o : Nat} {x : Fe} (hq : Sep1 ACC o qs = true) (ho : 64 ≤ o ∧ o + 64 ≤ ACC) {m m' : Mem}
    (hf : Frame (opR b o) m m') (hl : Lim m' (State.addr b) o) (hv : FS m' (State.addr b) o = x)
    (hS : SlotsOk m (State.addr b) qs v) : SlotsOk m' (State.addr b) (o :: qs) (upd v o x) := by
  have hA := ACC_eq
  intro q hq'
  by_cases hqo : q = o
  · subst hqo; exact ⟨hl, by rw [upd_self]; exact hv⟩
  · have hq'' := (List.mem_cons.mp hq').resolve_left hqo
    obtain ⟨h1, h2, h3⟩ := sep1_get hq hq''
    have e : ∀ k < 16, limb m' (State.addr b) q k = limb m (State.addr b) q k :=
      limb_frame hf fun r hr k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.disjoint _ (by omega_using [hqo, h1, hk]) (by omega_using [hA, h3, hk]) (by omega_using [hA, ho])
        · exact Offset.disjoint _ (.inl (by omega_using [h3, hk])) (by omega_using [hA, h3, hk]) (by omega_using [hA])
    refine ⟨fun k hk => by rw [e k hk]; exact (hS q hq'').1 k hk, ?_⟩
    rw [upd_of_ne _ _ hqo, FS, V, val16_congr e]; exact (hS q hq'').2

theorem frame_FO {o : Nat} (ho : 64 ≤ o ∧ o + 64 ≤ ACC) {m m' : Mem} (hf : Frame (opR b o) m m') :
    Frame [FO b] m m' := by
  have hA := ACC_eq
  refine hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact Offset.sub _ (by omega_using [ho, hA]) (by omega_using [ho, hA])

theorem op_ok (op : FOp)
    (hq : Sep1 ACC op.out qs = true) (ho : 64 ≤ op.out ∧ op.out + 64 ≤ ACC) (hx : op.x ∈ qs) (hy : op.y ∈ qs)
    {s : State} (h : Cur b s0 a c qs v s) :
    WP isa op.code s (Cur b s0 a c (op.out :: qs) (upd v op.out (op.val v))) := by
  have hA := ACC_eq
  have hx' := sep1_get hq hx
  have hy' := sep1_get hq hy
  have key : ∀ {n : String} {f : Prog isa} {g : Fe → Fe → Fe}, op.val v = g (v op.x) (v op.y) →
      (∀ t : State, Ctx b t → Lim t.mem (State.addr b) op.x → Lim t.mem (State.addr b) op.y →
        t.gpr .r1 = BitVec.ofNat 32 op.out → t.gpr .r2 = BitVec.ofNat 32 op.x →
        t.gpr .r3 = BitVec.ofNat 32 op.y → WP isa f t ((callK g b op.out op.x op.y).post t)) →
      f.noCalls = true →
      WP isa (.seq (.block (mulArgs op.out op.x op.y)) (.call n f)) s
        (Cur b s0 a c (op.out :: qs) (upd v op.out (op.val v))) := fun hg hfn hn =>
    WP.mono (callS (by omega_using [hA, ho]) (by omega_using [hA, hx']) (by omega_using [hA, hy']) hfn hn h.ctx
      (h.slots _ hx).1 (h.slots _ hy).1) fun s' ⟨hr, hf, hl, hv⟩ =>
      h.next hr (frame_FO ho hf) (slots_op hq ho hf hl
        (by rw [hv, (h.slots _ hx).2, (h.slots _ hy).2, hg]) h.slots)
  have sx := hx'.1.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm
  have sy := hy'.1.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm
  cases op with
  | mul o x y =>
    exact key (g := (· * ·)) rfl (fun t hc hlx hly h1 h2 h3 =>
      WP.mono (Ed25519.Arm.mulFn_ok ho.2 hx'.2.2 hy'.2.2 hc h1 h2 h3 hlx hly)
        fun _ ⟨hR, hF, hL, hV⟩ => ⟨hR, hF, hL, toFe_mul hV⟩) (Ed25519.Arm.mulFn_noCalls false)
  | add o x y =>
    exact key (g := (· + ·)) rfl (fun t hc hlx hly h1 h2 h3 =>
      WP.mono (Ed25519.Arm.addFn_ok ho.2 hx'.2.2 hy'.2.2 sx sy hc h1 h2 h3 hlx hly)
        fun _ ⟨hR, hF, hL, hV⟩ => ⟨hR, hF, hL, toFe_add hV⟩) Ed25519.Arm.addFn_noCalls
  | sub o x y =>
    exact key (g := (· - ·)) rfl (fun t hc hlx hly h1 h2 h3 =>
      WP.mono (Ed25519.Arm.subFn_ok ho.2 hx'.2.2 hy'.2.2 sx sy hc h1 h2 h3 hlx hly)
        fun _ ⟨hR, hF, hL, hV⟩ => ⟨hR, hF, hL, toFe_sub hV⟩) Ed25519.Arm.subFn_noCalls

theorem opMul {o x y : Nat} (hq : Sep1 ACC o qs = true) (ho : 64 ≤ o ∧ o + 64 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs)
    {s : State} (h : Cur b s0 a c qs v s) :
    WP isa (mulCall false o x y) s (Cur b s0 a c (o :: qs) (upd v o (v x * v y))) :=
  op_ok (.mul o x y) hq ho hx hy h

theorem ops_ok {k : Prog isa} {Q : State → Prop} :
    ∀ (ops : List FOp) (qs : List Nat) (v : Nat → Fe) (s : State), opsOk ops qs = true →
      Cur b s0 a c qs v s → (∀ s', Cur b s0 a c (outsQ ops qs) (runOps ops v) s' → WP isa k s' Q) →
      WP isa (opsCode ops k) s Q
  | [], _, _, s, _, h, hk => hk s h
  | op :: ops, qs, v, s, hok, h, hk => by
    simp only [opsOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    exact WP.seq (WP.mono (op_ok op h1 ⟨h2, h3⟩ h4 h5 h) fun s' h' => ops_ok ops _ _ s' h6 h' hk)

end

/-! ## One iteration -/

/-- The field operations of an iteration, after the swaps. -/
def ladOps : List FOp :=
  [.add A X2 Z2, .mul AA A A, .sub B X2 Z2, .mul BB B B, .sub E AA BB, .add C X3 Z3, .sub D X3 Z3,
    .mul DA D A, .mul CB C B, .add X3 DA CB, .mul X3 X3 X3, .sub Z3 DA CB, .mul Z3 Z3 Z3,
    .mul Z3 X1 Z3, .mul X2 AA BB, .mul Z2 A24 E, .add Z2 AA Z2, .mul Z2 E Z2]

theorem ladOps_ok : opsOk ladOps LQ = true := by decide

/-- The elements after an iteration. -/
theorem ladOps_vals (k : Nat) (x1 : Fe) (st : Ladder) (t : Nat) :
    ∀ q ∈ LQ, runOps ladOps (swapV Z2 Z3 (st.swap ^^^ bit k t) (swapV X2 X3 (st.swap ^^^ bit k t)
      (ladV x1 st))) q = ladV x1 (ladderStep k x1 st t) q := by
  intro q hq
  rw [ladderStep_eq]
  simp only [LQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ladOps, runOps, FOp.out, FOp.val, upd, swapV, ladV, cswap_fst, cswap_snd, X1, X2, Z2, X3,
      Z3, A, B, C, D, AA, BB, E, DA, CB, A24, Nat.reduceEqDiff, ↓reduceIte]

/-- The loop invariant of the ladder from `sL`, before the iteration for the
bit `n - 1`. -/
structure LadInv (b : BitVec 32) (k : Nat) (x1 : Fe) (sL : State) (n : Nat) (s : State) : Prop where
  cur : Cur b sL (BitVec.ofNat 32 n) (BitVec.ofNat 32 (ladderAfter k x1 n).swap) LQ
    (ladV x1 (ladderAfter k x1 n)) s

/-- What the ladder writes is apart from the bits. -/
theorem Bits.frame {b : BitVec 32} {k : Nat} {m m' : Mem} (h : Bits b k m) (hf : Frame [FL b] m m') :
    Bits b k m' := fun t ht => by
  have hB : BITS = 1664 := rfl
  rw [hf _ fun r hr => ?_, h t ht]
  rw [List.mem_singleton.mp hr]
  exact fun hc => Offset.disjoint (State.addr b) (d := BITS + t) (n := 1) (e := 40) (k := 1588)
    (.inr (by omega_using [hB])) (by omega_using [hB, ht]) (by omega_using []) _ (Region.contains_self _ _) hc

theorem head_ok {b : BitVec 32} {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa (.block stepHead) s (Cur b sL (BitVec.ofNat 32 (n - 1)) (BitVec.ofNat 32 (bit k (n - 1))) LQ
      (swapV Z2 Z3 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1))
        (swapV X2 X3 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) (ladV x1 (ladderAfter k x1 n))))) := by
  obtain ⟨hcur⟩ := h
  have hc := hcur.ctx
  have hfit := hc.fit
  have hB : BITS = 1664 := rfl
  obtain hsw := ladderAfter_swap_le k x1 hn'
  obtain hbt := bit_le k (n - 1)
  obtain hx := xor_le_one hsw hbt
  simp only [stepHead, List.cons_append, List.nil_append]
  refine wp_dp (op2_imm (by decide)) fun s1 u1 => ?_
  obtain e10 : s1.gpr .r10 = BitVec.ofNat 32 (n - 1) := by
    rw [u1.gpr]; show s.gpr .r10 - 1 = _
    rw [hcur.r10]
    apply BitVec.eq_of_toNat_eq
    have t1 : (1 : BitVec 32).toNat = 1 := rfl
    rw [toNat_sub_le (by rw [toNat_imm (by omega_arith), t1]; omega_arith), toNat_imm (by omega_arith), toNat_imm (by omega_arith), t1]
  refine wp_dp (op2_reg _ _) fun s2 u2 => ?_
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (n - 1 + BITS)) (by decide)
    (by rw [u2.gpr]; show State.addr (s1.gpr .r0 + s1.gpr .r10 + _) = _
        rw [e10, u1.other _ (by decide), hc.r0, ea2 hfit (by omega_arith)])
    (by rw [u2.rd, u2.wr, u1.rd, u1.wr]; exact hc.inR (by omega_arith)) fun s3 u3 => ?_
  obtain e1 : s3.gpr .r1 = BitVec.ofNat 32 (bit k (n - 1)) := by
    rw [u3.gpr, u2.mem, u1.mem, Nat.add_comm, hbits.frame hcur.stp.frame _ (by omega_arith)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, toNat_imm (by omega_arith)]; omega_arith
  obtain hr3 : Rest [.r1, .r10] s s3 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans (u3.rest (by decide)))
  obtain hm3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  obtain hc3 : Ctx b s3 := hc.of_rest hr3 (by decide)
  refine ldr0_ok hc3 (d := SWAP) (by decide) fun s4 u4 => ?_
  obtain hc4 : Ctx b s4 := hc3.of_rest (u4.rest (ws := [.r2]) (by decide)) (by decide)
  refine str0_ok hc4 (d := SWAP) (by decide) fun s5 u5 => ?_
  refine wp_dp (op2_reg _ _) fun s6 u6 => wp_mov (op2_imm (by decide)) fun s7 u7 =>
    wp_dp (op2_reg _ _) fun s8 u8 => ?_
  obtain e2 : s6.gpr .r2 = BitVec.ofNat 32 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) := by
    rw [u6.gpr]; show s5.gpr .r2 ^^^ s5.gpr .r1 = _
    rw [u5.gpr, u4.gpr, u4.other _ (by decide), e1, hm3, hcur.swap, ofNat_xor (by omega_arith) (by omega_arith)]
  obtain e9 : s8.gpr .r9 = 0 - BitVec.ofNat 32 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) := by
    rw [u8.gpr]; show s7.gpr .r9 - s7.gpr .r2 = _
    rw [u7.gpr, u7.other _ (by decide), e2]
  obtain hr8 : Rest [.r1, .r2, .r9, .r10] s s8 :=
    (hr3.mono (by decide)).trans ((u4.rest (by decide)).trans ((u5.rest _).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans (u8.rest (by decide))))))
  obtain hm8 : s8.mem = s.mem.writeW (State.addr b + BitVec.ofNat 64 SWAP) (BitVec.ofNat 32 (bit k (n - 1))) := by
    rw [u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, hm3, u4.other _ (by decide), e1]
  obtain hf8 : Frame [⟨State.addr b + BitVec.ofNat 64 SWAP, 4⟩] s.mem s8.mem := by
    rw [hm8]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain hc8 : Ctx b s8 := hc.of_rest hr8 (by decide)
  obtain hS8 : SlotsOk s8.mem (State.addr b) LQ (ladV x1 (ladderAfter k x1 n)) := fun q hq => by
    have hq' : 64 ≤ q ∧ q + 64 ≤ 4096 := by revert q; decide
    have e := limb_frame (o := q) hf8 fun r hr k hk => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inr (Nat.le_trans (by decide) (Nat.le_add_right_of_le hq'.1)))
        (by omega_using [hq', hk]) (by decide)
    exact ⟨fun k hk => by rw [e k hk]; exact (hcur.slots q hq).1 k hk,
      by rw [FS, V, val16_congr e]; exact (hcur.slots q hq).2⟩
  refine WP.append (cswapS (acc := ACC) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hc8 hx e9 hS8)
    fun s9 ⟨hr9, hf9, hS9⟩ => ?_
  obtain hc9 : Ctx b s9 := hc8.of_rest hr9 (by decide)
  refine WP.mono (cswapS (acc := ACC) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hc9 hx
    (by rw [hr9.gpr _ (by decide), e9]) hS9) fun s10 ⟨hr10, hf10, hS10⟩ => ?_
  obtain hf : Frame [FO b] s8.mem s10.mem := Frame.sub1 (hf9.trans hf10) (FA_sub b)
  obtain hrr : Rest [.r2, .r3, .r4] s8 s10 := hr9.trans hr10
  refine ⟨hc9.of_rest hr10 (by decide), hcur.stp.trans ⟨(hr8.mono (by decide)).trans (hrr.mono (by decide)),
      (Frame.sub1 hf8 (Offset.sub _ (by decide) (by decide))).trans (Frame.sub1 hf (FO_sub b))⟩, ?_, ?_, hS10⟩
  · rw [hrr.gpr _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide), u5.gpr,
      u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide), e10]
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide), hm8, Mem.readW_writeW_self32]
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)

theorem step_eq : step = .seq (.block stepHead) (opsCode ladOps (.block [.cmp .r10 (.imm 0)])) := rfl

theorem step_ok {b : BitVec 32} {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa step s fun s' => LadInv b k x1 sL (n - 1) s' ∧ s'.z = decide (n - 1 = 0) := by
  rw [step_eq]
  refine WP.seq (WP.mono (head_ok hbits hn hn' h) fun s1 h1 =>
    ops_ok ladOps LQ _ s1 ladOps_ok h1 fun s2 h2 => ?_)
  refine wp_cmp (op2_imm (by decide)) fun s3 u3 hz => WP.block_nil ⟨⟨?_⟩, ?_⟩
  · have e : (ladderAfter k x1 (n - 1)).swap = bit k (n - 1) := by
      rw [ladderAfter_step k x1 (show n - 1 < 255 by omega_arith), Nat.sub_add_cancel hn, ladderStep_eq]
    rw [e]
    refine (h2.flags (u3.rest []) u3.mem).congr (by decide) fun q hq => ?_
    rw [ladderAfter_step k x1 (show n - 1 < 255 by omega_arith), Nat.sub_add_cancel hn]
    exact ladOps_vals k x1 _ (n - 1) q hq
  · rw [hz, h2.r10, sub0, ofNat_beq_zero (by omega_arith)]

/-- The ladder, from the state with the bits of the scalar in `BITS` and the
initial elements in `LQ`. -/
theorem ladder_ok {b : BitVec 32} {k : Nat} {x1 : Fe} {s : State} (hc : Ctx b s) (hbits : Bits b k s.mem)
    (hS : SlotsOk s.mem (State.addr b) LQ (ladV x1 (VG.Proof.X25519.init x1))) :
    WP isa ladder s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem (State.addr b) LQ (ladV x1 (ladderAfter k x1 0)) := by
  unfold ladder
  refine WP.seq (wp_mov (op2_imm (by decide)) fun s1 u1 =>
    str0_ok (hc.of_rest (u1.rest (ws := [.r1]) (by decide)) (by decide)) (d := SWAP) (by decide) fun s2 u2 =>
    wp_mov (op2_imm (by decide)) fun s3 u3 => WP.block_nil ?_)
  obtain hr3 : Rest [.r1, .r10] s s3 :=
    (u1.rest (by decide)).trans ((u2.rest _).trans (u3.rest (by decide)))
  obtain hm3 : s3.mem = s.mem.writeW (State.addr b + BitVec.ofNat 64 SWAP) (0 : BitVec 32) := by
    rw [u3.mem, u2.mem, u1.mem, u1.gpr]
  obtain hf3 : Frame [⟨State.addr b + BitVec.ofNat 64 SWAP, 4⟩] s.mem s3.mem := by
    rw [hm3]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain hst : Stp b s s3 := ⟨hr3.mono (by decide), Frame.sub1 hf3 (Offset.sub _ (by decide) (by decide))⟩
  obtain hS3 : SlotsOk s3.mem (State.addr b) LQ (ladV x1 (VG.Proof.X25519.init x1)) := fun q hq => by
    have hq' : 64 ≤ q ∧ q + 64 ≤ 4096 := by revert q; decide
    have e := limb_frame (o := q) hf3 fun r hr k hk => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inr (Nat.le_trans (by decide) (Nat.le_add_right_of_le hq'.1)))
        (by omega_using [hq', hk]) (by decide)
    exact ⟨fun k hk => by rw [e k hk]; exact (hS q hq).1 k hk, by rw [FS, V, val16_congr e]; exact (hS q hq).2⟩
  obtain hbits3 : Bits b k s3.mem := hbits.frame hst.frame
  obtain h255 : LadInv b k x1 s3 255 s3 :=
    ⟨⟨hc.of_rest hr3 (by decide), Stp.refl _ _, by rw [u3.gpr]; rfl,
      by rw [hm3, Mem.readW_writeW_self32]; rfl, hS3⟩⟩
  refine WP.mono (Q := LadInv b k x1 s3 0) (WP.loop (M := isa)
    (fun m s' => 1 ≤ m ∧ m ≤ 255 ∧ LadInv b k x1 s3 m s') ?_ 255 s3 ⟨by decide, Nat.le_refl _, h255⟩)
    fun s' ⟨h'⟩ => ⟨hst.trans h'.stp, h'.ctx, h'.slots⟩
  rintro m s' ⟨h1, h2, hl⟩
  refine WP.mono (step_ok hbits3 h1 h2 hl) fun s'' ⟨hl', hz⟩ => ?_
  by_cases hm : m - 1 = 0
  · exact .inl ⟨by rw [eval_ne, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
  · exact .inr ⟨by rw [eval_ne, hz]; simp [hm], m - 1, by omega_arith, by omega_arith, by omega_arith, hl'⟩

/-! ## The inversion -/

section
variable {b : BitVec 32}

/-- The slots of the inversion. -/
def IQ : List Nat := [Z2, R, X2]

/-- `z^((p - 2) >> n)` in `R`, for `z` at `Z2`. -/
def invV (v : Nat → Fe) (n : Nat) : Nat → Fe := upd v R (VG.Proof.X25519.pw (v Z2) ((P - 2) >>> n))

/-- The loop invariant of the inversion from `sI`, before the step for the bit
`n - 1`. -/
structure InvInv (b : BitVec 32) (sI : State) (c : BitVec 32) (v : Nat → Fe) (n : Nat) (s : State) :
    Prop where
  cur : Cur b sI (BitVec.ofNat 32 n) c IQ (invV v n) s

theorem invStep_ok {sI : State} {c : BitVec 32} {v : Nat → Fe} {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255)
    {s : State} (h : InvInv b sI c v n s) :
    WP isa (invStep) s fun s' => InvInv b sI c v (n - 1) s' ∧ s'.z = decide (n - 1 = 0) := by
  obtain ⟨hcur⟩ := h
  obtain hb := pbits (n - 1) (by omega_using [hn'])
  obtain he := shr_step (P - 2) (n - 1)
  rw [Nat.sub_add_cancel hn] at he
  unfold invStep
  refine WP.seq (wp_dp (op2_imm (by decide)) fun s1 u1 => WP.block_nil ?_)
  obtain h1 : Cur b sI (BitVec.ofNat 32 (n - 1)) c IQ (invV v n) s1 := by
    refine ⟨hcur.ctx.of_rest (u1.rest (ws := [.r10]) (by decide)) (by decide),
      hcur.stp.trans (Stp.of_rest (u1.rest (ws := [.r10]) (by decide)) (by decide) u1.mem), ?_,
      by rw [u1.mem]; exact hcur.swap, by rw [u1.mem]; exact hcur.slots⟩
    rw [u1.gpr]; show s.gpr .r10 - 1 = _
    rw [hcur.r10]
    apply BitVec.eq_of_toNat_eq
    have t1 : (1 : BitVec 32).toNat = 1 := rfl
    rw [toNat_sub_le (by rw [toNat_imm (by omega_using [hn']), t1]; omega_using [hn]), toNat_imm (by omega_using [hn']), toNat_imm (by omega_using [hn']), t1]
  refine WP.seq (WP.mono (opMul (o := R) (x := R) (y := R) (by decide) (by decide) (by decide) (by decide) h1)
    fun s2 h2 => ?_)
  -- After the square.
  obtain hsq : ∀ q ∈ IQ, upd (invV v n) R (invV v n R * invV v n R) q =
      upd v R (VG.Proof.X25519.pw (v Z2) (2 * ((P - 2) >>> n))) q := by
    intro q _
    by_cases hq : q = R
    · subst hq; rw [upd_self, invV, upd_self, upd_self, Nat.two_mul, ← VG.Proof.X25519.pw_mul]
    · rw [upd_of_ne _ _ hq, invV, upd_of_ne _ _ hq, upd_of_ne _ _ hq]
  obtain h2' := h2.congr (qs' := IQ) (by decide) hsq
  refine WP.seq (wp_cmp (op2_imm (by decide)) fun s3 u3 hz3 => WP.block_nil ?_)
  obtain h3 := h2'.flags (Fupd.rest u3 _) u3.mem
  obtain hz3' : s3.z = decide (n - 1 = 4) := by
    rw [hz3, h2'.r10]; exact sub_beq (by omega_using [hn']) (by decide)
  refine WP.seq (WP.mono (Q := Cur b sI (BitVec.ofNat 32 (n - 1)) c IQ (invV v (n - 1))) ?_ fun s4 h4 =>
    wp_cmp (op2_imm (by decide)) fun s5 u5 hz5 => WP.block_nil ⟨⟨h4.flags (Fupd.rest u5 _) u5.mem⟩, ?_⟩)
  · refine WP.ite s3.z (eval_eq _) (fun ht => WP.block_nil (h3.congr (fun q hq => hq) fun q _ => ?_))
      (fun hf => ?_)
    · have h4 : n - 1 = 4 := by rw [hz3'] at ht; simpa using ht
      by_cases hq : q = R
      · subst hq; rw [upd_self, invV, upd_self, he, hb, iteT (.inl h4), Nat.add_zero]
      · rw [upd_of_ne _ _ hq, invV, upd_of_ne _ _ hq]
    · have h4 : n - 1 ≠ 4 := by rw [hz3'] at hf; simpa using hf
      refine WP.seq (wp_cmp (op2_imm (by decide)) fun s4 u4 hz4 => WP.block_nil ?_)
      obtain h4' := h3.flags (Fupd.rest u4 _) u4.mem
      obtain hz4' : s4.z = decide (n - 1 = 2) := by
        rw [hz4, h3.r10]; exact sub_beq (by omega_using [hn']) (by decide)
      refine WP.ite s4.z (eval_eq _) (fun ht => WP.block_nil (h4'.congr (fun q hq => hq) fun q _ => ?_))
        (fun hf => ?_)
      · have h2 : n - 1 = 2 := by rw [hz4'] at ht; simpa using ht
        by_cases hq : q = R
        · subst hq; rw [upd_self, invV, upd_self, he, hb, iteT (.inr h2), Nat.add_zero]
        · rw [upd_of_ne _ _ hq, invV, upd_of_ne _ _ hq]
      · have h2 : n - 1 ≠ 2 := by rw [hz4'] at hf; simpa using hf
        refine WP.mono (opMul (o := R) (x := R) (y := Z2) (by decide) (by decide) (by decide) (by decide) h4')
          fun s5 h5 => h5.congr (by decide) fun q _ => ?_
        by_cases hq : q = R
        · subst hq
          rw [upd_self, upd_self, upd_of_ne _ _ (by decide : Z2 ≠ R), invV, upd_self, he, hb,
            iteF (show ¬ (n - 1 = 4 ∨ n - 1 = 2) by omega_using [h4, h2]), ← VG.Proof.X25519.pw_mul,
            VG.Proof.X25519.pw_one]
        · rw [upd_of_ne _ _ hq, upd_of_ne _ _ hq, invV, upd_of_ne _ _ hq]
  · rw [hz5, h4.r10]; exact sub_beq (by omega_using [hn']) (by decide)

theorem invert_ok {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem (State.addr b) [Z2, X2] v) :
    WP isa Impl.X25519.Arm.invert s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem (State.addr b) IQ (upd v R (VG.Proof.X25519.pw (v Z2) (P - 2))) := by
  unfold Impl.X25519.Arm.invert
  refine WP.seq ?_
  simp only [one, List.cons_append, List.nil_append]
  refine wp_mov (op2_imm (by decide)) fun s1 u1 => wp_mov (op2_imm (by decide)) fun s2 u2 => ?_
  obtain hr2 : Rest [.r1, .r2] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  obtain hc2 : Ctx b s2 := hc.of_rest hr2 (by decide)
  refine str0_ok hc2 (d := R) (by decide) fun s3 u3 => ?_
  refine WP.append (stores_ok (o := R + 4) (n := 15) (by decide) (hc2.of_rest (u3.rest []) (by decide)))
    fun s4 ⟨h4w, h4f, h4g, h4r⟩ => ?_
  refine wp_mov (op2_imm (by decide)) fun s5 u5 => WP.block_nil ?_
  obtain hr5 : Rest [.r1, .r2, .r10] s s5 :=
    (hr2.mono (by decide)).trans ((u3.rest _).trans ((h4r.mono (by decide)).trans (u5.rest (by decide))))
  obtain hm2 : s2.mem = s.mem := by rw [u2.mem, u1.mem]
  -- The limbs of `R`: 1, then zeros.
  obtain hlimb : ∀ k < 16, limb s5.mem (State.addr b) R k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [limb, u5.mem]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.mul_zero, Nat.add_zero, wd_frame h4f fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide),
        u3.mem, wd_write_self, u2.other _ (by decide), u1.gpr]; rfl
    · have := h4w (k - 1) (by omega_using [hk])
      rw [show R + 4 + 4 * (k - 1) = R + 4 * k by omega_using [hk0], u3.gpr, u2.gpr] at this
      rw [this]; simp only [show k ≠ 0 by omega_using [hk0], ite_false]; rfl
  obtain hf5 : Frame [⟨State.addr b + BitVec.ofNat 64 R, 64⟩] s.mem s5.mem := by
    rw [u5.mem, ← hm2]
    refine ((Frame.refl _ _).writeW (List.mem_singleton_self _) (s2.gpr .r1)
      (Offset.contains (State.addr b) (d := R) (n := 4) (e := R) (k := 64) (Nat.le_refl _) (by decide)
        (by decide))).trans ?_
    rw [← u3.mem]
    exact h4f.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩
  obtain hc5 : Ctx b s5 := hc.of_rest hr5 (by decide)
  obtain hst5 : Stp b s s5 := ⟨hr5.mono (by decide), hf5.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩⟩
  obtain hS5 : SlotsOk s5.mem (State.addr b) IQ (invV v 255) := by
    have hZ2 : Z2 = 192 := rfl
    have hX2 : X2 = 128 := rfl
    have hR : R = 1024 := rfl
    intro q hq
    simp only [IQ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have e := limb_frame (o := Z2) hf5 fun r hr k hk => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [hZ2, hR, hk])) (by omega_using [hZ2, hk]) (by omega_using [hR])
      refine ⟨fun k hk => by rw [e k hk]; exact (hS Z2 (by decide)).1 k hk, ?_⟩
      rw [FS, V, val16_congr e, invV, upd_of_ne _ _ (by decide)]; exact (hS Z2 (by decide)).2
    · refine ⟨fun k hk => by rw [hlimb k hk]; split <;> decide, ?_⟩
      rw [FS, V, val16_congr hlimb, invV, upd_self, p255, VG.Proof.X25519.pw_zero]
      rfl
    · have e := limb_frame (o := X2) hf5 fun r hr k hk => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [hX2, hR, hk])) (by omega_using [hX2, hk]) (by omega_using [hR])
      refine ⟨fun k hk => by rw [e k hk]; exact (hS X2 (by decide)).1 k hk, ?_⟩
      rw [FS, V, val16_congr e, invV, upd_of_ne _ _ (by decide)]; exact (hS X2 (by decide)).2
  obtain h255 : InvInv b s5 (s5.mem.readW (State.addr b + BitVec.ofNat 64 SWAP) 32) v 255 s5 :=
    ⟨⟨hc5, Stp.refl _ _, u5.gpr, rfl, hS5⟩⟩
  refine WP.mono (Q := InvInv b s5 (s5.mem.readW (State.addr b + BitVec.ofNat 64 SWAP) 32) v 0) (WP.loop (M := isa)
    (fun m s' => 1 ≤ m ∧ m ≤ 255 ∧ InvInv b s5 (s5.mem.readW (State.addr b + BitVec.ofNat 64 SWAP) 32) v m s') ?_ 255 s5 ⟨by decide, Nat.le_refl _, h255⟩)
    fun s' ⟨h'⟩ => ⟨hst5.trans h'.stp, h'.ctx, h'.slots.congr fun q _ => by
      simp only [invV, Nat.shiftRight_zero]⟩
  rintro m s' ⟨h1, h2, hl⟩
  refine WP.mono (invStep_ok h1 h2 hl) fun s'' ⟨hl', hz⟩ => ?_
  by_cases hm : m - 1 = 0
  · exact .inl ⟨by rw [eval_ne, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
  · exact .inr ⟨by rw [eval_ne, hz]; simp [hm], m - 1, by omega_using [hm], by omega_using [hm], by omega_using [h2], hl'⟩

end

end VG.Proof.X25519.Arm
