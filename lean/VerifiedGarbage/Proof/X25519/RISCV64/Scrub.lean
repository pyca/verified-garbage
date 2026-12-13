module

public import VerifiedGarbage.Impl.X25519.RISCV64.Fn
public import VerifiedGarbage.Impl.X25519.RISCV64.R64
public import VerifiedGarbage.Proof.Ed25519.RISCV64.Comb
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.X25519.Contract
public import VerifiedGarbage.Proof.X25519.RISCV64.Base
public import VerifiedGarbage.Proof.X25519.RISCV64.Freeze
public import VerifiedGarbage.Proof.X25519.RISCV64.Invert
public import VerifiedGarbage.Proof.X25519.RISCV64.R64.Ladder
public import VerifiedGarbage.Proof.Xdh.RISCV64
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.RISCV64.Isa
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.RISCV64.Keep
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.X25519.RISCV64.Bits
import VerifiedGarbage.Proof.X25519.RISCV64.Mul
meta import VerifiedGarbage.Impl.X25519.RISCV64.R64
meta import VerifiedGarbage.Proof.Ed25519.RISCV64.Comb
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.X25519.Contract
meta import VerifiedGarbage.Proof.X25519.RISCV64.Base
meta import VerifiedGarbage.Proof.Xdh.RISCV64
meta import VerifiedGarbage.Spec.X25519.Contract
meta import VerifiedGarbage.TCB.RISCV64.Target

/-!
# X25519 on RISC-V, 64-bit limbs: constant time

Only the pointers in `a0`–`a3` are public; the taint analysis (`taint_decide`)
finds that every branch and address depends on them and on the loop counters
alone.
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.R64

open VG VG.RISCV64

theorem x25519_ct {Pre : State → Prop} {Pub : State → State → Prop}
    (hpub : ∀ s₁ s₂, Pre s₁ → Pre s₂ → Pub s₁ s₂ →
      s₁.sp = s₂.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3], s₁.gpr r = s₂.gpr r) :
    ConstantTime isa Pre Pub Impl.X25519.RISCV64.R64.x25519 :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun s₁ s₂ h₁ h₂ hp => by
      obtain ⟨hsp, hr⟩ := hpub s₁ s₂ h₁ h₂ hp
      exact ⟨hsp, fun r h => hr r (by simpa using h)⟩) (by taint_decide)

end VG.Proof.X25519.RISCV64.R64

end

/-! ### `X25519.RISCV64.Main`, which only this module used -/

section

/-!
# X25519 on RISCV64: the whole function's contract

`vg_x25519`'s contract on this target (`x25519RISCV64`), and facts about the
slots and the output that its proof (`Proof/X25519/RISCV64/R64/Verified.lean`)
uses.
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X25519.RISCV64
open VG.Spec.X25519 (P Fe bytesAt)
open VG.Proof.X25519 (leBytes toFe ladderAfter ladderAfter_swap_le)

/-- `vg_x25519(out = r3, scalar = r4, point = r5, scratch = r6)`. -/
def x25519RISCV64 : Contract RISCV64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .a0, 32⟩
    let sc : Region := ⟨s.gpr .a1, 32⟩
    let pt : Region := ⟨s.gpr .a2, 32⟩
    let ws : Region := ⟨s.gpr .a3, 4096⟩
    s.rd = [sc, pt] ∧ s.wr = [out, ws] ∧ out.Disjoint sc ∧ out.Disjoint pt ∧ out.Disjoint ws ∧
      sc.Disjoint ws ∧ pt.Disjoint ws
  post s s' := bytesAt s'.mem (s.gpr .a0) 32 =
    VG.Spec.X25519.x25519 (bytesAt s.mem (s.gpr .a1) 32) (bytesAt s.mem (s.gpr .a2) 32)
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.sp = s₂.sp

theorem XPre.of {s : State} (h : x25519RISCV64.pre s) : XPre s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

section
variable {b : Addr}

/-- The slots stay through a write of `BITS`. -/
theorem SlotsOk.bits {m m' : Mem} {qs : List Nat} {v : Nat → Fe} (hS : SlotsOk m b qs v)
    (hq : (qs.all fun q => q + 32 ≤ BITS) = true)
    (hf : Frame [⟨b + BitVec.ofNat 64 BITS, 256⟩] m m') : SlotsOk m' b qs v := by
  intro q hq'
  have h := List.all_eq_true.mp hq q hq'
  simp only [decide_eq_true_eq] at h
  have hB : BITS = 608 := rfl
  have e := limb_frame (o := q) hf fun r hr k hk => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [h, hk])) (by omega_using [h, hB, hk]) (by omega_using [hB])
  rw [FS, V, val32_congr e]; exact hS q hq'

end

theorem bytesAt_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 32⟩ r) : bytesAt m' p 32 = bytesAt m p 32 := by
  simp only [bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact hf _ fun r hr hc => hd r hr _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) hc

end VG.Proof.X25519.RISCV64

end

end

/-!
# X25519 on RISC-V, 64-bit limbs: verified

The inversion: `invertChain` computes `z^(p-2)` into `R` for the element `z`
at `Z2` by ref10's addition chain, `VG.Proof.X25519.invert` (`invertChain_ok`):
each product updates the slots `A`–`D` (`chainMul`), each run of squarings
is a loop counted by `t1` (`chainSqn`).

Then the whole function: `vg_x25519` writes `X25519(k, u)` to `out`
(`x25519_correct`), against `Proof/X25519/RISCV64/Main.lean`'s contract,
with that file's decoding, bits and final reduction, and meets the shared
contract of `Spec/X25519/Contract.lean`: the code calls no function and
writes only caller-saved registers (`WP.keep`), so the ABI's obligations hold
of every execution.
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.R64

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X25519.RISCV64.R64
open VG.Impl.X25519.RISCV64 (X1 X2 Z2 X3 Z3 A B C D R ACC BITS one)
open VG.Spec.X25519 (P Fe bytesAt)

section
variable {b : Addr}

/-! ## The inversion -/

theorem Cur.congr {s0 s : State} {a c : BitVec 64} {qs qs' : List Nat} {v w : Nat → Fe}
    (h : Cur b s0 a c qs v s) (hq : ∀ q ∈ qs', q ∈ qs) (hv : ∀ q ∈ qs', v q = w q) : Cur b s0 a c qs' w s :=
  ⟨h.ctx, h.stp, h.t2, h.t1, (h.slots.mono hq).congr hv⟩

/-- A product of the chain, the slots then `qs'` with the elements `w`. -/
theorem chainMul {s0 : State} {a c : BitVec 64} {o x y : Nat} {qs qs' : List Nat} {v w : Nat → Fe}
    (hq : Sep8 o qs = true) (ho : o + 32 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs)
    (hqs : ∀ q ∈ qs', q ∈ o :: qs) (hw : ∀ q ∈ qs', upd v o (v x * v y) q = w q) {s : State}
    (h : Cur b s0 a c qs v s) : WP isa (mul o x y) s (Cur b s0 a c qs' w) :=
  WP.mono (opMul hq ho hx hy h) fun _ h' => h'.congr hqs hw

/-- `[x]` squared `n` times into `[o]`, the slots then `qs'` with the elements `w`; `t1` counts. -/
theorem chainSqn {s0 : State} {a c : BitVec 64} {o x n : Nat} {qs qs' : List Nat} {v w : Nat → Fe}
    (hq : Sep8 o qs = true) (hq' : Sep8 o (o :: qs) = true) (ho : o + 32 ≤ ACC) (hx : x ∈ qs)
    (hn : 2 ≤ n) (hn' : n ≤ 255) (hqs : ∀ q ∈ qs', q ∈ o :: qs)
    (hw : ∀ q ∈ qs', upd v o (VG.Proof.X25519.sqn (v x) n) q = w q) {s : State}
    (h : Cur b s0 a c qs v s) : WP isa (Impl.X25519.RISCV64.R64.sqn o x n) s fun s' => ∃ c', Cur b s0 a c' qs' w s' := by
  unfold Impl.X25519.RISCV64.R64.sqn
  refine WP.seq (WP.mono (opMul hq ho hx hx h) fun s1 h1 => ?_)
  refine WP.seq (wp_li (imm := n - 1) (by omega_using [hn']) fun s2 u2 => WP.block_nil ?_)
  have h2 : Cur b s0 a (BitVec.ofNat 64 (n - 1)) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) (n - (n - 1)))) s2 := by
    rw [show n - (n - 1) = 1 by omega_using [hn]]
    exact ⟨h1.ctx.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide),
      h1.stp.trans (Stp.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide) u2.mem),
      by rw [u2.other _ (by decide), h1.t2], u2.gpr, by rw [u2.mem]; exact h1.slots⟩
  refine WP.mono (Q := fun t => Cur b s0 a (BitVec.ofNat 64 0) (o :: qs)
      (upd v o (VG.Proof.X25519.sqn (v x) n)) t) (WP.loop (M := isa)
    (fun m t => 1 ≤ m ∧ m ≤ n - 1 ∧
      Cur b s0 a (BitVec.ofNat 64 m) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) (n - m))) t) ?_
    (n - 1) s2 ⟨by omega_using [hn], Nat.le_refl _, h2⟩) fun t ht => ⟨_, ht.congr hqs hw⟩
  rintro m t ⟨hm1, hm, ht⟩
  refine WP.seq (WP.mono (opMul (o := o) (x := o) (y := o) hq' ho List.mem_cons_self List.mem_cons_self ht)
    fun t1 h1 => ?_)
  have h1' : Cur b s0 a (BitVec.ofNat 64 m) (o :: qs)
      (upd v o (VG.Proof.X25519.sqn (v x) (n - (m - 1)))) t1 := by
    refine h1.congr (fun q hq => List.mem_cons_of_mem _ hq) fun q _ => ?_
    by_cases hqo : q = o
    · subst hqo
      simp only [upd_self]
      rw [show n - (m - 1) = (n - m) + 1 by omega_using [hm1, hm]]
      rfl
    · rw [upd_of_ne _ _ hqo, upd_of_ne _ _ hqo, upd_of_ne _ _ hqo]
  refine wp_subi (by decide) fun t2 u2 => WP.block_nil ?_
  have e1 : t2.gpr .t1 = BitVec.ofNat 64 (m - 1) := by
    rw [u2.gpr, h1'.t1, ofNat_sub_one hm1 (by omega_using [hn', hm])]
  have h2' : Cur b s0 a (BitVec.ofNat 64 (m - 1)) (o :: qs)
      (upd v o (VG.Proof.X25519.sqn (v x) (n - (m - 1)))) t2 :=
    ⟨h1'.ctx.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide),
      h1'.stp.trans (Stp.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide) u2.mem),
      by rw [u2.other _ (by decide), h1'.t2], e1, by rw [u2.mem]; exact h1'.slots⟩
  rw [eval_nonzero_ofNat t2 .t1 (by omega_using [hn', hm]) e1]
  by_cases hm0 : m - 1 = 0
  · refine .inl ⟨by simp [hm0], ?_⟩
    rw [show n - (m - 1) = n by omega_using [hm0], hm0] at h2'
    exact h2'
  · exact .inr ⟨by simp [hm0], m - 1, by omega_using [hm1], by omega_using [hm0], by omega_using [hm], h2'⟩

/-- The chain's slots: `z` at `Z2`, `x2` at `X2` and `t0`–`t3` at `A`–`D`. -/
private def cv (z x2 t0 t1 t2 t3 : Fe) (q : Nat) : Fe :=
  if q = Z2 then z else if q = X2 then x2 else if q = A then t0 else if q = B then t1 else if q = C then t2
  else t3

/-- **The inversion**: `[R] = [Z2]^(p-2)` by ref10's chain (`VG.Proof.X25519.invert`). -/
theorem invertChain_ok {a : BitVec 64} {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b [Z2, X2] v) (h0 : s.gpr .t2 = a) :
    WP isa invertChain s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b IQ (upd v R (VG.Proof.X25519.pw (v Z2) (P - 2))) := by
  have hR : R = 480 := rfl
  let z := v Z2
  let x2 := v X2
  have h : Cur b s a (s.gpr .t1) [Z2, X2] (cv z x2 0 0 0 0) s :=
    ⟨hc, Stp.refl _ _, h0, rfl, hS.congr fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl⟩
  unfold invertChain
  let t0 := z * z
  refine WP.seq (WP.mono (chainMul (o := A) (x := Z2) (y := Z2) (qs' := [A, Z2, X2]) (w := cv z x2 t0 0 0 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h) fun s1 h1 => ?_)
  let t1a := t0 * t0
  refine WP.seq (WP.mono (chainMul (o := B) (x := A) (y := A) (qs' := [B, A, Z2, X2])
    (w := cv z x2 t0 t1a 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h1)
    fun s2 h2 => ?_)
  let t1b := t1a * t1a
  refine WP.seq (WP.mono (chainMul (o := B) (x := B) (y := B) (qs' := [B, A, Z2, X2])
    (w := cv z x2 t0 t1b 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h2)
    fun s3 h3 => ?_)
  let t1c := z * t1b
  refine WP.seq (WP.mono (chainMul (o := B) (x := Z2) (y := B) (qs' := [B, A, Z2, X2])
    (w := cv z x2 t0 t1c 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h3)
    fun s4 h4 => ?_)
  let t0' := t0 * t1c
  refine WP.seq (WP.mono (chainMul (o := A) (x := A) (y := B) (qs' := [B, A, Z2, X2])
    (w := cv z x2 t0' t1c 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h4)
    fun s5 h5 => ?_)
  let t2a := t0' * t0'
  refine WP.seq (WP.mono (chainMul (o := C) (x := A) (y := A) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1c t2a 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h5)
    fun s6 h6 => ?_)
  let t1d := t1c * t2a
  refine WP.seq (WP.mono (chainMul (o := B) (x := B) (y := C) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1d t2a 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h6)
    fun s7 h7 => ?_)
  let t2b := VG.Proof.X25519.sqn t1d 5
  refine WP.seq (WP.mono (chainSqn (o := C) (x := B) (n := 5) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1d t2b 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h7) fun s8 ⟨_, h8⟩ => ?_)
  let t1e := t2b * t1d
  refine WP.seq (WP.mono (chainMul (o := B) (x := C) (y := B) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2b 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h8)
    fun s9 h9 => ?_)
  let t2c := VG.Proof.X25519.sqn t1e 10
  refine WP.seq (WP.mono (chainSqn (o := C) (x := B) (n := 10) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2c 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h9) fun s10 ⟨_, h10⟩ => ?_)
  let t2d := t2c * t1e
  refine WP.seq (WP.mono (chainMul (o := C) (x := C) (y := B) (qs' := [C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2d 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h10)
    fun s11 h11 => ?_)
  let t3a := VG.Proof.X25519.sqn t2d 20
  refine WP.seq (WP.mono (chainSqn (o := D) (x := C) (n := 20) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2d t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h11) fun s12 ⟨_, h12⟩ => ?_)
  let t2e := t3a * t2d
  refine WP.seq (WP.mono (chainMul (o := C) (x := D) (y := C) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2e t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h12)
    fun s13 h13 => ?_)
  let t2f := VG.Proof.X25519.sqn t2e 10
  refine WP.seq (WP.mono (chainSqn (o := C) (x := C) (n := 10) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1e t2f t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h13) fun s14 ⟨_, h14⟩ => ?_)
  let t1f := t2f * t1e
  refine WP.seq (WP.mono (chainMul (o := B) (x := C) (y := B) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2f t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h14)
    fun s15 h15 => ?_)
  let t2g := VG.Proof.X25519.sqn t1f 50
  refine WP.seq (WP.mono (chainSqn (o := C) (x := B) (n := 50) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2g t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h15) fun s16 ⟨_, h16⟩ => ?_)
  let t2h := t2g * t1f
  refine WP.seq (WP.mono (chainMul (o := C) (x := C) (y := B) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2h t3a) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h16)
    fun s17 h17 => ?_)
  let t3b := VG.Proof.X25519.sqn t2h 100
  refine WP.seq (WP.mono (chainSqn (o := D) (x := C) (n := 100) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2h t3b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h17) fun s18 ⟨_, h18⟩ => ?_)
  let t2i := t3b * t2h
  refine WP.seq (WP.mono (chainMul (o := C) (x := D) (y := C) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2i t3b) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h18)
    fun s19 h19 => ?_)
  let t2j := VG.Proof.X25519.sqn t2i 50
  refine WP.seq (WP.mono (chainSqn (o := C) (x := C) (n := 50) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1f t2j t3b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h19) fun s20 ⟨_, h20⟩ => ?_)
  let t1g := t2j * t1f
  refine WP.seq (WP.mono (chainMul (o := B) (x := C) (y := B) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1g t2j t3b) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h20)
    fun s21 h21 => ?_)
  let t1h := VG.Proof.X25519.sqn t1g 5
  refine WP.seq (WP.mono (chainSqn (o := B) (x := B) (n := 5) (qs' := [D, C, B, A, Z2, X2])
    (w := cv z x2 t0' t1h t2j t3b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h21) fun s22 ⟨_, h22⟩ => ?_)
  have hinv : t1h * t0' = VG.Proof.X25519.pw (v Z2) (P - 2) := by
    rw [← VG.Proof.X25519.pow_pw, ← VG.Proof.X25519.invert_eq]
    rfl
  refine WP.mono (chainMul (o := R) (x := B) (y := A) (qs' := IQ) (w := upd v R (VG.Proof.X25519.pw (v Z2) (P - 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ h22) fun s' h' =>
    ⟨h'.stp, h'.ctx, h'.slots⟩
  intro q hq
  simp only [IQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [upd_of_ne _ _ (by decide), upd_of_ne _ _ (by decide)]; rfl
  · rw [upd_self, upd_self]; exact hinv
  · rw [upd_of_ne _ _ (by decide), upd_of_ne _ _ (by decide)]; rfl

theorem lastSwap_ok {s : State} (hc : Ctx b s) {sw : Nat} (hsw : sw ≤ 1)
    (h0 : s.gpr .t2 = BitVec.ofNat 64 sw) {v : Nat → Fe} (hS : SlotsOk s.mem b LQ v) :
    WP isa (.block lastSwap) s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b LQ (swapV Z2 Z3 sw (swapV X2 X3 sw v)) := by
  simp only [lastSwap, mask, List.cons_append, List.nil_append]
  refine wp_li (by decide) fun s1 u1 => wp_sub fun s2 u2 => ?_
  have hr2 : Rest [.t0] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  have hc2 : Ctx b s2 := hc.of_rest hr2 (by decide)
  have e11 : s2.gpr .t0 = 0 - BitVec.ofNat 64 sw := by
    rw [u2.gpr, u1.gpr, u1.other _ (by decide), h0]; rfl
  have hm2 : s2.mem = s.mem := by rw [u2.mem, u1.mem]
  refine WP.append (cswapS (v := v) (qs := LQ) (by decide) (by decide) (by decide) (by decide) (by decide) hc2
    hsw e11 (by rw [hm2]; exact hS)) fun s3 ⟨hr3, hf3, hS3⟩ => ?_
  have hc3 : Ctx b s3 := hc2.of_rest hr3 (by decide)
  refine WP.mono (cswapS (by decide) (by decide) (by decide) (by decide) (by decide) hc3 hsw
    (by rw [hr3.gpr _ (by decide), e11]) hS3) fun s4 ⟨hr4, hf4, hS4⟩ =>
    ⟨⟨(hr2.mono (by decide)).trans ((hr3.mono (by decide)).trans (hr4.mono (by decide))),
      by rw [← hm2]; exact hf3.trans hf4⟩, hc3.of_rest hr4 (by decide), hS4⟩

end

theorem x25519_correct {s : State} (hp : XPre s) :
    WP isa x25519 s fun s' => x25519RISCV64.post s s' := by
  have hB : BITS = 608 := rfl
  have hsc_in : (⟨s.gpr .a1, 32⟩ : Region) ∈ s.rd ++ s.wr := by rw [hp.rd]; simp
  unfold x25519
  have hsub : Region.Sub ⟨wsBase s, 2048⟩ ⟨s.gpr .a3, 4096⟩ := by
    have := wsBase_sub s (o := 0) (n := 2048) (by decide)
    rwa [BitVec.add_zero] at this
  refine WP.seq (WP.mono (setup_ok hp) fun s1 ⟨hc1, hf1, hS1, hr1⟩ => ?_)
  refine WP.seq (WP.mono (bits_ok hc1 (hr1.gpr .a1 (by decide)) (by rw [hr1.rd, hr1.wr]; exact hsc_in)
    (hp.sc_ws.sub_right hsub)) fun s2 ⟨hc2, hr2, hf2, hb2⟩ => ?_)
  have hS2 := hS1.bits (by decide) hf2
  refine WP.seq (WP.mono (ladder_ok hc2 hb2 hS2) fun s3 ⟨hst3, hc3, h0, hS3⟩ => ?_)
  refine WP.seq (WP.mono (lastSwap_ok hc3 (ladderAfter_swap_le _ _ (by decide)) h0 hS3)
    fun s4 ⟨hst4, hc4, hS4⟩ => ?_)
  refine WP.seq (WP.mono (invertChain_ok hc4 (hS4.mono (by decide)) rfl) fun s5 ⟨hst5, hc5, hS5⟩ => ?_)
  refine WP.seq (WP.mono (mulS (o := X2) (x := X2) (y := R) (by decide) (by decide) (by decide)
    (by decide) hc5 hS5) fun s6 ⟨hr6, hf6, hS6⟩ => ?_)
  -- The registers and regions along the way.
  have hst6 : Stp (wsBase s) s2 s6 := hst3.trans (hst4.trans (hst5.trans ⟨hr6.mono (by decide), hf6⟩))
  have h3' : s6.gpr .a0 = s.gpr .a0 := by
    rw [hst6.rest.gpr _ (by decide), hr2.gpr _ (by decide), hr1.gpr _ (by decide)]
  have hwr6 : s6.wr = s.wr := by rw [hst6.rest.wr, hr2.wr, hr1.wr]
  have hc6 : Ctx (wsBase s) s6 := hc5.of_rest hr6 (by decide)
  refine WP.mono (freeze_ok hc6 h3' (by rw [hwr6, hp.wr]; simp) (hp.out_ws.sub_right hsub).symm)
    fun s7 ⟨hbytes, _, _⟩ => ?_
  -- The result.
  show bytesAt s7.mem _ 32 = _
  rw [hbytes, VG.Proof.X25519.x25519_eq]
  -- The scalar, as read by `bits`.
  have hk : bytesAt s1.mem (s.gpr .a1) 32 = bytesAt s.mem (s.gpr .a1) 32 :=
    bytesAt_frame hf1 fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.sc_ws
  rw [hk] at hS3 h0 hS4 hS5 hS6
  have e6 : FS s6.mem (wsBase s) X2 = _ := hS6 X2 (by decide)
  rw [← VG.Proof.X25519.toFe_val, ← VG.Proof.X25519.encodeUCoordinate_eq]
  change VG.Spec.X25519.encodeUCoordinate (FS s6.mem (wsBase s) X2) = _
  rw [e6]
  simp only [upd, swapV, ladV, sel, iteT, VG.Proof.X25519.invert_eq, VG.Proof.X25519.pow_pw, cswap_fst,
    uOf, X1, X2, Z2, X3, Z3, R, Nat.reduceEqDiff, ite_false]

end

section

open VG VG.RISCV64

theorem x25519_ok (s : State) (hs : x25519RISCV64.pre s) :
    ∃ t s', Exec isa Impl.X25519.RISCV64.R64.x25519 s t s' ∧ abiPreserved s s' ∧
      x25519RISCV64.post s s' := by
  obtain ⟨t, s', he, h, hk⟩ := WP.keep [.a1, .a2, .a3, .a4, .a5, .a6, .a7, .t0, .t1, .t2, .t3, .t4, .t5, .t6]
    (x25519_correct (XPre.of hs)) (by decide +kernel)
  exact ⟨t, s', he, abiPreserved_of_keep he hk (by decide) (by decide), h⟩

theorem x25519_ct' :
    ConstantTime isa x25519RISCV64.pre x25519RISCV64.pub Impl.X25519.RISCV64.R64.x25519 :=
  x25519_ct fun _ _ _ _ ⟨h3, h4, h5, h6, hsp⟩ => ⟨hsp, fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption⟩

/-- A state satisfying the precondition. -/
def x25519Sat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | .a3 => 0x4000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 32⟩, ⟨0x3000, 32⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x4000, 4096⟩]

theorem x25519_verified :
    Verified RISCV64.target Impl.X25519.RISCV64.R64.x25519 (Proof.X25519.x25519Contract RISCV64.abi) :=
  Verified.of_correct x25519_ok x25519_ct' (by
    contract_implies [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, Proof.X25519.RISCV64.x25519RISCV64,
      RISCV64.abi, RISCV64.argRegs] [Proof.X25519.RISCV64.R64.x25519Sat]
      using Proof.X25519.RISCV64.R64.x25519Sat)

end

end VG.Proof.X25519.RISCV64.R64

end

/-!
# `vg_x25519_base` on RISC-V, verified

The function meets `x25519BaseContract` under `abi.withConsts combConsts`
(the comb's table), with no stack: the proof against the contract's facts
by register (`baseC`: `baseR` without the table, and what the table adds),
which it implies (`consts_implies`), and a state satisfying it, with the
table at `0x100000`. Only the pointers and the table's address are public
(`x25519Base_ct`, by taint tracking: the scalar's digits select the table's
entries and the signs only by masks).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Base

open VG VG.RISCV64 VG.Impl.Ed25519.RISCV64 VG.Impl.X25519.RISCV64.Base
open VG.Proof.Ed25519.RISCV64

/-- `x25519BaseContract` by register, without the table: `out` in `a0`, `scalar` in `a1`,
`scratch` in `a2`. -/
def baseR : Contract isa where
  pre s :=
    let out : Region := ⟨s.gpr .a0, 32⟩
    let sc : Region := ⟨s.gpr .a1, 32⟩
    let ws : Region := ⟨s.gpr .a2, 8192⟩
    s.rd = [sc] ∧ s.wr = [out, ws] ∧ (s.gpr .a2).toNat % 8 = 0 ∧ out.Disjoint ws ∧ sc.Disjoint ws
  post s s' := Spec.Ed25519.bytesAt s'.mem (s.gpr .a0) 32 =
    Spec.X25519.x25519 (Spec.Ed25519.bytesAt s.mem (s.gpr .a1) 32) Spec.X25519.basePoint
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.sp = s₂.sp

/-- `baseR` with the comb's table (`abi.withConsts`). -/
def baseC : Contract isa where
  pre s := baseR.pre (stripConsts combConsts s) ∧ ConstsOk combConsts 0 s
  post := baseR.post
  pub s₁ s₂ := baseR.pub s₁ s₂ ∧ s₁.syms combSym = s₂.syms combSym

theorem base_ok' (s : State) (hs : baseC.pre s) :
    ∃ t s', Exec isa x25519Base s t s' ∧ abiPreserved s s' ∧ baseC.post s s' := by
  obtain ⟨⟨a, b, c, d, e⟩, hk⟩ := hs
  simp only [stripConsts_gpr, stripConsts_wr] at *
  obtain ⟨-, tal, tfit, words, twr, -⟩ := tbl_of_consts hk
  have hrd : s.rd = [⟨s.gpr .a1, 32⟩, TBL (s.syms combSym)] := rd_of_consts hk a
  obtain ⟨t, s', he, hg, hsp, hra, hq⟩ := x25519Base_ok
    ⟨hrd, b, c, d, e, tal, tfit, words, twr _ (by rw [b]; simp)⟩
  exact ⟨t, s', he, ⟨hg, hsp, hra⟩, hq⟩

theorem x25519Base_ct : ConstantTime isa baseC.pre baseC.pub x25519Base :=
  VG.Taint.constantTime (A := taintSym [combSym]) (Taint.ofRegs [.a0, .a1, .a2])
    (fun _ _ _ _ ⟨⟨h0, h1, h2, hsp⟩, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2⟩, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩)
    (by taint_decide)

/-- A state satisfying the precondition, without the table. -/
def baseSat : State where
  gpr r := match r with | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x4000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 32⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x4000, 8192⟩]

theorem baseR_implies : baseR.Implies (Spec.X25519.x25519BaseContract RISCV64.abi) := by
  contract_implies [Spec.X25519.x25519BaseContract, Spec.X25519.x25519BaseSig, baseR,
    RISCV64.abi, RISCV64.argRegs] [baseSat] using baseSat

/-- The comb's table at `0x100000`. -/
@[irreducible] def tblMem : Mem := constMem 0x100000 combWords

theorem tblMem_held : ∀ i < combWords.length,
    tblMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0 := by
  have h := constMem_held 0x100000 combWords (by rw [combWords_length]; decide)
  unfold tblMem
  exact h

/-- `baseSat` with the table. -/
def baseSatC : State :=
  { baseSat with mem := tblMem, rd := baseSat.rd ++ [⟨0x100000, 49152⟩], syms := fun _ => 0x100000 }

theorem baseC_sat : (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts combConsts)).pre baseSatC := by
  have hl := combWords_length
  have held := tblMem_held
  change (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts [(combSym, combWords)])).pre baseSatC
  generalize combWords = W' at hl held ⊢
  generalize e : baseSatC = s
  sig_pre [Spec.X25519.x25519BaseContract, Spec.X25519.x25519BaseSig, RISCV64.abi, RISCV64.argRegs,
    Abi.withConsts, Abi.constRegions_cons, Abi.constRegions_nil, Abi.constsHeld, stackBelow]
  subst e
  rw [hl]
  repeat' apply And.intro
  all_goals first
    | exact fun i hi => held i (by rw [hl]; exact hi)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro r hr
       change r ∈ [(⟨0x1000, 32⟩ : Region), ⟨0x4000, 8192⟩] at hr
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

theorem x25519Base_verified :
    Verified RISCV64.target x25519Base (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts combConsts)) :=
  Verified.of_correct base_ok' x25519Base_ct
    (consts_implies (kR := baseR) baseR_implies (fun _ _ h => h) (fun _ _ h => h) ⟨baseSatC, baseC_sat⟩)

end VG.Proof.X25519.RISCV64.Base

end

/-!
# X25519 exchange, with RFC 7748's check, on RISC-V

Untrusted: everything here is checked by Lean. `vg_x25519` is a callee of
`Impl.Xdh.RISCV64.exchange` (`callee`) by its shared contract, so
`vg_x25519_exchange`, which calls it and checks its result
(`Proof/Xdh/RISCV64.lean`), is `Verified` against its shared contract, with
the 16 bytes of stack its frame uses (`exchange_verified`).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Exchange

open VG VG.RISCV64 VG.Proof.Xdh.RISCV64

theorem callee : Callee 32 4096 Spec.X25519.x25519 Impl.X25519.RISCV64.R64.x25519
    (Proof.X25519.x25519Contract RISCV64.abi) where
  hv := Proof.X25519.RISCV64.R64.x25519_verified.1
  hct := Proof.X25519.RISCV64.R64.x25519_verified.2.1
  pre s h := by
    obtain ⟨rd, wr, d1, d2, d3, d4, d5, b0, b1, b2, b3, al3, al⟩ := h
    sig_pre [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs, List.getD]
    sig_and_intros
    all_goals first
      | with_reducible assumption
      | trivial
      | omega
      | exact Region.Disjoint.symm ‹_›
  post s s' h := by
    sig_post [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs] at h
    exact h
  pub s₁ s₂ h := by
    obtain ⟨q0, q1, q2, q3, qsp⟩ := h
    sig_pub [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_and_intros
    all_goals first | with_reducible assumption | trivial
  nf := by lit_decide

theorem exchange_verified :
    Verified RISCV64.target (Impl.Xdh.RISCV64.exchange "vg_x25519" Impl.X25519.RISCV64.R64.x25519 32)
      (Spec.X25519.exchangeContract RISCV64.abi 16) :=
  Verified.of_correct (k := exContract 32 4096 Spec.X25519.x25519) (exchange_correct callee (by decide))
    (exchange_ct callee ⟨_, by taint_decide⟩) (by
      contract_implies [Spec.X25519.exchangeContract, Spec.X25519.exchangeSig, Proof.X25519.x25519Sig,
        exContract, ExPre, CallPre, ExPost, Pub, RISCV64.abi, RISCV64.argRegs]
        [Proof.X25519.RISCV64.R64.x25519Sat] using Proof.X25519.RISCV64.R64.x25519Sat)

end VG.Proof.X25519.RISCV64.Exchange

end

/-!
# X25519 on RISC-V, without secret residue

`vg_x25519_base` and `vg_x25519_exchange` as emitted (`Impl.X25519.RISCV64.Fn`), each
followed by `Impl.Scrub.RISCV64.scrubTail`, which clears the caller-saved registers and the
stack its frames used: the theorems their registrations bind
(`RISCV64.Scrub.verifiedScrubbedAll`). Their postconditions read the memory on return only
within `out` (`RISCV64.Scrub.PostOut`), as on x86-64 (`Proof/X25519/X86_64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub

/-! ## Postconditions -/

/-- The 32 bytes at `o` read the memory only within `⟨o, n⟩`, for `32 ≤ n`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} (hn : 32 ≤ n)
    (h : ∀ a, Region.Contains ⟨o, n⟩ a 1 → m₁ a = m₂ a) :
    Spec.X25519.bytesAt m₂ o 32 = Spec.X25519.bytesAt m₁ o 32 := by
  simp only [Spec.X25519.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (Offset.contains_base _ (by omega_using [hn, this]) (by omega_using [this]))).symm

theorem baseOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts cs) stack) (Spec.X25519.x25519BaseSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.x25519BaseSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h

theorem exchangeOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.exchangeContract (RISCV64.abi.withConsts cs) stack) (Spec.X25519.exchangeSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨u, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _ ∧ _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h

/-! ## The functions as emitted -/

/-- `vg_x25519_exchange` as emitted (`Impl.X25519.RISCV64.Fn.exchange`) meets its contract in
constant time and returns without secret residue: the theorem its registration binds. -/
theorem exchange_scrubbed :
    VerifiedScrubbed target Impl.X25519.RISCV64.Fn.exchange
      (Spec.X25519.exchangeContract RISCV64.abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.X25519.exchangeApi) (W := 16)
    { code := Impl.Xdh.RISCV64.exchange "vg_x25519" Impl.X25519.RISCV64.R64.x25519 32
      verified := Proof.X25519.RISCV64.Exchange.exchange_verified }
    (exchangeOut [] _) (by lit_decide)

/-- `vg_x25519_base` as emitted (`Impl.X25519.RISCV64.Fn.base`) meets its contract in constant
time and returns without secret residue: the theorem its registration binds. -/
theorem base_scrubbed :
    VerifiedScrubbed target Impl.X25519.RISCV64.Fn.base
      (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts Impl.Ed25519.RISCV64.combConsts)) 0 :=
  verifiedScrubbedAll (api := Spec.X25519.x25519BaseApi) (W := 0)
    { code := Impl.X25519.RISCV64.Base.x25519Base
      verified := Proof.X25519.RISCV64.Base.x25519Base_verified }
    (baseOut Impl.Ed25519.RISCV64.combConsts 0) (by lit_decide)

end VG.Proof.X25519.RISCV64.Scrub
