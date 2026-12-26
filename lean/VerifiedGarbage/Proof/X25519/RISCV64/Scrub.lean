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
public import VerifiedGarbage.Proof.X25519.RISCV64.R64.Reduce
public import VerifiedGarbage.Proof.X448.RISCV64.R64.Basic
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
import VerifiedGarbage.Proof.X25519.RISCV64.R64.Mul
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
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
open VG.Impl.X25519.RISCV64 (X1 X2 Z2 X3 Z3 A B C D AA ACC BITS one)
open VG.Impl.X448.RISCV64.R64 (w)
open VG.Proof.X448.RISCV64.R64 (clob64 dw ew dw_write_self dw_write_other al8)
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

/-! ### The chain's loop

Each step reads its byte of `chainWord` from `t2` (`cw j` before step `j`): `cN j` squarings of
`[B]` counted by `t1`, its multiplier `[cM j]`, copied to `AA` first, and the slot `cS j` its
result is copied to. -/

/-- Step `j`'s byte. -/
def cb (j : Nat) : Nat := chainWord / 2 ^ (8 * j) % 256

/-- Step `j`'s multiplier. -/
def cM (j : Nat) : Nat := 32 * (cb j / 32 % 4) + A

/-- The slot step `j` copies its result to. -/
def cS (j : Nat) : Nat := 32 * (cb j / 128 % 2) + C

/-- Step `j`'s squarings. -/
def cN (j : Nat) : Nat := 5 * (cb j % 32)

/-- `t2` before step `j`. -/
def cw (j : Nat) : BitVec 64 := BitVec.ofNat 64 (chainWord / 2 ^ (8 * j))

/-- The elements after step `j` from `v`. -/
def stepV (j : Nat) (v : Nat → Fe) : Nat → Fe :=
  upd (upd (upd v AA (v (cM j))) B (VG.Proof.X25519.sqn (v B) (cN j) * v (cM j))) (cS j)
    (VG.Proof.X25519.sqn (v B) (cN j) * v (cM j))

/-- The elements after the first `j` steps from `v`. -/
def runV (v : Nat → Fe) : Nat → Nat → Fe
  | 0 => v
  | j + 1 => stepV j (runV v j)

/-- The loop's slots. -/
abbrev CQ : List Nat := [B, C, D, AA, A, Z2, X2]

/-- What the steps read of their bytes. -/
theorem chain_facts : ∀ j < 8,
    (cw j >>> 5 &&& BitVec.ofInt 64 3) <<< 5 = BitVec.ofNat 64 (32 * (cb j / 32 % 4)) ∧
    (cw j &&& BitVec.ofInt 64 31) + (cw j &&& BitVec.ofInt 64 31) <<< 2 = BitVec.ofNat 64 (cN j) ∧
    (cw j >>> 7 &&& BitVec.ofInt 64 1) <<< 5 = BitVec.ofNat 64 (32 * (cb j / 128 % 2)) ∧
    cw j >>> 8 = cw (j + 1) ∧ (cw (j + 1) != 0) = decide (j + 1 < 8) ∧
    1 ≤ cN j ∧ cN j ≤ 255 ∧ cM j ∈ CQ ∧ cM j ≠ AA ∧ cM j + 32 ≤ 2048 ∧ cM j % 8 = 0 ∧ cS j ∈ CQ ∧
    Sep8 (cS j) CQ = true ∧ cS j + 32 ≤ ACC ∧ cS j ≠ AA := by
  decide

theorem cw_zero : sext32 (BitVec.ofNat 32 (chainWord / 2 ^ 32)) <<< 32 +
    sext32 (BitVec.ofNat 32 (chainWord % 2 ^ 32)) = cw 0 := by
  decide

/-- `ld4P o` from `t0 = b + d`: the element at `d + o` into `w 0`–`w 3`. -/
theorem ld4P_ok {d o : Nat} (hd : d + o + 32 ≤ 2048) (hd8 : (d + o) % 8 = 0) {s : State}
    (hc : Ctx b s) (ht : s.gpr .t0 = b + BitVec.ofNat 64 d) :
    WP isa (.block (ld4P o)) s fun s' =>
      rw4 s' = V s.mem b (d + o) ∧ Rest clob64 s s' ∧ s'.mem = s.mem := by
  have ha : ∀ k, s.gpr .t0 + BitVec.ofNat 64 (o + k) = b + BitVec.ofNat 64 (d + o + k) := fun k => by
    rw [ht, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have ha0 : s.gpr .t0 + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (d + o) := by
    simpa using ha 0
  unfold ld4P
  refine wp_ld (by omega_using [hd]) ha0 (al8 hc.al hd8) (hc.inR (by omega_using [hd])) fun s1 u1 => ?_
  have hr1 : Rest [w 0, w 1, w 2, w 3] s s1 := u1.rest (by decide)
  refine wp_ld (by omega_using [hd]) (by rw [hr1.gpr _ (by decide)]; exact ha 8)
    (al8 hc.al (by omega_using [hd8])) ((hc.of_rest hr1 (by decide)).inR (by omega_using [hd])) fun s2 u2 => ?_
  have hr2 : Rest [w 0, w 1, w 2, w 3] s s2 := hr1.trans (u2.rest (by decide))
  refine wp_ld (by omega_using [hd]) (by rw [hr2.gpr _ (by decide)]; exact ha 16)
    (al8 hc.al (by omega_using [hd8])) ((hc.of_rest hr2 (by decide)).inR (by omega_using [hd])) fun s3 u3 => ?_
  have hr3 : Rest [w 0, w 1, w 2, w 3] s s3 := hr2.trans (u3.rest (by decide))
  refine wp_ld (by omega_using [hd]) (by rw [hr3.gpr _ (by decide)]; exact ha 24)
    (al8 hc.al (by omega_using [hd8])) ((hc.of_rest hr3 (by decide)).inR (by omega_using [hd])) fun s4 u4 => ?_
  have hr4 : Rest [w 0, w 1, w 2, w 3] s s4 := hr3.trans (u4.rest (by decide))
  have hm : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  refine WP.block_nil ⟨?_, hr4.mono (by decide), hm⟩
  rw [V_eq4]
  simp only [rw4, val4, ew]
  rw [u4.other _ (by decide), u4.other _ (by decide), u4.other _ (by decide), u4.gpr,
    u3.other _ (by decide), u3.other _ (by decide), u3.gpr, u2.other _ (by decide), u2.gpr, u1.gpr,
    u3.mem, u2.mem, u1.mem]
  simp only [dw, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul]

/-- `st4P o` to `t0 = b + d`: the words `w 0`–`w 3` the element at `d + o`. -/
theorem st4P_ok {d o : Nat} (hd : d + o + 32 ≤ 2048) (hd8 : (d + o) % 8 = 0) {s : State}
    (hc : Ctx b s) (ht : s.gpr .t0 = b + BitVec.ofNat 64 d) :
    WP isa (.block (st4P o)) s fun s' => Ctx b s' ∧ Rest [] s s' ∧
      Frame [⟨b + BitVec.ofNat 64 (d + o), 32⟩] s.mem s'.mem ∧ V s'.mem b (d + o) = rw4 s := by
  have ha : ∀ k, s.gpr .t0 + BitVec.ofNat 64 (o + k) = b + BitVec.ofNat 64 (d + o + k) := fun k => by
    rw [ht, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have ha0 : s.gpr .t0 + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (d + o) := by
    simpa using ha 0
  unfold st4P
  refine wp_sd (by omega_using [hd]) ha0 (al8 hc.al hd8) (hc.inW (by omega_using [hd])) fun s1 u1 => ?_
  refine wp_sd (by omega_using [hd]) (by rw [u1.gpr]; exact ha 8) (al8 hc.al (by omega_using [hd8]))
    (by rw [u1.wr]; exact hc.inW (by omega_using [hd])) fun s2 u2 => ?_
  refine wp_sd (by omega_using [hd]) (by rw [u2.gpr, u1.gpr]; exact ha 16) (al8 hc.al (by omega_using [hd8]))
    (by rw [u2.wr, u1.wr]; exact hc.inW (by omega_using [hd])) fun s3 u3 => ?_
  refine wp_sd (by omega_using [hd]) (by rw [u3.gpr, u2.gpr, u1.gpr]; exact ha 24)
    (al8 hc.al (by omega_using [hd8])) (by rw [u3.wr, u2.wr, u1.wr]; exact hc.inW (by omega_using [hd]))
    fun s4 u4 => ?_
  have hg : s4.gpr = s.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  have hw : s4.wr = s.wr := by rw [u4.wr, u3.wr, u2.wr, u1.wr]
  refine WP.block_nil ⟨⟨by rw [hg, hc.a3], hc.al, by rw [hw]; exact hc.wr⟩,
    ⟨fun r _ => by rw [hg], by rw [u4.rd, u3.rd, u2.rd, u1.rd], hw, by rw [u4.sp, u3.sp, u2.sp, u1.sp]⟩,
    ?_, ?_⟩
  · rw [u4.mem, u3.mem, u2.mem, u1.mem]
    have hct : ∀ e, d + o ≤ e → e + 8 ≤ d + o + 32 →
        (⟨b + BitVec.ofNat 64 (d + o), 32⟩ : Region).Contains (b + BitVec.ofNat 64 e) 8 := fun e h1 h2 =>
      Offset.contains b h1 h2 (by omega_using [hd])
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hct _ (Nat.le_refl _) (by omega_using []))).writeW
      (List.mem_singleton_self _) _ (hct _ (by omega_using []) (by omega_using [])) |>.writeW (List.mem_singleton_self _) _
      (hct _ (by omega_using []) (by omega_using []))).writeW (List.mem_singleton_self _) _
      (hct _ (by omega_using []) (by omega_using []))
  · have hl : d + o + 32 ≤ 2 ^ 64 := by omega_using [hd]
    rw [V_eq4]
    simp only [rw4, val4, ew, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul]
    rw [u4.mem, u3.mem, u2.mem, u1.mem, u3.gpr, u2.gpr, u1.gpr]
    rw [dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
      dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
      dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self,
      dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
      dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self,
      dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self,
      dw_write_self]

/-- `chainHead` at step `j`: `[cM j]` copied to `AA`, and `cN j` into `t1`. -/
theorem chainHead_ok {s0 : State} {j : Nat} (hj : j < 8) {c : BitVec 64} {v : Nat → Fe} {s : State}
    (h : Cur b s0 (cw j) c CQ v s) :
    WP isa (.block chainHead) s
      (Cur b s0 (cw j) (BitVec.ofNat 64 (cN j)) CQ (upd v AA (v (cM j)))) := by
  obtain ⟨f1, f2, -, -, -, -, -, fM, -, fM1, fM2, -⟩ := chain_facts j hj
  unfold chainHead
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_srl (by decide) fun s1 u1 => wp_andi (by decide) fun s2 u2 => wp_sll (by decide) fun s3 u3 =>
    wp_add fun s4 u4 => ?_
  have hr4 : Rest [.t0] s s4 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans (u4.rest (by decide))))
  have hc4 : Ctx b s4 := h.ctx.of_rest hr4 (by decide)
  have hm4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  have hM : 32 * (cb j / 32 % 4) + A = cM j := rfl
  have ht4 : s4.gpr .t0 = b + BitVec.ofNat 64 (32 * (cb j / 32 % 4)) := by
    rw [u4.gpr, u3.other _ (by decide), u2.other _ (by decide), u1.other _ (by decide), h.ctx.a3, u3.gpr,
      u2.gpr, u1.gpr, h.t2, f1]
  refine WP.append (ld4P_ok (o := A) (by rw [hM]; exact fM1) (by rw [hM]; exact fM2) hc4 ht4)
    fun s5 ⟨h5, hr5, hm5⟩ => ?_
  have hc5 : Ctx b s5 := hc4.of_rest hr5 (by decide)
  refine WP.append (st4_ok (o := AA) (by decide) (by decide) hc5) fun s6 ⟨hc6, hr6, hf6, hv6⟩ => ?_
  refine wp_andi (by decide) fun s7 u7 => wp_sll (by decide) fun s8 u8 => wp_add fun s9 u9 => WP.block_nil ?_
  have hr9 : Rest [.t1, .t0] s6 s9 :=
    (u7.rest (by decide)).trans ((u8.rest (by decide)).trans (u9.rest (by decide)))
  have hm9 : s9.mem = s6.mem := by rw [u9.mem, u8.mem, u7.mem]
  have e2 : s6.gpr .t2 = cw j := by
    rw [hr6.gpr _ (by decide), hr5.gpr _ (by decide), hr4.gpr _ (by decide), h.t2]
  refine ⟨hc6.of_rest hr9 (by decide), h.stp.trans ⟨((hr4.mono (by decide)).trans ((hr5.mono (by decide)).trans
      ((hr6.mono (by decide)).trans (hr9.mono (by decide))))), ?_⟩, ?_, ?_, ?_⟩
  · rw [hm9, ← hm4, ← hm5]
    exact frame_FA (by decide) (frame_o hf6)
  · rw [hr9.gpr _ (by decide), e2]
  · rw [u9.gpr, u8.gpr, u8.other _ (by decide), u7.gpr, e2, f2]
  · intro q hq
    rw [hm9]
    by_cases hqo : q = AA
    · subst hqo
      rw [upd_self, FS, hv6, h5, hm4, hM, ← h.slots _ fM]
      rfl
    · rw [upd_of_ne _ _ hqo]
      exact slots_after (by decide) (by decide) (frame_o hf6) (by rw [hm5, hm4]; exact h.slots) hq hqo

/-- `chainTail` at step `j`: `[B]` copied to `cS j`, and `t2` to step `j + 1`'s. -/
theorem chainTail_ok {s0 : State} {j : Nat} (hj : j < 8) {c : BitVec 64} {v : Nat → Fe} {s : State}
    (h : Cur b s0 (cw j) c CQ v s) :
    WP isa (.block chainTail) s (Cur b s0 (cw (j + 1)) c CQ (upd v (cS j) (v B))) := by
  obtain ⟨-, -, f3, f4, -, -, -, -, -, -, -, fS, fS8, fS1, -⟩ := chain_facts j hj
  have hA : ACC = 544 := rfl
  have hS : 32 * (cb j / 128 % 2) + C = cS j := rfl
  unfold chainTail
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine WP.append (ld4_ok (o := B) (by decide) (by decide) h.ctx) fun s1 ⟨h1, hr1, hm1⟩ => ?_
  refine wp_srl (by decide) fun s2 u2 => wp_andi (by decide) fun s3 u3 => wp_sll (by decide) fun s4 u4 =>
    wp_add fun s5 u5 => ?_
  have hr5 : Rest [.t0] s1 s5 :=
    (u2.rest (by decide)).trans ((u3.rest (by decide)).trans ((u4.rest (by decide)).trans (u5.rest (by decide))))
  have hc5 : Ctx b s5 := (h.ctx.of_rest hr1 (by decide)).of_rest hr5 (by decide)
  have hm5 : s5.mem = s.mem := by rw [u5.mem, u4.mem, u3.mem, u2.mem, hm1]
  have e1 : s1.gpr .t2 = cw j := by rw [hr1.gpr _ (by decide), h.t2]
  have ht5 : s5.gpr .t0 = b + BitVec.ofNat 64 (32 * (cb j / 128 % 2)) := by
    rw [u5.gpr, u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide),
      hr1.gpr _ (by decide), h.ctx.a3, u4.gpr, u3.gpr, u2.gpr, e1, f3]
  refine WP.append (st4P_ok (d := 32 * (cb j / 128 % 2)) (o := C) (by rw [hS]; omega_using [fS1, hA])
    (by rw [hS]; exact sep8_o fS8) hc5 ht5) fun s6 ⟨hc6, hr6, hf6, hv6⟩ => ?_
  refine wp_srl (by decide) fun s7 u7 => WP.block_nil ?_
  have hm7 : s7.mem = s6.mem := u7.mem
  have e2 : s6.gpr .t2 = cw j := by
    rw [hr6.gpr _ (by decide), hr5.gpr _ (by decide), e1]
  rw [hS] at hf6 hv6
  refine ⟨hc6.of_rest (u7.rest (ws := [.t2]) (by decide)) (by decide), h.stp.trans ⟨((hr1.mono (by decide)).trans
      ((hr5.mono (by decide)).trans ((hr6.mono (by decide)).trans (u7.rest (by decide))))), ?_⟩, ?_, ?_, ?_⟩
  · rw [hm7, ← hm5]
    exact frame_FA fS1 (frame_o hf6)
  · rw [u7.gpr, e2, f4]
  · rw [u7.other _ (by decide), hr6.gpr _ (by decide), hr5.gpr _ (by decide), hr1.gpr _ (by decide), h.t1]
  · intro q hq
    rw [hm7]
    by_cases hqo : q = cS j
    · subst hqo
      rw [upd_self, FS, hv6]
      have e5 : rw4 s5 = V s.mem b B := by
        rw [rw4, V_eq4]
        refine val4_congr fun i hi => ?_
        rw [hr5.gpr _ (by revert i; decide), h1 i hi]
      rw [e5, ← h.slots B (by decide)]
      rfl
    · rw [upd_of_ne _ _ hqo]
      exact slots_after (sep8_sep1 fS8) fS1 (frame_o hf6) (by rw [hm5]; exact h.slots) hq hqo

/-- The squarings of a step: `[B]` squared `n` times, `t1` counting down to 0. -/
theorem sqLoop_ok {s0 : State} {a : BitVec 64} {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255) {v : Nat → Fe}
    {s : State} (h : Cur b s0 a (BitVec.ofNat 64 n) CQ v s) :
    WP isa (.loop (.seq (mul B B B) (.block [.addi .t1 .t1 (-1)])) (.nonzero .t1)) s
      (Cur b s0 a (BitVec.ofNat 64 0) CQ (upd v B (VG.Proof.X25519.sqn (v B) n))) := by
  refine WP.loop (M := isa)
    (fun m t => 1 ≤ m ∧ m ≤ n ∧ Cur b s0 a (BitVec.ofNat 64 m) CQ (upd v B (VG.Proof.X25519.sqn (v B) (n - m))) t)
    ?_ n s ⟨hn, Nat.le_refl _, h.congr (fun q hq => hq) fun q _ => by
      rw [Nat.sub_self]; by_cases hq : q = B
      · subst hq; rw [upd_self]; rfl
      · rw [upd_of_ne _ _ hq]⟩
  rintro m t ⟨hm1, hm, ht⟩
  refine WP.seq (WP.mono (opMul (o := B) (x := B) (y := B) (by decide) (by decide) (by decide) (by decide) ht)
    fun t1 h1 => ?_)
  have h1' : Cur b s0 a (BitVec.ofNat 64 m) CQ (upd v B (VG.Proof.X25519.sqn (v B) (n - (m - 1)))) t1 := by
    refine h1.congr (fun q hq => List.mem_cons_of_mem _ hq) fun q _ => ?_
    by_cases hqo : q = B
    · subst hqo
      simp only [upd_self]
      rw [show n - (m - 1) = (n - m) + 1 by omega_using [hm1, hm]]
      rfl
    · rw [upd_of_ne _ _ hqo, upd_of_ne _ _ hqo, upd_of_ne _ _ hqo]
  refine wp_subi (by decide) fun t2 u2 => WP.block_nil ?_
  have e1 : t2.gpr .t1 = BitVec.ofNat 64 (m - 1) := by
    rw [u2.gpr, h1'.t1, ofNat_sub_one hm1 (by omega_using [hn', hm])]
  have h2' : Cur b s0 a (BitVec.ofNat 64 (m - 1)) CQ (upd v B (VG.Proof.X25519.sqn (v B) (n - (m - 1)))) t2 :=
    ⟨h1'.ctx.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide),
      h1'.stp.trans (Stp.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide) u2.mem),
      by rw [u2.other _ (by decide), h1'.t2], e1, by rw [u2.mem]; exact h1'.slots⟩
  rw [eval_nonzero_ofNat t2 .t1 (by omega_using [hn', hm]) e1]
  by_cases hm0 : m - 1 = 0
  · refine .inl ⟨by simp [hm0], ?_⟩
    rw [show n - (m - 1) = n by omega_using [hm0], hm0] at h2'
    exact h2'
  · exact .inr ⟨by simp [hm0], m - 1, by omega_using [hm1], by omega_using [hm0], by omega_using [hm], h2'⟩

/-- Step `j` of the loop. -/
theorem chainStep_ok {s0 : State} {j : Nat} (hj : j < 8) {c : BitVec 64} {v : Nat → Fe} {s : State}
    (h : Cur b s0 (cw j) c CQ v s) :
    WP isa chainStep s fun s' => ∃ c', Cur b s0 (cw (j + 1)) c' CQ (stepV j v) s' := by
  obtain ⟨-, -, -, -, -, fN1, fN2, fM, fMA, -⟩ := chain_facts j hj
  unfold chainStep
  refine WP.seq (WP.mono (chainHead_ok hj h) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (sqLoop_ok fN1 fN2 h1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (opMul (o := B) (x := B) (y := AA) (by decide) (by decide) (by decide) (by decide) h2)
    fun s3 h3 => ?_)
  refine WP.mono (chainTail_ok hj (h3.congr (fun q hq => List.mem_cons_of_mem _ hq) fun _ _ => rfl))
    fun s4 h4 => ⟨_, h4.congr (fun q hq => hq) fun q _ => ?_⟩
  have eB : (upd v AA (v (cM j))) B = v B := upd_of_ne _ _ (by decide)
  have eA : upd (upd v AA (v (cM j))) B (VG.Proof.X25519.sqn (v B) (cN j)) AA = v (cM j) := by
    rw [upd_of_ne _ _ (by decide), upd_self]
  rw [eB]
  simp only [stepV]
  by_cases hS : q = cS j
  · rw [hS, upd_self, upd_self, upd_self, upd_self, eA]
  · rw [upd_of_ne _ _ hS, upd_of_ne _ _ hS]
    by_cases hB : q = B
    · rw [hB, upd_self, upd_self, upd_self, eA]
    · rw [upd_of_ne _ _ hB, upd_of_ne _ _ hB, upd_of_ne _ _ hB]

/-- The loop: the eight steps. -/
theorem chainLoop_ok {s0 : State} {c : BitVec 64} {v : Nat → Fe} {s : State}
    (h : Cur b s0 (cw 0) c CQ v s) :
    WP isa (.loop chainStep (.nonzero .t2)) s fun s' => ∃ c', Cur b s0 (cw 8) c' CQ (runV v 8) s' := by
  refine WP.loop (M := isa) (fun m t => 1 ≤ m ∧ m ≤ 8 ∧ ∃ c', Cur b s0 (cw (8 - m)) c' CQ (runV v (8 - m)) t)
    ?_ 8 s ⟨by decide, Nat.le_refl _, c, by rw [Nat.sub_self]; exact h⟩
  rintro m t ⟨hm1, hm, c', ht⟩
  have hj : 8 - m < 8 := by omega_using [hm1]
  refine WP.mono (chainStep_ok hj ht) fun t' ⟨c'', h'⟩ => ?_
  obtain ⟨-, -, -, -, f5, -⟩ := chain_facts (8 - m) hj
  rw [eval_nonzero, h'.t2, f5]
  by_cases hm0 : m = 1
  · subst hm0
    exact .inl ⟨rfl, c'', h'⟩
  · refine .inr ⟨by simp only [decide_eq_true_eq, Option.some.injEq]; omega_using [hm1, hm0], m - 1,
      by omega_using [hm1], by omega_using [hm1, hm0], by omega_using [hm], c'', ?_⟩
    rw [show 8 - (m - 1) = 8 - m + 1 by omega_using [hm1, hm0, hm]]
    exact h'

/-- `chainInit`: `chainWord` into `t2`. -/
theorem chainInit_ok {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe} {s : State}
    (h : Cur b s0 a c qs v s) :
    WP isa (.block chainInit) s fun s' => ∃ c', Cur b s0 (cw 0) c' qs v s' := by
  unfold chainInit
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.append (VG.RISCV64.ByteLoad.li32_ok _) fun s1 e1 => ?_
  have u1 : Upd s s1 .t2 _ := e1 ▸ Upd.write _ _ _
  refine wp_sll (by decide) fun s2 u2 => ?_
  refine WP.append (VG.RISCV64.ByteLoad.li32_ok _) fun s3 e3 => ?_
  have u3 : Upd s2 s3 .t1 _ := e3 ▸ Upd.write _ _ _
  refine wp_add fun s4 u4 => WP.block_nil ?_
  have hr : Rest [.t2, .t1] s s4 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans (u4.rest (by decide))))
  have hm : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  refine ⟨_, h.ctx.of_rest hr (by decide), h.stp.trans (Stp.of_rest hr (by decide) hm), ?_, rfl,
    by rw [hm]; exact h.slots⟩
  rw [u4.gpr, u3.other _ (by decide), u3.gpr, u2.gpr, u1.gpr, cw_zero]

theorem chain_params : cM 0 = B ∧ cS 0 = C ∧ cN 0 = 5 ∧ cM 1 = B ∧ cS 1 = D ∧ cN 1 = 10 ∧
    cM 2 = B ∧ cS 2 = D ∧ cN 2 = 20 ∧ cM 3 = C ∧ cS 3 = C ∧ cN 3 = 10 ∧ cM 4 = B ∧ cS 4 = D ∧
    cN 4 = 50 ∧ cM 5 = B ∧ cS 5 = D ∧ cN 5 = 100 ∧ cM 6 = C ∧ cS 6 = D ∧ cN 6 = 50 ∧ cM 7 = A ∧
    cS 7 = D ∧ cN 7 = 5 := by
  decide

/-- The loop leaves the slots other than `AA`, `B`, `C` and `D`. -/
theorem runV_other (v : Nat → Fe) {q : Nat} (h1 : q ≠ AA) (h2 : q ≠ B) (h3 : q ≠ C) (h4 : q ≠ D) :
    ∀ j, runV v j q = v q
  | 0 => rfl
  | j + 1 => by
    have hS : q ≠ cS j := by
      have hC : C = 224 := rfl
      have hD : D = 256 := rfl
      simp only [cS]
      omega_using [h3, h4, hC, hD]
    simp only [runV, stepV]
    rw [upd_of_ne _ _ hS, upd_of_ne _ _ h2, upd_of_ne _ _ h1]
    exact runV_other v h1 h2 h3 h4 j

/-- The loop's result: ref10's chain from `z^(2^5 - 1)` at `B`, with `z^11` at `A`. -/
theorem runV_B (v : Nat → Fe) : runV v 8 B =
    let x10 := VG.Proof.X25519.sqn (v B) 5 * v B
    let x20 := VG.Proof.X25519.sqn x10 10 * x10
    let x40 := VG.Proof.X25519.sqn x20 20 * x20
    let x50 := VG.Proof.X25519.sqn x40 10 * x10
    let x100 := VG.Proof.X25519.sqn x50 50 * x50
    let x200 := VG.Proof.X25519.sqn x100 100 * x100
    let x250 := VG.Proof.X25519.sqn x200 50 * x50
    VG.Proof.X25519.sqn x250 5 * v A := by
  obtain ⟨m0, s0, n0, m1, s1, n1, m2, s2, n2, m3, s3, n3, m4, s4, n4, m5, s5, n5, m6, s6, n6, m7, s7, n7⟩ :=
    chain_params
  simp only [runV, stepV, m0, s0, n0, m1, s1, n1, m2, s2, n2, m3, s3, n3, m4, s4, n4, m5, s5, n5, m6, s6, n6,
    m7, s7, n7, upd, A, B, C, D, AA, Nat.reduceEqDiff, ↓reduceIte]


/-- The chain's slots: `z` at `Z2`, `x2` at `X2` and `t0`–`t3` at `A`–`D`. -/
private def chv (z x2 t0 t1 t2 t3 : Fe) (q : Nat) : Fe :=
  if q = Z2 then z else if q = X2 then x2 else if q = A then t0 else if q = B then t1 else if q = C then t2
  else t3

/-- **The inversion**: `[B] = [Z2]^(p-2)` by ref10's chain (`VG.Proof.X25519.invert`). -/
theorem invertChain_ok {a : BitVec 64} {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b [Z2, X2] v) (h0 : s.gpr .t2 = a) :
    WP isa invertChain s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b IQ (upd v B (VG.Proof.X25519.pw (v Z2) (P - 2))) := by
  let z := v Z2
  let x2 := v X2
  have h : Cur b s a (s.gpr .t1) [Z2, X2] (chv z x2 0 0 0 0) s :=
    ⟨hc, Stp.refl _ _, h0, rfl, hS.congr fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl⟩
  unfold invertChain
  let t0 := z * z
  refine WP.seq (WP.mono (chainMul (o := A) (x := Z2) (y := Z2) (qs' := [A, Z2, X2]) (w := chv z x2 t0 0 0 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h) fun s1 h1 => ?_)
  let t1a := t0 * t0
  refine WP.seq (WP.mono (chainMul (o := B) (x := A) (y := A) (qs' := [B, A, Z2, X2])
    (w := chv z x2 t0 t1a 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h1)
    fun s2 h2 => ?_)
  let t1b := t1a * t1a
  refine WP.seq (WP.mono (chainMul (o := B) (x := B) (y := B) (qs' := [B, A, Z2, X2])
    (w := chv z x2 t0 t1b 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h2)
    fun s3 h3 => ?_)
  let t1c := z * t1b
  refine WP.seq (WP.mono (chainMul (o := B) (x := Z2) (y := B) (qs' := [B, A, Z2, X2])
    (w := chv z x2 t0 t1c 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h3)
    fun s4 h4 => ?_)
  let t0' := t0 * t1c
  refine WP.seq (WP.mono (chainMul (o := A) (x := A) (y := B) (qs' := [B, A, Z2, X2])
    (w := chv z x2 t0' t1c 0 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h4)
    fun s5 h5 => ?_)
  let t2a := t0' * t0'
  refine WP.seq (WP.mono (chainMul (o := C) (x := A) (y := A) (qs' := [C, B, A, Z2, X2])
    (w := chv z x2 t0' t1c t2a 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h5)
    fun s6 h6 => ?_)
  let t1d := t1c * t2a
  refine WP.seq (WP.mono (chainMul (o := B) (x := B) (y := C) (qs' := [C, B, A, Z2, X2])
    (w := chv z x2 t0' t1d t2a 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h6)
    fun s7 h7 => ?_)
  refine WP.seq (WP.mono (chainInit_ok h7) fun s8 ⟨c8, h8⟩ => ?_)
  -- The loop's slots: those of the chain, and what `D` and `AA` hold.
  let v0 : Nat → Fe := fun q => if q = D ∨ q = AA then FS s8.mem b q else chv z x2 t0' t1d t2a 0 q
  have h8' : Cur b s (cw 0) c8 CQ v0 s8 := ⟨h8.ctx, h8.stp, h8.t2, h8.t1, fun q hq => by
    by_cases hq' : q = D ∨ q = AA
    · simp only [v0, hq', ite_true]
    · simp only [v0, hq', ite_false]
      refine h8.slots q ?_
      simp only [CQ, List.mem_cons, List.not_mem_nil, or_false] at hq hq' ⊢
      omega_using [hq, hq']⟩
  refine WP.mono (chainLoop_ok h8') fun s' ⟨_, h'⟩ => ⟨h'.stp, h'.ctx, ?_⟩
  have hinv : runV v0 8 B = VG.Proof.X25519.pw (v Z2) (P - 2) := by
    rw [runV_B, ← VG.Proof.X25519.pow_pw, ← VG.Proof.X25519.invert_eq]
    rfl
  have hZ : runV v0 8 Z2 = v Z2 := by
    rw [runV_other v0 (by decide) (by decide) (by decide) (by decide)]
    simp only [v0, Z2, D, AA, Nat.reduceEqDiff, or_self, ↓reduceIte]
    rfl
  have hX : runV v0 8 X2 = v X2 := by
    rw [runV_other v0 (by decide) (by decide) (by decide) (by decide)]
    simp only [v0, X2, D, AA, Nat.reduceEqDiff, or_self, ↓reduceIte]
    rfl
  intro q hq
  simp only [IQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [upd_of_ne _ _ (by decide), ← hZ]; exact h'.slots _ (by decide)
  · rw [upd_self, ← hinv]; exact h'.slots _ (by decide)
  · rw [upd_of_ne _ _ (by decide), ← hX]; exact h'.slots _ (by decide)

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
  refine WP.seq (WP.mono (mulS (o := X2) (x := X2) (y := B) (by decide) (by decide) (by decide)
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
    uOf, X1, X2, Z2, X3, Z3, B, Nat.reduceEqDiff, ite_false]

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
      (Spec.X25519.exchangeContract RISCV64.abi (16 + 16)) 32 :=
  framedScrubbedAll (api := Spec.X25519.exchangeApi) (W := 16)
    { code := Impl.Xdh.RISCV64.exchange "vg_x25519" Impl.X25519.RISCV64.R64.x25519 32
      verified := Proof.X25519.RISCV64.Exchange.exchange_verified }
    (exchangeOut [] _) (by lit_decide)
    (hsat := by frame_sat)

/-- `vg_x25519_base` as emitted (`Impl.X25519.RISCV64.Fn.base`) meets its contract in constant
time and returns without secret residue: the theorem its registration binds. -/
theorem base_scrubbed :
    VerifiedScrubbed target Impl.X25519.RISCV64.Fn.base
      (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts Impl.Ed25519.RISCV64.combConsts) 16) 0 :=
  framedScrubbedAll (api := Spec.X25519.x25519BaseApi) (W := 0)
    { code := Impl.X25519.RISCV64.Base.x25519Base
      verified := Proof.X25519.RISCV64.Base.x25519Base_verified }
    (baseOut Impl.Ed25519.RISCV64.combConsts 0) (by lit_decide)
    (hsat := by frame_sat)

end VG.Proof.X25519.RISCV64.Scrub
