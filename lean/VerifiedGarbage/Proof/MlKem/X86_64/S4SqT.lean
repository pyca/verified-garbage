module

public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4_avx2`, more squeezes

After the first squeezes, more squeezes write the next blocks of each
seed's output to the same buffers. `SqTW w16 σ t n` is `SqInvW w16 σ n`
(`S4Squeeze.lean`) after `t` blocks squeezed before: the states are permuted
`t + n` times, and the buffers hold bytes `168 t` to `168 (t + n)` of each
seed's output. A squeeze writes only below the saved registers (`sqT_ok`).
`vg_mldsa_rej_ntt_poly4_avx2`, which shares the layout, squeezes more blocks
in the same way.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.Sha3 (keccakF RC)
open VG.Proof.Sha3 (byteOf iterF iterF_succ iterF_keccakF)
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3.X86_64.X4 (la Lanes4 permute4_ok UnzPre unzipR unzip4_ok)

/-- After `n` squeezes, `t` blocks after the absorption. -/
structure SqTW (w16 : Bool) (σ : State) (t n : Nat) (s : State) : Prop where
  env : EnvW w16 σ s
  r14 : s.gpr .r14 = 1
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = RC r
  lanes : Lanes4 s.mem (scr σ) fun k => iterF (t + n) (A0 (B σ k))
  buf : ∀ k < 4, ∀ p < 168 * n, s.mem (at' σ (oBuf + 504 * k + p)) = xofByte (B σ k) (168 * t + p)

/-- `SqTW` with 32-bit coefficients. -/
abbrev SqT := SqTW false

theorem sqT_of {σ s : State} (h : SqInvW w16 σ 0 s) : SqTW w16 σ 0 0 s :=
  ⟨h.env, h.r14, h.rc, h.lanes, fun _ _ p hp => absurd hp (by omega_arith)⟩

/-- The low part of the scratch space, which the squeezes write. -/
abbrev lowR (σ : State) : Region := ⟨scr σ, oSave⟩

/-- The permutation, after `n` squeezes. -/
theorem permT_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {t n : Nat} (hn : n < 3) {s : State} (h : SqTW w16 σ t n s)
    {rest : Prog isa} {Q : State → Prop} (kont : ∀ s', EnvW w16 σ s' ∧ s'.gpr .r14 = 1 ∧
      (∀ r < 24, ∀ k < 4, s'.mem.readW (la (scr σ) (50 + r) k) 64 = RC r) ∧
      Lanes4 s'.mem (scr σ) (fun k => iterF (t + n + 1) (A0 (B σ k))) ∧
      (∀ k < 4, ∀ p < 168 * n, s'.mem (at' σ (oBuf + 504 * k + p)) = xofByte (B σ k) (168 * t + p)) ∧
      Frame [lowR σ] s.mem s'.mem ∧ s'.gpr .r15 = s.gpr .r15 ∧ s'.gpr .r10 = s.gpr .r10 → WP isa rest s' Q) :
    WP isa (.seq (.block permArgs) (.seq (Impl.Sha3.X86_64.X4.permute4 fast) rest)) s Q := by
  refine WP.seq (WP.mono (args_ok h.env) fun s₁ ⟨⟨hm, hdi, hsi, hdx, hcx⟩, k₁⟩ => ?_)
  have hrd : s₁.rd = σ.rd := k₁.2.1.trans h.env.rd
  have hwr : s₁.wr = σ.wr := k₁.2.2.trans h.env.wr
  refine WP.seq (WP.mono (permute4_ok (fast := fast) (A := fun k => iterF (t + n) (A0 (B σ k)))
    (pre4 hp hrd hwr (by rw [hm]; exact h.rc)) hdi hsi hdx (by rw [hcx, at', at', Offset.add_add])
    (by rw [hm]; exact h.lanes)) fun s₂ ⟨hl, hf, hrd₂, hwr₂, _, hg⟩ => kont s₂ ?_)
  have hsub : ∀ r ∈ [(⟨scr σ, 800⟩ : Region), ⟨at' σ 800, 800⟩], Region.Sub r ⟨scr σ, oSave⟩ := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Region.sub_prefix (by simp only [oSave]; omega_arith)
    · exact Offset.sub_base _ (by simp only [oSave]; omega_arith)
  refine ⟨EnvW.low (h.env.keep hm k₁ (by decide)) hsub hf hrd₂ hwr₂ fun r hr => hg r
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    by rw [hg _ (by decide) (by decide), k₁.gpr (by decide), h.r14], fun r hr k hk => ?_, ?_, fun k hk p hp' => ?_,
    by rw [← hm]; exact hf.sub fun r hr => ⟨lowR σ, List.mem_singleton_self _, hsub r hr⟩,
    by rw [hg _ (by decide) (by decide), k₁.gpr (by decide)], by rw [hg _ (by decide) (by decide), k₁.gpr (by decide)]⟩
  · rw [hf.readW (Region.contains_self _ _) (by
        simpa using ⟨Offset.disjoint_base (scr σ) (k := 800) (d := 32 * (50 + r) + 8 * k) (n := 8) (by omega_arith) (by omega_arith),
          Offset.disjoint (scr σ) (d := 32 * (50 + r) + 8 * k) (n := 8) (e := 800) (k := 800) (by omega_arith) (by omega_arith)
            (by omega_arith)⟩) (by decide), hm]
    exact h.rc r hr k hk
  · intro i hi k hk
    rw [hl i hi k hk]
    rfl
  · rw [buf_frame (by simpa using ⟨Offset.disjoint_base (scr σ) (k := 800) (d := oBuf) (n := 2016)
        (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith), Offset.disjoint (scr σ) (d := oBuf) (n := 2016)
          (e := 800) (k := 800) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith) (by omega_arith)⟩) hf hk (by omega_arith), hm]
    exact h.buf k hk p hp'

/-! ## A block copied out -/

/-- Block `n` of the output of the four states `S` at `P` copied to the buffers after them. -/
structure XI (s₀ : State) (P : Addr) (S : Nat → Spec.Sha3.State) (n : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨P + BitVec.ofNat 64 oBuf, 2016⟩] s₀.mem s.mem
  out : ∀ k < 4, ∀ q < 504, s.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q)) =
    if 168 * n ≤ q ∧ q < 168 * n + 168 then byteOf (S k) (q - 168 * n) else s₀.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q))

section
variable {s₀ : State} {P : Addr} {S : Nat → Spec.Sha3.State} {n : Nat}

theorem ext_ok {p d : Reg} (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P)
    (hd : s₀.gpr d = P + BitVec.ofNat 64 (oBuf + 168 * n)) (hw : InRegions s₀.wr P 4384) (hl : Lanes4 s₀.mem P S)
    (hn : n < 3) : WP isa (.block (Impl.Sha3.X86_64.X4.unzip4 p d 0 0 504 5)) s₀ (XI s₀ P S n) := by
  have pre : UnzPre s₀ P P 0 (oBuf + 168 * n) 504 (4 * 5 + 1) fun k i => (S k)[i]! := by
    refine ⟨fun i hi k hk => ?_, fun i hi => ?_, fun k hk a m h => ?_, fun r hr => ?_, by decide, by simp only [oBuf]; omega_arith, by decide⟩
    · rw [Nat.zero_add]
      exact hl i (by omega_arith) k hk
    · obtain ⟨R, hR, c⟩ := hw
      exact ⟨R, List.mem_append_right _ hR, VG.CallLay.contains_trans c (by omega_arith) (by omega_arith)⟩
    · exact VG.CallLay.inRegions_sub hw (by simp only [oBuf]; omega_arith) (by omega_arith)
    · simp only [unzipR, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact Offset.disjoint P (.inl (by simp only [oBuf]; omega_arith)) (by decide) (by simp only [oBuf]; omega_arith)
  refine WP.mono (unzip4_ok pre hpa hda (fun x => by rw [hp]) fun x => by rw [hd, Offset.add_add, Nat.zero_add]) fun s u =>
    ⟨⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩, u.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩, fun k hk q hq => ?_⟩
  · simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact Offset.sub P (by omega_arith) (by omega_arith)
  · by_cases e : 168 * n ≤ q ∧ q < 168 * n + 168
    · rw [ite_eq_left e, show oBuf + 504 * k + q = oBuf + 168 * n + (504 * k + (q - 168 * n)) by omega_arith,
        u.byte hk (by omega_arith) trivial]
      rfl
    · rw [ite_eq_right e]
      exact u.old (by decide) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith) fun j hj => by omega_arith

/-- A quadword before the buffers. -/
theorem XI.low {s : State} (x : XI s₀ P S n s) {a : Nat} (ha : a + 8 ≤ oBuf) :
    s.mem.readW (P + BitVec.ofNat 64 a) 64 = s₀.mem.readW (P + BitVec.ofNat 64 a) 64 :=
  x.fr.readW (Region.contains_self _ _) (by
    simpa using Offset.disjoint P (d := a) (n := 8) (e := oBuf) (k := 2016) (.inl ha) (by simp only [oBuf] at ha; omega_arith)
      (by simp only [oBuf]; omega_arith)) (by decide)

/-- The outputs of a seed `X`, with the block `n` of those after `t`. -/
theorem XI.xof {s : State} (x : XI s₀ P S n s) {X : List Byte} (hX : X.length = 34) {t k : Nat} (hk : k < 4) (hn : n < 3)
    (hS : S k = iterF (t + n + 1) (A0 X)) (old : ∀ q < 168 * n, s₀.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q)) = xofByte X (168 * t + q))
    {q : Nat} (hq : q < 168 * (n + 1)) : s.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q)) = xofByte X (168 * t + q) := by
  rw [x.out k hk q (by omega_arith)]
  by_cases e : 168 * n ≤ q
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [ite_eq_left ⟨e, by omega_arith⟩, Nat.add_sub_cancel_left, hS, show 168 * t + (168 * n + j) = 168 * (t + n) + j by omega_arith,
      xofByte_A0 hX (by omega_arith)]
  · rw [ite_eq_right (by omega_arith)]
    exact old q (by omega_arith)

theorem XI.env {σ s : State} (x : XI s₀ (scr σ) S n s) (h : EnvW w16 σ s₀) : EnvW w16 σ s :=
  EnvW.low h (by simpa using Offset.sub_base _ (by decide)) x.fr x.keep.2.1 x.keep.2.2 fun r hr => x.keep.gpr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem XI.lowR {σ s : State} (x : XI s₀ (scr σ) S n s) : Frame [lowR σ] s₀.mem s.mem :=
  x.fr.sub fun r hr => ⟨S4.lowR σ, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)⟩

theorem inScr {σ s : State} (hp : PreW w16 σ) (hw : s.wr = σ.wr) : InRegions s.wr (scr σ) 4384 := by
  rw [hw, hp.wr]
  exact ⟨scrR σ, by simp, by simp [Region.Contains]⟩

end

/-- `squeeze`, to block `n`: after `n + 1` squeezes, with `r15` and `r10`
kept; it writes only below the saved registers. -/
theorem sqT_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {t n : Nat} (hn : n < 3) {s : State} (h : SqTW w16 σ t n s)
    (hbp : s.gpr .r15 = at' σ (oBuf + 168 * n)) :
    WP isa (squeeze fast) s fun s' => (SqTW w16 σ t (n + 1) s' ∧ Frame [lowR σ] s.mem s'.mem) ∧
      s'.gpr .r15 = s.gpr .r15 ∧ s'.gpr .r10 = s.gpr .r10 := by
  unfold squeeze
  exact permT_ok (fast := fast) hp hn h fun s' ⟨he, h14, hrc, hl, hb, hf, h₁, h₂⟩ =>
    WP.mono (ext_ok (by decide) (by decide) he.rbx (by rw [h₁, hbp]) (inScr hp he.wr) hl hn) fun s'' x =>
      ⟨⟨⟨x.env he, by rw [x.keep.gpr (by decide), h14], fun r hr k hk => (x.low (by simp only [oBuf]; omega_arith)).trans (hrc r hr k hk),
        fun i hi k hk => (x.low (by simp only [oBuf]; omega_arith)).trans (hl i hi k hk),
        fun k hk p hp' => x.xof (B_length σ k) hk hn rfl (hb k hk) hp'⟩, hf.trans x.lowR⟩,
        by rw [x.keep.gpr (by decide), h₁], by rw [x.keep.gpr (by decide), h₂]⟩

/-- `SqT` does not depend on `r15`, `r10` or the flags. -/
theorem SqTW.frame {σ : State} {t n : Nat} {s s' : State} (h : SqTW w16 σ t n s) (hm : s'.mem = s.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hg : ∀ r, r ≠ .r15 → r ≠ .r10 → s'.gpr r = s.gpr r) :
    SqTW w16 σ t n s' := by
  have k : Keep [.r15, .r10] s s' := ⟨fun r hr => hg r (fun e => hr (by simp [e])) (fun e => hr (by simp [e])), hrd, hwr⟩
  exact ⟨h.env.keep hm k (by decide), by rw [k.gpr (by decide), h.r14], by rw [hm]; exact h.rc,
    by rw [hm]; exact h.lanes, by rw [hm]; exact h.buf⟩

/-- `squeezes b n`: after `b + n` squeezes; it writes only below the saved
registers. -/
theorem sqTs_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {t b n : Nat} (hn : 0 < n) (hbn : b + n ≤ 3) {s : State}
    (h : SqTW w16 σ t b s) :
    WP isa (squeezes b n fast) s fun s' => SqTW w16 σ t (b + n) s' ∧ Frame [lowR σ] s.mem s'.mem := by
  unfold squeezes
  refine blocks_ok (P := fun i s' => SqTW w16 σ t i s' ∧ Frame [lowR σ] s.mem s'.mem) hn (by omega_arith)
    (by simp only [oBuf]; omega_arith) (by decide)
    (fun _ _ _ ⟨h', hf⟩ hm hrd hwr hg => ⟨h'.frame hm hrd hwr hg, by rw [hm]; exact hf⟩)
    (fun i u hb hi ⟨hi', hf⟩ hbp => WP.mono (sqT_ok (fast := fast) hp (by omega_arith) hi' ?_)
      fun _ ⟨⟨h', hf'⟩, k⟩ => ⟨⟨h', hf.trans hf'⟩, k⟩) ⟨h, Frame.refl _ _⟩
  rw [hbp, h.env.rbx, Offset.add_add, at', show oBuf + 168 * b + 168 * (i - b) = oBuf + 168 * i by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hb]]


/-- `Env` after writes apart from the saved registers, in the regions of the precondition. -/
theorem EnvW.apart {σ s s' : State} (he : EnvW w16 σ s) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hsv : ∀ r ∈ rs, (⟨at' σ oSave, 40⟩ : Region).Disjoint r)
    (hsub : ∀ r ∈ rs, ∃ R ∈ [aRW w16 σ, scrR σ, stkR σ], Region.Sub r R) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp], s'.gpr r = s.gpr r) : EnvW w16 σ s' := by
  refine ⟨hrd.trans he.rd, hwr.trans he.wr, by rw [hg .rbx (by simp), he.rbx], by rw [hg .r12 (by simp), he.r12],
    by rw [hg .r13 (by simp), he.r13], by rw [hg .rsp (by simp), he.rsp], by rw [hg .rbp (by simp), he.rbp],
    fun i hi => ?_, he.frame.trans (hf.sub hsub)⟩
  rw [hf.readW (Region.contains_self _ _) (fun r hr => (hsv r hr).sub_left
    (Offset.sub (scr σ) (d := oSave + 8 * i) (n := 8) (e := oSave) (k := 40) (by omega_arith) (by omega_arith))) (by decide)]
  exact he.saved i hi

/-- `SqT` after writes apart from the low scratch space and the saved registers. -/
theorem SqTW.apart {σ : State} {t n : Nat} (hn : n ≤ 3) {s s' : State} (h : SqTW w16 σ t n s) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hlow : ∀ r ∈ rs, (lowR σ).Disjoint r)
    (hsv : ∀ r ∈ rs, (⟨at' σ oSave, 40⟩ : Region).Disjoint r)
    (hsub : ∀ r ∈ rs, ∃ R ∈ [aRW w16 σ, scrR σ, stkR σ], Region.Sub r R) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14], s'.gpr r = s.gpr r) : SqTW w16 σ t n s' := by
  refine ⟨h.env.apart hf hsv hsub hrd hwr fun r hr => hg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h | h <;> simp [h]),
    by rw [hg .r14 (by simp), h.r14], fun r hr k hk => ?_, fun i hi k hk => ?_, fun k hk p hp' => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (fun r' hr' => (hlow r' hr').sub_left
      (Offset.sub_base (scr σ) (d := 32 * (50 + r) + 8 * k) (by simp only [oSave]; omega_arith))) (by decide)]
    exact h.rc r hr k hk
  · rw [hf.readW (Region.contains_self _ _) (fun r' hr' => (hlow r' hr').sub_left
      (Offset.sub_base (scr σ) (d := 32 * i + 8 * k) (by simp only [oSave]; omega_arith))) (by decide)]
    exact h.lanes i hi k hk
  · rw [hf (at' σ (oBuf + 504 * k + p)) fun r' hr' hc => (hlow r' hr').sub_left
      (Offset.sub_base (scr σ) (d := oBuf + 504 * k + p) (n := 1) (by simp only [oBuf, oSave]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact h.buf k hk p (by omega_arith)

end VG.Proof.MlKem.X86_64.S4
