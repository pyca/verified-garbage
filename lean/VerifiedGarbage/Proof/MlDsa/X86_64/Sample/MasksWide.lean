module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksWide
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
public import VerifiedGarbage.Proof.MlKem.X86_64.KCall
public import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.Sha3.Arith
public meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksWide
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
meta import VerifiedGarbage.Proof.Sha3.X86_64.Permute
meta import VerifiedGarbage.Proof.MlKem.X86_64.KCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Sha3.Stream
meta import VerifiedGarbage.Proof.Sha3.Arith

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead5` and `7` with AVX-512, proven

`masksWide` meets the contract of the four-lane functions, `aheadL`: `Mid` is what holds between
its calls, `call1_ok` the one of `vg_mldsa_masks_ahead8`, from its contract, and `call2_ok` that of the
sponge, which `others_ok` makes unless there is no hash.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Wide

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Wide
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.MlKem.X86_64 (Keep relInv taintRel relStart Rel2 retR WP.keep AbsorbArgs absorbWith_call absorb_pre SpongeFn sub_ret
  callEntry_bytesAt ce_gpr gprPreserved_of nosp_of sub_b8)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat)
open VG.Proof.MlKem (bytesAt_frame)
open VG.Proof.Sha3.Seed66 (sByte)
open VG.Spec.Sha3 (bytesAt stateAt absorb Repr)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (kapOf seedK aheadK)
open VG.Proof.MlDsa.X86_64.Sample.Lanes (aheadL)

section
variable (σ : State) (H : Nat)
abbrev rhoR : Region := ⟨σ.gpr .rdi, 72⟩
abbrev msgR : Region := ⟨σ.gpr .rsi, 136 * H⟩
abbrev oR : Region := ⟨σ.gpr .rdx, 6528⟩
abbrev sR : Region := ⟨σ.gpr .rcx, 200⟩
abbrev cR : Region := ⟨σ.gpr .r8, 4648⟩
abbrev kR : Region := below (σ.gpr .rsp) 16
/-- `scratch + a`. -/
abbrev sc (a : Nat) : Addr := σ.gpr .r8 + BitVec.ofNat 64 a
end

/-- The registers saved. -/
abbrev saved : List Reg := [.rbx, .r12, .r13, .r14]

variable {σ : State} {H : Nat}

/-- What holds from the first call on. -/
structure Mid (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rbx : s.gpr .rbx = σ.gpr .r8
  r12 : s.gpr .r12 = σ.gpr .rcx
  r13 : s.gpr .r13 = σ.gpr .rsi
  r14 : s.gpr .r14 = σ.gpr .r9
  same : ∀ r ∈ [Reg.rsp, .rbp, .r15], s.gpr r = σ.gpr r
  sv : ∀ i < 4, s.mem.readW (sc σ (2368 + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.mem

/-- The output. -/
def Out (σ s : State) : Prop := ∀ k < 7, ∀ p < 680, s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) =
  sByte (seedK (bytesAt σ.mem (σ.gpr .rdi) 64) (kapOf σ) k) p

theorem Mid.keep {s s' : State} (h : Mid σ s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14, .r15], r ∉ rs) : Mid σ s' :=
  ⟨hk.2.1.trans h.rd, hk.2.2.trans h.wr, by rw [hk.gpr (hrs .rbx (by simp)), h.rbx], by rw [hk.gpr (hrs .r12 (by simp)), h.r12],
    by rw [hk.gpr (hrs .r13 (by simp)), h.r13], by rw [hk.gpr (hrs .r14 (by simp)), h.r14],
    fun r hr => by rw [hk.gpr (hrs r (by revert r; decide)), h.same r hr],
    by rw [hm]; exact h.sv, by rw [hm]; exact h.frame⟩

section
variable {m : Nat} (hp : (aheadL H m).pre σ)
include hp

theorem dis {r : Region} (hr : r ∈ [oR σ, sR σ, cR σ]) :
    (rhoR σ).Disjoint r ∧ (msgR σ H).Disjoint r ∧ (retR σ).Disjoint r ∧ (kR σ).Disjoint r := hp.2.2.2.1 r hr

omit hp in
theorem sub_c {a n : Nat} (h : a + n ≤ 4648) : Region.Sub ⟨sc σ a, n⟩ (cR σ) := Offset.sub_base _ h

theorem in_c {a n : Nat} (h : a + n ≤ 4648) : InRegions σ.wr (sc σ a) n := by
  rw [hp.2.1]; exact ⟨cR σ, by simp, Offset.contains_base _ h (by omega_using [h])⟩

omit hp in
theorem sc_off {m : Mem} {d e : Nat} {v : BitVec 64} (hd : d < 2 ^ 32) (he : e < 2 ^ 32) (h : d + 8 ≤ e ∨ e + 8 ≤ d) :
    (m.writeW (sc σ e) v).readW (sc σ d) 64 = m.readW (sc σ d) 64 :=
  readW_writeW_off m _ v (n := 8) (by omega_using [hd]) (by omega_using [he]) h

/-- `Mid` after a call. -/
theorem Mid.call {s s' : State} (h : Mid σ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) (hf : Frame [oR σ, sR σ, ⟨sc σ 0, 2368⟩, kR σ] s.mem s'.mem) : Mid σ s' := by
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, by rw [hg .rbx (by decide), h.rbx], by rw [hg .r12 (by decide), h.r12],
    by rw [hg .r13 (by decide), h.r13], by rw [hg .r14 (by decide), h.r14], fun r hr => ?_, fun i hi => ?_, h.frame.trans (hf.sub fun r hr => ?_)⟩
  · rw [hg r (by revert r; decide), h.same r hr]
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
    · exact h.sv i hi
    · have hs : Region.Sub ⟨sc σ (2368 + 8 * i), 8⟩ (cR σ) := sub_c (by omega_using [hi])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (hp.2.2.2.2.2.2.1.sub_right hs).symm
      · exact (hp.2.2.2.2.2.2.2.2.sub_right hs).symm
      · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hi]) (by decide)
      · exact ((dis hp (r := cR σ) (by simp)).2.2.2.sub_right hs).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨oR σ, by simp, fun _ h => h⟩
    · exact ⟨sR σ, by simp, fun _ h => h⟩
    · exact ⟨cR σ, by simp, sub_c (by decide)⟩
    · exact ⟨kR σ, by simp, fun _ h => h⟩

/-! ## The prologue -/

/-- Before the first call: its arguments are the function's. -/
structure Arg1 (σ s : State) : Prop where
  mid : Mid σ s
  arg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8], s.gpr r = σ.gpr r
  fr : Frame [⟨sc σ 2368, 32⟩] σ.mem s.mem

theorem pro_ok : WP isa (.block pro) σ (Arg1 σ) := by
  have i0 := in_c hp (a := 2368) (n := 8) (by decide)
  have i1 := in_c hp (a := 2376) (n := 8) (by decide)
  have i2 := in_c hp (a := 2384) (n := 8) (by decide)
  have i3 := in_c hp (a := 2392) (n := 8) (by decide)
  rw [show pro = [.store (Impl.MlKem.X86_64.at_ .r8 2368) .rbx, .store (Impl.MlKem.X86_64.at_ .r8 2376) .r12,
    .store (Impl.MlKem.X86_64.at_ .r8 2384) .r13, .store (Impl.MlKem.X86_64.at_ .r8 2392) .r14, .mov .rbx (.reg .r8),
    .mov .r12 (.reg .rcx), .mov .r13 (.reg .rsi), .mov .r14 (.reg .r9)] from rfl]
  refine WP.mono (WP.keep saved (Q := fun s => s.mem = (((σ.mem.writeW (sc σ 2368) (σ.gpr .rbx)).writeW (sc σ 2376) (σ.gpr .r12)).writeW
      (sc σ 2384) (σ.gpr .r13)).writeW (sc σ 2392) (σ.gpr .r14) ∧ s.gpr .rbx = σ.gpr .r8 ∧ s.gpr .r12 = σ.gpr .rcx ∧ s.gpr .r13 = σ.gpr .rsi ∧ s.gpr .r14 = σ.gpr .r9)
    (by xrun [i0, i1, i2, i3]) (by decide)) fun s ⟨⟨hm, hb, h12, h13, h14⟩, k⟩ => ?_
  have hc : ∀ a, 2368 ≤ a → a + 8 ≤ 2400 → (⟨sc σ 2368, 32⟩ : Region).Contains (sc σ a) (64 / 8) := fun a h h' =>
    Offset.contains (σ.gpr .r8) h (by omega_using [h']) (by omega_using [h, h'])
  have hf : Frame [⟨sc σ 2368, 32⟩] σ.mem s.mem := by
    rw [hm]
    exact ((((Frame.refl _ _).writeW (by simp) _ (hc 2368 (by decide) (by decide))).writeW (by simp) _
      (hc 2376 (by decide) (by decide))).writeW (by simp) _ (hc 2384 (by decide) (by decide))).writeW (by simp) _
      (hc 2392 (by decide) (by decide))
  refine ⟨⟨k.2.1, k.2.2, hb, h12, h13, h14, fun r hr => k.gpr (by revert r; decide), fun i hi => ?_, hf.sub fun r hr => ?_⟩,
    fun r hr => k.gpr (by revert r; decide), hf⟩
  · rw [hm]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [Mem.readW_writeW_self64, sc_off, Nat.reduceMul, Nat.reduceAdd] <;> rfl
  · rw [List.mem_singleton.mp hr]; exact ⟨cR σ, by simp, sub_c (by decide)⟩

/-! ## The first call -/

abbrev rd1 (σ : State) : List Region := [rhoR σ, ⟨σ.gpr .rsi, 680⟩]
abbrev wr1 (σ : State) : List Region := [⟨σ.gpr .rdx, 5440⟩, sR σ, ⟨σ.gpr .r8, 2368⟩]

theorem cov1 (hH : 5 ≤ H) {s : State} (h : Mid σ s) : Covers (rd1 σ ++ wr1 σ) (s.rd ++ s.wr) ∧ Covers (wr1 σ) s.wr := by
  rw [h.rd, h.wr, hp.1, hp.2.1]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rhoR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨msgR σ H, by simp, 0, by simp, by simp only; omega_using [hH]⟩
    · exact ⟨oR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨sR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨cR σ, by simp, 0, by simp, by simp⟩
  · rcases hr with rfl | rfl | rfl
    · exact ⟨oR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨sR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨cR σ, by simp, 0, by simp, by simp⟩

/-- The seed's bytes and the message are as they were. -/
theorem rho_eq {m' : Mem} (hf : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem m') :
    bytesAt m' (σ.gpr .rdi) 64 = bytesAt σ.mem (σ.gpr .rdi) 64 ∧
      m'.readW (σ.gpr .rdi + BitVec.ofNat 64 64) 64 = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 64) 64 := by
  have hd : ∀ r ∈ [oR σ, sR σ, cR σ, kR σ], (rhoR σ).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [(dis hp (by simp)).1, (dis hp (by simp)).1, (dis hp (by simp)).1, hp.2.2.2.2.1]
  exact ⟨bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Region.sub_prefix (by decide))) (by decide),
    hf.readW (VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho (by decide)) hd (by decide)⟩

theorem msg_eq (hH : H ≤ 16) {m' : Mem} (hf : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem m') {a n : Nat} (h : a + n ≤ 136 * H) :
    bytesAt m' (σ.gpr .rsi + BitVec.ofNat 64 a) n = bytesAt σ.mem (σ.gpr .rsi + BitVec.ofNat 64 a) n := by
  refine bytesAt_frame hf (fun r hr => ?_) (by omega_using [h, hH])
  have hs : Region.Sub ⟨σ.gpr .rsi + BitVec.ofNat 64 a, n⟩ (msgR σ H) := Offset.sub_base _ h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [(dis hp (by simp)).2.1.sub_left hs, (dis hp (by simp)).2.1.sub_left hs, (dis hp (by simp)).2.1.sub_left hs, hp.2.2.2.2.2.1.sub_left hs]

omit hp in
/-- The entry of a call keeps the frame. -/
theorem ce_frame {s : State} (h : Mid σ s) : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.callEntry.mem :=
  h.frame.trans ((Frame.writeW (rs := [below (s.gpr .rsp) 8]) (Frame.refl _ _) (List.mem_singleton_self _) _
    (below_call _ (by omega_using []) (by omega_using []))).sub fun r hr => ⟨kR σ, by simp, by
      rw [List.mem_singleton.mp hr, h.same .rsp (by simp)]; exact sub_b8 _⟩)

theorem pre1 (hH : 5 ≤ H) {s : State} (h : Arg1 σ s) : aheadK.pre (s.callEntry.withRegions (rd1 σ) (wr1 σ)) ∧
    kapOf (s.callEntry.withRegions (rd1 σ) (wr1 σ)) = kapOf σ := by
  have hk : kapOf (s.callEntry.withRegions (rd1 σ) (wr1 σ)) = kapOf σ := by
    simp only [kapOf, State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp), h.arg .rdi (by simp)]
    rw [(rho_eq hp (ce_frame h.mid)).2]
  refine ⟨?_, hk⟩
  have so : Region.Sub ⟨σ.gpr .rdx, 5440⟩ (oR σ) := Region.sub_prefix (by decide)
  have ss : Region.Sub ⟨σ.gpr .r8, 2368⟩ (cR σ) := Region.sub_prefix (by decide)
  have sm : Region.Sub ⟨σ.gpr .rsi, 680⟩ (msgR σ H) := Region.sub_prefix (by omega_using [hH])
  have hr : retR s.callEntry = ⟨σ.gpr .rsp - 8, 8⟩ := by rw [retR, State.callEntry_rsp, h.mid.same .rsp (by simp)]
  simp only [aheadK, VG.Proof.MlDsa.X86_64.Sample.Ahead.aheadC]
  rw [hk]
  simp only [State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
    ce_gpr s (by decide : Reg.rcx ≠ .rsp), ce_gpr s (by decide : Reg.r8 ≠ .rsp), h.arg .rdi (by simp), h.arg .rsi (by simp),
    h.arg .rdx (by simp), h.arg .rcx (by simp), h.arg .r8 (by simp)]
  refine ⟨trivial, trivial, hp.2.2.1, fun r hr' => ?_, (hp.2.2.2.2.2.2.1.sub_left so).sub_right ss, hp.2.2.2.2.2.2.2.1.sub_left so,
    hp.2.2.2.2.2.2.2.2.sub_right ss⟩
  have key : ∀ r', r' ∈ [oR σ, sR σ, cR σ] → r.Sub r' → (rhoR σ).Disjoint r ∧ Region.Disjoint ⟨σ.gpr .rsi, 680⟩ r ∧
      Region.Disjoint ⟨s.callEntry.gpr .rsp, 8⟩ r := fun r' h1 h2 => by
    obtain ⟨d1, d2, _, d4⟩ := dis hp h1
    refine ⟨d1.sub_right h2, (d2.sub_left sm).sub_right h2, ?_⟩
    rw [show (⟨s.callEntry.gpr .rsp, 8⟩ : Region) = ⟨σ.gpr .rsp - 8, 8⟩ from hr]
    exact (d4.sub_left (sub_ret _)).sub_right h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact key _ (by simp) so
  · exact key _ (by simp) fun _ h => h
  · exact key _ (by simp) ss

omit hp in
theorem nosp1 : NoSp Impl.MlDsa.X86_64.Sample.Ahead.masksAhead := nosp_of (by lit_decide)
omit hp in
theorem depth1 : Impl.MlDsa.X86_64.Sample.Ahead.masksAhead.depth = 0 := by lit_decide

/-- After the first call. -/
structure Mid1 (σ s : State) : Prop where
  mid : Mid σ s
  out : Out σ s
  st : stateAt s.mem (σ.gpr .rcx) = absorb 136 (bytesAt σ.mem (σ.gpr .rsi) 680)

theorem call1_ok (hH : 5 ≤ H) (hH' : H ≤ 16) {f : String} {s : State} (h : Arg1 σ s) :
    WP isa (.call f Impl.MlDsa.X86_64.Sample.Ahead.masksAhead) s (Mid1 σ) := by
  have hcv := cov1 hp hH h.mid
  obtain ⟨hpre, hk⟩ := pre1 hp hH h
  refine WP.call (k := aheadK) VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.1 nosp1 (by rw [depth1]; decide) hpre hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, _, hpost, hst⟩ => ?_
  rw [depth1, h.mid.same .rsp (by simp)] at hf
  refine ⟨h.mid.call hp hrd hwr hcs (hf.sub fun r hr => ?_), ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact ⟨oR σ, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨sR σ, by simp, fun _ h => h⟩
    · exact ⟨⟨sc σ 0, 2368⟩, by simp, by rw [sc, BitVec.add_zero]; exact fun _ h => h⟩
    · exact ⟨kR σ, by simp, sub_b8 _⟩
  · intro k hk' p hp'
    have := hpost k hk' p hp'
    rw [hk] at this
    simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
      h.arg .rdi (by simp), h.arg .rdx (by simp), hm₃, (rho_eq hp (ce_frame h.mid)).1] at this
    exact this
  · have e := msg_eq hp hH' (ce_frame h.mid) (a := 0) (n := 680) (by omega_using [hH])
    rw [BitVec.add_zero] at e
    simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rcx ≠ .rsp),
      h.arg .rsi (by simp), h.arg .rcx (by simp), hm₃, e] at hst
    exact hst

/-! ## The second call -/

/-- Before the second call. -/
structure Arg2 (H : Nat) (σ s : State) : Prop where
  mid : Mid1 σ s
  rdi : s.gpr .rdi = σ.gpr .rcx
  rsi : s.gpr .rsi = BitVec.ofNat 64 136
  rdx : s.gpr .rdx = BitVec.ofNat 64 0
  rcx : s.gpr .rcx = σ.gpr .rsi + BitVec.ofNat 64 680
  r8 : s.gpr .r8 = BitVec.ofNat 64 (136 * H - 680)
  r9 : s.gpr .r9 = σ.gpr .r8

omit hp in
theorem args_ok (hH' : H ≤ 16) {s : State} (h : Mid1 σ s) : WP isa (.block (args H)) s (Arg2 H σ) := by
  have e : (BitVec.ofNat 32 (136 * H - 680)).setWidth 64 = BitVec.ofNat 64 (136 * H - 680) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hH']
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = σ.gpr .rcx ∧
      s'.gpr .rsi = BitVec.ofNat 64 136 ∧ s'.gpr .rdx = BitVec.ofNat 64 0 ∧ s'.gpr .rcx = σ.gpr .rsi + BitVec.ofNat 64 680 ∧
      s'.gpr .r8 = BitVec.ofNat 64 (136 * H - 680) ∧ s'.gpr .r9 = σ.gpr .r8)
    (by unfold args; xrun [h.mid.r12, h.mid.r13, h.mid.rbx, e]; rfl) rfl)
    fun s' ⟨⟨hm, h1, h2, h3, h4, h5, h6⟩, k⟩ => ⟨⟨h.mid.keep hm k (by decide), by intro k' hk' p hp'; rw [hm]; exact h.out k' hk' p hp',
      by rw [hm]; exact h.st⟩, h1, h2, h3, h4, h5, h6⟩

theorem args2 (hH : 5 ≤ H) (hH' : H ≤ 16) {s : State} (h : Arg2 H σ s) :
    AbsorbArgs s (σ.gpr .rcx) (σ.gpr .rsi + BitVec.ofNat 64 680) (σ.gpr .r8) 136 0 (136 * H - 680) := by
  have hsp := h.mid.mid.same .rsp (by simp)
  have sm : Region.Sub ⟨σ.gpr .rsi + BitVec.ofNat 64 680, 136 * H - 680⟩ (msgR σ H) := Offset.sub_base _ (by omega_using [hH])
  have ss : Region.Sub ⟨σ.gpr .r8, 640⟩ (cR σ) := Region.sub_prefix (by decide)
  refine ⟨h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, by decide, by decide, by omega_using [hH'], hp.2.2.2.2.2.2.2.2.sub_right ss,
    (dis hp (r := sR σ) (by simp)).2.1.sub_left sm, ((dis hp (r := cR σ) (by simp)).2.1.sub_left sm).sub_right ss, ?_, ?_, ?_⟩ <;> rw [hsp]
  · exact (dis hp (r := sR σ) (by simp)).2.2.2
  · exact (hp.2.2.2.2.2.1.sub_left sm).symm
  · exact (dis hp (r := cR σ) (by simp)).2.2.2.sub_right ss

abbrev rd2 (H : Nat) (σ : State) : List Region := [⟨σ.gpr .rsi + BitVec.ofNat 64 680, 136 * H - 680⟩]
abbrev wr2 (σ : State) : List Region := [sR σ, ⟨σ.gpr .r8, 640⟩]

theorem cov2 (hH : 5 ≤ H) {s : State} (h : Mid σ s) : Covers (rd2 H σ ++ wr2 σ) (s.rd ++ s.wr) ∧ Covers (wr2 σ) s.wr := by
  rw [h.rd, h.wr, hp.1, hp.2.1]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨msgR σ H, by simp, 680, rfl, by simp only; omega_using [hH]⟩
    · exact ⟨sR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨cR σ, by simp, 0, by simp, by simp⟩
  · rcases hr with rfl | rfl
    · exact ⟨sR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨cR σ, by simp, 0, by simp, by simp⟩

/-- After the second call. -/
structure Mid2 (H : Nat) (σ s : State) : Prop where
  mid : Mid σ s
  out : Out σ s
  st : σ.gpr .r9 ≠ 0 → stateAt s.mem (σ.gpr .rcx) = absorb 136 (bytesAt σ.mem (σ.gpr .rsi) (136 * H))

omit hp in
theorem rep_full {msg : List Byte} {q : Nat} (h : msg.length = 136 * q) : VG.Proof.Sha3.Rep 136 msg = absorb 136 msg := by
  rw [VG.Proof.Sha3.Rep, h, Nat.mul_div_cancel_left _ (by decide), List.drop_eq_nil_of_le (Nat.le_of_eq h), VG.Proof.Sha3.xorBytes_nil]

theorem call2_ok (P : Proof.Sha3.X86_64.Permutation) (hH : 5 ≤ H) (hH' : H ≤ 16) {f : String} {s : State} (h : Arg2 H σ s) :
    WP isa (.call f (Impl.Sha3.X86_64.Stream.absorbWith P.callee)) s (Mid2 H σ) := by
  have hcv := cov2 hp hH h.mid.mid
  refine absorbWith_call P (args2 hp hH hH' h) hcv.1 hcv.2 fun s' hrd hwr hcs hf hR _ => ?_
  rw [h.mid.mid.same .rsp (by simp)] at hf
  refine ⟨h.mid.mid.call hp hrd hwr hcs (hf.sub fun r hr => ?_), fun k hk p hp' => ?_, fun _ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨sR σ, by simp, fun _ h => h⟩
    · exact ⟨⟨sc σ 0, 2368⟩, by simp, by rw [sc, BitVec.add_zero]; exact Region.sub_prefix (by decide)⟩
    · exact ⟨kR σ, by simp, fun _ h => h⟩
  · have := hf.bytes (R := oR σ) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.2.2.2.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.1.sub_right (Region.sub_prefix (by decide))
      · exact (dis hp (by simp)).2.2.2.symm) (show 6528 ≤ 2 ^ 64 by decide) (i := 680 * (k + 1) + p) (by simp only; omega_using [hk, hp'])
    exact this.trans (h.mid.out k hk p hp')
  · have e1 : bytesAt s.mem (σ.gpr .rsi + BitVec.ofNat 64 680) (136 * H - 680) = bytesAt σ.mem (σ.gpr .rsi + BitVec.ofNat 64 680) (136 * H - 680) :=
      msg_eq hp hH' h.mid.mid.frame (by omega_using [hH])
    have h0 : Repr s.mem (σ.gpr .rcx) 136 (bytesAt σ.mem (σ.gpr .rsi) 680) := by
      rw [VG.Proof.Sha3.repr_iff, rep_full (q := 5) (VG.Proof.MlKem.bytesAt_length _ _ _)]; exact h.mid.st
    have h1 := hR _ h0 (by rw [VG.Proof.MlKem.bytesAt_length])
    rw [e1, ← VG.Proof.MlKem.bytesAt_add, show 680 + (136 * H - 680) = 136 * H by omega_using [hH], VG.Proof.Sha3.repr_iff,
      rep_full (q := H) (VG.Proof.MlKem.bytesAt_length _ _ _)] at h1
    exact h1

/-! ## The branch -/

/-- Before the branch. -/
structure Tst (σ s : State) : Prop where
  mid : Mid1 σ s
  zf : s.zf = some (σ.gpr .r9 == 0)

omit hp in
theorem tst_ok {s : State} (h : Mid1 σ s) : WP isa (.block [.alu .test .r14 (.reg .r14)]) s (Tst σ) := by
  refine WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some (σ.gpr .r9 == 0) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr)
    (by xrun [h.mid.r14, BitVec.and_self]) fun s' ⟨hm, hz, hg, hr, hw⟩ => ?_
  have k : Keep [] s s' := ⟨fun r _ => congrFun hg r, hr, hw⟩
  exact ⟨⟨h.mid.keep hm k (by decide), by intro k' hk' p hp'; rw [hm]; exact h.out k' hk' p hp', by rw [hm]; exact h.st⟩, hz⟩

omit hp in
theorem Tst.ne {s : State} (h : Tst σ s) : isa.eval .ne s = some !(σ.gpr .r9 == 0) := by
  show s.zf.map _ = _
  rw [h.zf]; rfl

theorem others_ok (P : Proof.Sha3.X86_64.Permutation) (hH : 5 ≤ H) (hH' : H ≤ 16) {s : State} (h : Tst σ s) :
    WP isa (.ite .ne (others P.callee H) (.block [])) s (Mid2 H σ) := by
  refine WP.ite _ h.ne (fun _ => WP.seq (WP.mono (args_ok hH' h.mid) fun _ h₂ => call2_ok hp P hH hH' h₂)) fun hb =>
    WP.block_nil ⟨h.mid.mid, h.mid.out, fun h0 => absurd (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb)) h0⟩

/-! ## The epilogue -/

theorem epi_ok (hm : m ≤ 7) {s : State} (h : Mid2 H σ s) : WP isa (.block epi) s fun s' => (aheadL H m).post σ s' ∧ gprPreserved σ s' := by
  have hin : ∀ a, a + 8 ≤ 4648 → InRegions (s.rd ++ s.wr) (sc σ a) 8 := fun a ha => by
    rw [h.mid.rd, h.mid.wr]
    obtain ⟨r, hr, hc⟩ := in_c hp (a := a) (n := 8) ha
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [show epi = [.mov .rdx (.reg .rbx), .mov .rbx (.mem (Impl.MlKem.X86_64.at_ .rdx 2368)), .mov .r12 (.mem (Impl.MlKem.X86_64.at_ .rdx 2376)),
    .mov .r13 (.mem (Impl.MlKem.X86_64.at_ .rdx 2384)), .mov .r14 (.mem (Impl.MlKem.X86_64.at_ .rdx 2392))] from rfl]
  refine WP.mono (WP.keep [.rdx, .r14, .r13, .r12, .rbx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .r14 = s.mem.readW (sc σ 2392) 64 ∧
      s'.gpr .r13 = s.mem.readW (sc σ 2384) 64 ∧ s'.gpr .r12 = s.mem.readW (sc σ 2376) 64 ∧ s'.gpr .rbx = s.mem.readW (sc σ 2368) 64)
    (by xrun [hin 2368 (by decide), hin 2376 (by decide), hin 2384 (by decide), hin 2392 (by decide), h.mid.rbx]) (by decide)) fun s' ⟨⟨hm', h14, h13, h12, hbx⟩, k⟩ => ?_
  refine ⟨⟨fun k hk p hp' => by rw [hm']; exact h.out k (Nat.lt_of_lt_of_le hk hm) p hp', by rw [hm']; exact h.st⟩, fun r hr => ?_, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbx]; exact h.mid.sv 0 (by decide)
    · rw [k.gpr (by decide)]; exact h.mid.same _ (by simp)
    · rw [k.gpr (by decide)]; exact h.mid.same _ (by simp)
    · rw [h12]; exact h.mid.sv 1 (by decide)
    · rw [h13]; exact h.mid.sv 2 (by decide)
    · rw [h14]; exact h.mid.sv 3 (by decide)
    · rw [k.gpr (by decide)]; exact h.mid.same _ (by simp)
  · rw [hm']
    exact h.mid.frame.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [(dis hp (by simp)).2.2.1, (dis hp (by simp)).2.2.1, (dis hp (by simp)).2.2.1, Offset.base_disjoint_below _ (by decide)]) (by decide)

end

theorem correct (P : Proof.Sha3.X86_64.Permutation) {m : Nat} (hH : 5 ≤ H) (hH' : H ≤ 16) (hm : m ≤ 7)
    (hx : (masksWide P.callee H).allInstrs (fun i => !loadsMxcsr i) = true) (σ : State) (hp : (aheadL H m).pre σ) :
    ∃ t s', Exec isa (masksWide P.callee H) σ t s' ∧ abiPreserved σ s' ∧ (aheadL H m).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun _ h₀ => WP.seq (WP.mono (call1_ok hp hH hH' h₀) fun _ h₁ =>
    WP.seq (WP.mono (tst_ok h₁) fun _ h₂ => WP.seq (WP.mono (others_ok hp P hH hH' h₂) fun _ h₃ => epi_ok hp hm h₃))))
  exact ⟨t, s', he, abiPreserved_of_exec hx he hF.2, hF.1⟩

/-! ## Constant time -/

theorem mid_regs {m : Nat} {I : State → State → Prop} (hI : ∀ σ s, I σ s → Mid σ s) {x y : State}
    (h : Rel2 (aheadL H m).pre (aheadL H m).pub I x y) : ∀ r ∈ [Reg.r12, .r13, .rbx], x.gpr r = y.gpr r := by
  obtain ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [(hI _ _ h₁).r12, (hI _ _ h₂).r12]; exact hq.2.2.2.1
  · rw [(hI _ _ h₁).r13, (hI _ _ h₂).r13]; exact hq.2.1
  · rw [(hI _ _ h₁).rbx, (hI _ _ h₂).rbx]; exact hq.2.2.2.2.1

theorem ct (P : Proof.Sha3.X86_64.Permutation) {m : Nat} (hH : 5 ≤ H) (hH' : H ≤ 16) :
    ConstantTime isa (aheadL H m).pre (aheadL H m).pub (masksWide P.callee H) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := Arg1) (fun σ s hp h => by rw [h]; exact pro_ok hp)
    (taintRel [.rcx, .rsi, .r8] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
    (RelCT.seq (relInv (I' := Mid1) (fun σ s hp h => call1_ok hp hH hH' h)
      (RelCT.callEx VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.1 VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.2.1
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
    (RelCT.seq (relInv (I' := Tst) (fun σ s hp h => tst_ok h)
      (taintRel [.r12, .r13, .rbx] (fun _ _ h => mid_regs (fun _ _ h => h.mid) h) (hc := .block []) (by kernel_rfl)))
    (RelCT.seq (R := Rel2 (aheadL H m).pre (aheadL H m).pub (Mid2 H)) (RelCT.ite (fun s₁ s₂ ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => by
        rw [h₁.ne, h₂.ne, hq.2.2.2.2.2.2])
      (RelCT.mono (P := Rel2 (aheadL H m).pre (aheadL H m).pub Mid1)
        (RelCT.seq (relInv (I' := Arg2 H) (fun σ s hp h => args_ok hH' h)
          (taintRel [.r12, .r13, .rbx] (fun _ _ h => mid_regs (fun _ _ h => h.mid) h) (hc := .block []) (by kernel_rfl)))
        (relInv (I' := Mid2 H) (fun σ s hp h => call2_ok hp P hH hH' h)
          (RelCT.callEx (SpongeFn.absorbWith P).ok (SpongeFn.absorbWith P).ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_)))
        (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.mid, h₂.mid⟩) fun _ _ h => h)
      (RelCT.mono (P := Rel2 (aheadL H m).pre (aheadL H m).pub fun σ s => Mid1 σ s ∧ σ.gpr .r9 = 0)
        (relInv (I' := Mid2 H) (fun σ s _ h => WP.block_nil ⟨h.1.mid, h.1.out, fun h0 => absurd h.2 h0⟩)
          (taintRel [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (hc := .block []) (by kernel_rfl)))
        (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩ => by
          rw [h₁.ne] at hb
          have h0 : σ₁.gpr .r9 = 0 := eq_of_beq (by simpa only [Option.some.injEq, Bool.not_eq_false'] using hb)
          exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.mid, h0⟩, h₂.mid, hq.2.2.2.2.2.2 ▸ h0⟩) fun _ _ h => h))
      (taintRel [.r12, .r13, .rbx] (fun _ _ h => mid_regs (fun _ _ h => h.mid) h) (by taint_decide))))))
  · subst h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hq.2.2.2.1, hq.2.1, hq.2.2.2.2.1]
  · have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.mid.same .rsp (by simp), h₂.mid.same .rsp (by simp)]; exact hq.2.2.2.2.2.1
    refine ⟨_, _, _, _, (pre1 p₁ hH h₁).1, (pre1 p₂ hH h₂).1, ?_, (cov1 p₁ hH h₁.mid).1, (cov1 p₁ hH h₁.mid).2,
      (cov1 p₂ hH h₂.mid).1, (cov1 p₂ hH h₂.mid).2, hsp⟩
    simp only [aheadK, VG.Proof.MlDsa.X86_64.Sample.Ahead.aheadC, State.withRegions_gpr, State.callEntry_rsp,
      ce_gpr _ (by decide : Reg.rdi ≠ .rsp), ce_gpr _ (by decide : Reg.rsi ≠ .rsp), ce_gpr _ (by decide : Reg.rdx ≠ .rsp),
      ce_gpr _ (by decide : Reg.rcx ≠ .rsp), ce_gpr _ (by decide : Reg.r8 ≠ .rsp), hsp,
      h₁.arg .rdi (by simp), h₂.arg .rdi (by simp), h₁.arg .rsi (by simp), h₂.arg .rsi (by simp), h₁.arg .rdx (by simp), h₂.arg .rdx (by simp),
      h₁.arg .rcx (by simp), h₂.arg .rcx (by simp), h₁.arg .r8 (by simp), h₂.arg .r8 (by simp)]
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, trivial⟩
  · have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.mid.mid.same .rsp (by simp), h₂.mid.mid.same .rsp (by simp)]; exact hq.2.2.2.2.2.1
    refine ⟨_, _, _, _, absorb_pre (args2 p₁ hH hH' h₁), absorb_pre (args2 p₂ hH hH' h₂), ?_, (cov2 p₁ hH h₁.mid.mid).1, (cov2 p₁ hH h₁.mid.mid).2,
      (cov2 p₂ hH h₂.mid.mid).1, (cov2 p₂ hH h₂.mid.mid).2, hsp⟩
    simp only [Proof.Sha3.absorbX86_64, State.withRegions_gpr, State.callEntry_rsp,
      ce_gpr _ (by decide : Reg.rdi ≠ .rsp), ce_gpr _ (by decide : Reg.rsi ≠ .rsp), ce_gpr _ (by decide : Reg.rdx ≠ .rsp),
      ce_gpr _ (by decide : Reg.rcx ≠ .rsp), ce_gpr _ (by decide : Reg.r8 ≠ .rsp), ce_gpr _ (by decide : Reg.r9 ≠ .rsp), hsp,
      h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx, h₁.rcx, h₂.rcx, h₁.r8, h₂.r8, h₁.r9, h₂.r9,
      hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, and_self]

theorem verified (P : Proof.Sha3.X86_64.Permutation) {m : Nat} (hH : H = 7 ∨ H = 9) (hm : m ≤ 7)
    (hx : (masksWide P.callee H).allInstrs (fun i => !loadsMxcsr i) = true) : Verified X86_64.target (masksWide P.callee H) (aheadL H m) :=
  have h1 : 5 ≤ H := by omega_using [hH]
  have h2 : H ≤ 16 := by omega_using [hH]
  ⟨correct P h1 h2 hm hx, ct P h1 h2, VG.Proof.MlDsa.X86_64.Sample.Lanes.sat hH m⟩

end VG.Proof.MlDsa.X86_64.Sample.Wide
