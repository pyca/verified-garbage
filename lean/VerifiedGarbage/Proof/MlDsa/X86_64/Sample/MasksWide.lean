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
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Steps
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
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Sha3.Stream
meta import VerifiedGarbage.Proof.Sha3.Arith

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead5` and `7` with AVX-512, proven

`masksWide` meets the contract of the four-lane functions, `aheadL`: `Mid` is what holds between
its calls, `call1_ok` the one of `vg_mldsa_masks_ahead8`, from its contract, and `call2_ok` that of the
sponge, which `others_ok` makes unless there is no hash.

`masksSplit` meets it too (`Split`): `Q` is what holds of its four states, of which those that are not the
message's are the eight states' `d` further on. `eight_ok` takes `Ahead.blocks_ok` to the first of them, `step_ok` is a
block and `swap_ok` the change of the states.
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
open VG.Proof.Sha3 (absorbN)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (kapOf seedK aheadK X)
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

variable {σ : State} {H : Nat} {g : Reg}

/-- What holds from the first call on. -/
structure Mid (g : Reg) (σ s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rbx : s.gpr .rbx = σ.gpr .r8
  r12 : s.gpr .r12 = σ.gpr .rcx
  r13 : s.gpr .r13 = σ.gpr .rsi
  r14 : s.gpr .r14 = σ.gpr g
  same : ∀ r ∈ [Reg.rsp, .rbp, .r15], s.gpr r = σ.gpr r
  sv : ∀ i < 4, s.mem.readW (sc σ (2368 + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.mem

/-- The first `m` outputs. -/
def Out (m : Nat) (σ s : State) : Prop := ∀ k < m, ∀ p < 680, s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) =
  sByte (seedK (bytesAt σ.mem (σ.gpr .rdi) 64) (kapOf σ) k) p

theorem Mid.keep {s s' : State} (h : Mid g σ s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14, .r15], r ∉ rs) : Mid g σ s' :=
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
theorem Mid.call {s s' : State} (h : Mid g σ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) (hf : Frame [oR σ, sR σ, ⟨sc σ 0, 2368⟩, kR σ] s.mem s'.mem) : Mid g σ s' := by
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
structure Arg1 (g : Reg) (n : Nat) (σ s : State) : Prop where
  mid : Mid g σ s
  arg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8], s.gpr r = σ.gpr r
  r9 : s.gpr .r9 = BitVec.ofNat 64 n
  fr : Frame [⟨sc σ 2368, 32⟩] σ.mem s.mem

theorem pro_ok (hg : g = .r9 ∨ g = .rdx) {n : Nat} (hn : n < 2 ^ 32) : WP isa (.block (pro g (BitVec.ofNat 32 n))) σ (Arg1 g n σ) := by
  have i0 := in_c hp (a := 2368) (n := 8) (by decide)
  have i1 := in_c hp (a := 2376) (n := 8) (by decide)
  have i2 := in_c hp (a := 2384) (n := 8) (by decide)
  have i3 := in_c hp (a := 2392) (n := 8) (by decide)
  rw [show pro g (BitVec.ofNat 32 n) = [.store (Impl.MlKem.X86_64.at_ .r8 2368) .rbx, .store (Impl.MlKem.X86_64.at_ .r8 2376) .r12,
    .store (Impl.MlKem.X86_64.at_ .r8 2384) .r13, .store (Impl.MlKem.X86_64.at_ .r8 2392) .r14, .mov .rbx (.reg .r8),
    .mov .r12 (.reg .rcx), .mov .r13 (.reg .rsi), .mov .r14 (.reg g), .mov32 .r9 (.imm (BitVec.ofNat 32 n))] from rfl]
  refine WP.mono (WP.keep (saved ++ [.r9]) (Q := fun s => s.mem = (((σ.mem.writeW (sc σ 2368) (σ.gpr .rbx)).writeW (sc σ 2376) (σ.gpr .r12)).writeW
      (sc σ 2384) (σ.gpr .r13)).writeW (sc σ 2392) (σ.gpr .r14) ∧ s.gpr .rbx = σ.gpr .r8 ∧ s.gpr .r12 = σ.gpr .rcx ∧ s.gpr .r13 = σ.gpr .rsi ∧ s.gpr .r14 = σ.gpr g ∧
      s.gpr .r9 = (BitVec.ofNat 32 n).setWidth 64)
    (by rcases hg with rfl | rfl <;> xrun [i0, i1, i2, i3]) (by rfl)) fun s ⟨⟨hm, hb, h12, h13, h14, h9⟩, k⟩ => ?_
  have hc : ∀ a, 2368 ≤ a → a + 8 ≤ 2400 → (⟨sc σ 2368, 32⟩ : Region).Contains (sc σ a) (64 / 8) := fun a h h' =>
    Offset.contains (σ.gpr .r8) h (by omega_using [h']) (by omega_using [h, h'])
  have hf : Frame [⟨sc σ 2368, 32⟩] σ.mem s.mem := by
    rw [hm]
    exact ((((Frame.refl _ _).writeW (by simp) _ (hc 2368 (by decide) (by decide))).writeW (by simp) _
      (hc 2376 (by decide) (by decide))).writeW (by simp) _ (hc 2384 (by decide) (by decide))).writeW (by simp) _
      (hc 2392 (by decide) (by decide))
  refine ⟨⟨k.2.1, k.2.2, hb, h12, h13, h14, fun r hr => k.gpr (by revert r; decide), fun i hi => ?_, hf.sub fun r hr => ?_⟩,
    fun r hr => k.gpr (by revert r; decide), h9.trans (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hn])), hf⟩
  · rw [hm]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [Mem.readW_writeW_self64, sc_off, Nat.reduceMul, Nat.reduceAdd] <;> rfl
  · rw [List.mem_singleton.mp hr]; exact ⟨cR σ, by simp, sub_c (by decide)⟩

/-! ## The first call -/

abbrev rd1 (σ : State) : List Region := [rhoR σ, ⟨σ.gpr .rsi, 680⟩]
abbrev wr1 (σ : State) : List Region := [⟨σ.gpr .rdx, 5440⟩, sR σ, ⟨σ.gpr .r8, 2368⟩]

theorem cover (hH : 5 ≤ H) : Covers (rd1 σ ++ wr1 σ) (σ.rd ++ σ.wr) ∧ Covers (wr1 σ) σ.wr := by
  rw [hp.1, hp.2.1]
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

theorem cov1 (hH : 5 ≤ H) {s : State} (h : Mid g σ s) : Covers (rd1 σ ++ wr1 σ) (s.rd ++ s.wr) ∧ Covers (wr1 σ) s.wr := by
  rw [h.rd, h.wr]; exact cover hp hH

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
theorem ce_frame {s : State} (h : Mid g σ s) : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.callEntry.mem :=
  h.frame.trans ((Frame.writeW (rs := [below (s.gpr .rsp) 8]) (Frame.refl _ _) (List.mem_singleton_self _) _
    (below_call _ (by omega_using []) (by omega_using []))).sub fun r hr => ⟨kR σ, by simp, by
      rw [List.mem_singleton.mp hr, h.same .rsp (by simp)]; exact sub_b8 _⟩)

/-- The contract of the first five blocks, from a state with the function's arguments. -/
theorem pre8 (hH : 5 ≤ H) {s : State} (hg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8], s.gpr r = σ.gpr r)
    (hf : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.mem) (hr : ∀ r ∈ [oR σ, sR σ, cR σ], (retR s).Disjoint r) {n : Nat} (h9 : s.gpr .r9 = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    aheadK.pre (s.withRegions (rd1 σ) (wr1 σ)) ∧ kapOf (s.withRegions (rd1 σ) (wr1 σ)) = kapOf σ := by
  have hk : kapOf (s.withRegions (rd1 σ) (wr1 σ)) = kapOf σ := by
    simp only [kapOf, State.withRegions_gpr, State.withRegions_mem, hg .rdi (by simp)]
    rw [(rho_eq hp hf).2]
  refine ⟨?_, hk⟩
  have so : Region.Sub ⟨σ.gpr .rdx, 5440⟩ (oR σ) := Region.sub_prefix (by decide)
  have ss : Region.Sub ⟨σ.gpr .r8, 2368⟩ (cR σ) := Region.sub_prefix (by decide)
  have sm : Region.Sub ⟨σ.gpr .rsi, 680⟩ (msgR σ H) := Region.sub_prefix (by omega_using [hH])
  have hc : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [h5]
  simp only [aheadK, VG.Proof.MlDsa.X86_64.Sample.Ahead.cnt, VG.Proof.MlDsa.X86_64.Sample.Ahead.aheadC]
  rw [hk]
  simp only [State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, hg .rdi (by simp), hg .rsi (by simp),
    hg .rdx (by simp), hg .rcx (by simp), hg .r8 (by simp), h9, hc]
  refine ⟨⟨trivial, trivial, hp.2.2.1, fun r hr' => ?_, (hp.2.2.2.2.2.2.1.sub_left so).sub_right ss, hp.2.2.2.2.2.2.2.1.sub_left so,
    hp.2.2.2.2.2.2.2.2.sub_right ss⟩, h1, h5⟩
  have key : ∀ r', r' ∈ [oR σ, sR σ, cR σ] → r.Sub r' → (rhoR σ).Disjoint r ∧ Region.Disjoint ⟨σ.gpr .rsi, 680⟩ r ∧
      Region.Disjoint ⟨s.gpr .rsp, 8⟩ r := fun r' h1 h2 => by
    obtain ⟨d1, d2, _, _⟩ := dis hp h1
    exact ⟨d1.sub_right h2, (d2.sub_left sm).sub_right h2, (hr r' h1).sub_right h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact key _ (by simp) so
  · exact key _ (by simp) fun _ h => h
  · exact key _ (by simp) ss

theorem pre1 (hH : 5 ≤ H) {n : Nat} (h1 : 1 ≤ n) (h5 : n ≤ 5) {s : State} (h : Arg1 g n σ s) : aheadK.pre (s.callEntry.withRegions (rd1 σ) (wr1 σ)) ∧
    kapOf (s.callEntry.withRegions (rd1 σ) (wr1 σ)) = kapOf σ :=
  pre8 hp hH (fun r hr => (ce_gpr s (by revert r; decide)).trans (h.arg r hr)) (ce_frame h.mid) (fun r hr => by
    rw [show retR s.callEntry = ⟨σ.gpr .rsp - 8, 8⟩ by rw [retR, State.callEntry_rsp, h.mid.same .rsp (by simp)]]
    exact (dis hp hr).2.2.2.sub_left (sub_ret _)) ((ce_gpr s (by decide)).trans h.r9) h1 h5

omit hp in
theorem nosp1 : NoSp Impl.MlDsa.X86_64.Sample.Ahead.masksAhead := nosp_of (by lit_decide)
omit hp in
theorem depth1 : Impl.MlDsa.X86_64.Sample.Ahead.masksAhead.depth = 0 := by lit_decide

/-- After the first call, of `n` blocks. -/
structure Mid1 (g : Reg) (n : Nat) (σ s : State) : Prop where
  mid : Mid g σ s
  out : ∀ k < 7, ∀ p < 136 * n, s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) =
    sByte (seedK (bytesAt σ.mem (σ.gpr .rdi) 64) (kapOf σ) k) p
  st : stateAt s.mem (σ.gpr .rcx) = absorbN 136 (bytesAt σ.mem (σ.gpr .rsi) 680) n
  lanes : ∀ k < 8, ∀ i < 25, s.mem.readW (sc σ (800 * (k / 4) + (32 * i + 8 * (k % 4)))) 64 = (X σ n k)[i]!

omit hp in
theorem Mid1.keep {n : Nat} {s s' : State} (h : Mid1 g n σ s) (hm : s'.mem = s.mem) (hk : Mid g σ s') : Mid1 g n σ s' :=
  ⟨hk, by rw [hm]; exact h.out, by rw [hm]; exact h.st, by rw [hm]; exact h.lanes⟩

/-- The states of the call are the function's. -/
theorem X_ce {s : State} (hg : ∀ r ∈ [Reg.rdi, .rsi], s.gpr r = σ.gpr r) (hf : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.mem) (hH : 5 ≤ H) (hH' : H ≤ 16)
    (hk : kapOf (s.withRegions (rd1 σ) (wr1 σ)) = kapOf σ) :
    bytesAt s.mem (σ.gpr .rsi) 680 = bytesAt σ.mem (σ.gpr .rsi) 680 ∧ ∀ n k, X (s.withRegions (rd1 σ) (wr1 σ)) n k = X σ n k := by
  have e := msg_eq hp hH' hf (a := 0) (n := 680) (by omega_using [hH])
  rw [BitVec.add_zero] at e
  refine ⟨e, fun n k => ?_⟩
  unfold X VG.Proof.MlDsa.X86_64.Sample.Ahead.B
  rw [hk]
  simp only [VG.Proof.MlDsa.X86_64.Sample.Ahead.msg, State.withRegions_gpr, State.withRegions_mem, hg .rdi (by simp), hg .rsi (by simp), e, (rho_eq hp hf).1]

theorem call1_ok (hH : 5 ≤ H) (hH' : H ≤ 16) {n : Nat} (h1 : 1 ≤ n) (h5 : n ≤ 5) {f : String} {s : State} (h : Arg1 g n σ s) :
    WP isa (.call f Impl.MlDsa.X86_64.Sample.Ahead.masksAhead) s (Mid1 g n σ) := by
  have hcv := cov1 hp hH h.mid
  obtain ⟨hpre, hk⟩ := pre1 hp hH h1 h5 h
  have hc : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [h5]
  obtain ⟨em, eX⟩ := X_ce hp (fun r hr => (ce_gpr s (by revert r; decide)).trans (h.arg r (by revert r; decide))) (ce_frame h.mid) hH hH' hk
  refine WP.call (k := aheadK) VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.1 nosp1 (by rw [depth1]; decide) hpre hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, _, hpost, hst, hln⟩ => ?_
  rw [depth1, h.mid.same .rsp (by simp)] at hf
  simp only [VG.Proof.MlDsa.X86_64.Sample.Ahead.at', VG.Proof.MlDsa.X86_64.Sample.Ahead.cnt, VG.Proof.MlDsa.X86_64.Sample.Ahead.msg, eX, hk,
    State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp), ce_gpr s (by decide : Reg.rcx ≠ .rsp), ce_gpr s (by decide : Reg.r8 ≠ .rsp),
    ce_gpr s (by decide : Reg.r9 ≠ .rsp), h.arg .rdi (by simp), h.arg .rsi (by simp), h.arg .rdx (by simp), h.arg .rcx (by simp), h.arg .r8 (by simp),
    h.r9, hc, hm₃, em, (rho_eq hp (ce_frame h.mid)).1] at hpost hst hln
  refine ⟨h.mid.call hp hrd hwr hcs (hf.sub fun r hr => ?_), hpost, hst, hln⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl
  · exact ⟨oR σ, by simp, Region.sub_prefix (by decide)⟩
  · exact ⟨sR σ, by simp, fun _ h => h⟩
  · exact ⟨⟨sc σ 0, 2368⟩, by simp, by rw [sc, BitVec.add_zero]; exact fun _ h => h⟩
  · exact ⟨kR σ, by simp, sub_b8 _⟩

/-! ## The second call -/

/-- Before the second call. -/
structure Arg2 (H : Nat) (σ s : State) : Prop where
  mid : Mid1 .r9 5 σ s
  rdi : s.gpr .rdi = σ.gpr .rcx
  rsi : s.gpr .rsi = BitVec.ofNat 64 136
  rdx : s.gpr .rdx = BitVec.ofNat 64 0
  rcx : s.gpr .rcx = σ.gpr .rsi + BitVec.ofNat 64 680
  r8 : s.gpr .r8 = BitVec.ofNat 64 (136 * H - 680)
  r9 : s.gpr .r9 = σ.gpr .r8

omit hp in
theorem args_ok (hH' : H ≤ 16) {s : State} (h : Mid1 .r9 5 σ s) : WP isa (.block (args H)) s (Arg2 H σ) := by
  have e : (BitVec.ofNat 32 (136 * H - 680)).setWidth 64 = BitVec.ofNat 64 (136 * H - 680) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hH']
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = σ.gpr .rcx ∧
      s'.gpr .rsi = BitVec.ofNat 64 136 ∧ s'.gpr .rdx = BitVec.ofNat 64 0 ∧ s'.gpr .rcx = σ.gpr .rsi + BitVec.ofNat 64 680 ∧
      s'.gpr .r8 = BitVec.ofNat 64 (136 * H - 680) ∧ s'.gpr .r9 = σ.gpr .r8)
    (by unfold args; xrun [h.mid.r12, h.mid.r13, h.mid.rbx, e]; rfl) rfl)
    fun s' ⟨⟨hm, h1, h2, h3, h4, h5, h6⟩, k⟩ => ⟨h.keep hm (h.mid.keep hm k (by decide)), h1, h2, h3, h4, h5, h6⟩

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

theorem cov2 (hH : 5 ≤ H) {s : State} (h : Mid g σ s) : Covers (rd2 H σ ++ wr2 σ) (s.rd ++ s.wr) ∧ Covers (wr2 σ) s.wr := by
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
structure Mid2 (g : Reg) (H m : Nat) (σ s : State) : Prop where
  mid : Mid g σ s
  out : Out m σ s
  st : σ.gpr .r9 ≠ 0 → stateAt s.mem (σ.gpr .rcx) = absorb 136 (bytesAt σ.mem (σ.gpr .rsi) (136 * H))

omit hp in
theorem rep_full {msg : List Byte} {q : Nat} (h : msg.length = 136 * q) : VG.Proof.Sha3.Rep 136 msg = absorb 136 msg := by
  rw [VG.Proof.Sha3.Rep, h, Nat.mul_div_cancel_left _ (by decide), List.drop_eq_nil_of_le (Nat.le_of_eq h), VG.Proof.Sha3.xorBytes_nil]

theorem call2_ok (P : Proof.Sha3.X86_64.Permutation) (hH : 5 ≤ H) (hH' : H ≤ 16) {f : String} {s : State} (h : Arg2 H σ s) :
    WP isa (.call f (Impl.Sha3.X86_64.Stream.absorbWith P.callee)) s (Mid2 .r9 H 7 σ) := by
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
      rw [VG.Proof.Sha3.repr_iff, rep_full (q := 5) (VG.Proof.MlKem.bytesAt_length _ _ _), VG.Proof.Sha3.absorb_eq, VG.Proof.MlKem.bytesAt_length]; exact h.mid.st
    have h1 := hR _ h0 (by rw [VG.Proof.MlKem.bytesAt_length])
    rw [e1, ← VG.Proof.MlKem.bytesAt_add, show 680 + (136 * H - 680) = 136 * H by omega_using [hH], VG.Proof.Sha3.repr_iff,
      rep_full (q := H) (VG.Proof.MlKem.bytesAt_length _ _ _)] at h1
    exact h1

/-! ## The branch -/

/-- Before the branch. -/
structure Tst (σ s : State) : Prop where
  mid : Mid1 .r9 5 σ s
  zf : s.zf = some (σ.gpr .r9 == 0)

omit hp in
theorem tst_ok {s : State} (h : Mid1 .r9 5 σ s) : WP isa (.block [.alu .test .r14 (.reg .r14)]) s (Tst σ) := by
  refine WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some (σ.gpr .r9 == 0) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr)
    (by xrun [h.mid.r14, BitVec.and_self]) fun s' ⟨hm, hz, hg, hr, hw⟩ => ?_
  have k : Keep [] s s' := ⟨fun r _ => congrFun hg r, hr, hw⟩
  exact ⟨h.keep hm (h.mid.keep hm k (by decide)), hz⟩

omit hp in
theorem Tst.ne {s : State} (h : Tst σ s) : isa.eval .ne s = some !(σ.gpr .r9 == 0) := by
  show s.zf.map _ = _
  rw [h.zf]; rfl

theorem others_ok (P : Proof.Sha3.X86_64.Permutation) (hH : 5 ≤ H) (hH' : H ≤ 16) {s : State} (h : Tst σ s) :
    WP isa (.ite .ne (others P.callee H) (.block [])) s (Mid2 .r9 H 7 σ) := by
  refine WP.ite _ h.ne (fun _ => WP.seq (WP.mono (args_ok hH' h.mid) fun _ h₂ => call2_ok hp P hH hH' h₂)) fun hb =>
    WP.block_nil ⟨h.mid.mid, h.mid.out, fun h0 => absurd (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb)) h0⟩

/-! ## The epilogue -/

theorem epi_ok {m' : Nat} (hm : m ≤ m') {s : State} (h : Mid2 g H m' σ s) : WP isa (.block epi) s fun s' => (aheadL H m).post σ s' ∧ gprPreserved σ s' := by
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
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp (.inl rfl) (n := 5) (by decide)) fun _ h₀ => WP.seq (WP.mono (call1_ok hp hH hH' (by decide) (by decide) h₀) fun _ h₁ =>
    WP.seq (WP.mono (tst_ok h₁) fun _ h₂ => WP.seq (WP.mono (others_ok hp P hH hH' h₂) fun _ h₃ => epi_ok hp hm h₃))))
  exact ⟨t, s', he, abiPreserved_of_exec hx he hF.2, hF.1⟩

/-! ## Constant time -/

theorem mid_regs {m : Nat} {I : State → State → Prop} (hI : ∀ σ s, I σ s → Mid .r9 σ s) {x y : State}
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
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := Arg1 .r9 5) (fun σ s hp h => by rw [h]; exact pro_ok hp (.inl rfl) (by decide))
    (taintRel [.rcx, .rsi, .r8] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
    (RelCT.seq (relInv (I' := Mid1 .r9 5) (fun σ s hp h => call1_ok hp hH hH' (by decide) (by decide) h)
      (RelCT.callEx VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.1 VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.2.1
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
    (RelCT.seq (relInv (I' := Tst) (fun σ s hp h => tst_ok h)
      (taintRel [.r12, .r13, .rbx] (fun _ _ h => mid_regs (fun _ _ h => h.mid) h) (hc := .block []) (by kernel_rfl)))
    (RelCT.seq (R := Rel2 (aheadL H m).pre (aheadL H m).pub (Mid2 .r9 H 7)) (RelCT.ite (fun s₁ s₂ ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => by
        rw [h₁.ne, h₂.ne, hq.2.2.2.2.2.2])
      (RelCT.mono (P := Rel2 (aheadL H m).pre (aheadL H m).pub (Mid1 .r9 5))
        (RelCT.seq (relInv (I' := Arg2 H) (fun σ s hp h => args_ok hH' h)
          (taintRel [.r12, .r13, .rbx] (fun _ _ h => mid_regs (fun _ _ h => h.mid) h) (hc := .block []) (by kernel_rfl)))
        (relInv (I' := Mid2 .r9 H 7) (fun σ s hp h => call2_ok hp P hH hH' h)
          (RelCT.callEx (SpongeFn.absorbWith P).ok (SpongeFn.absorbWith P).ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_)))
        (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.mid, h₂.mid⟩) fun _ _ h => h)
      (RelCT.mono (P := Rel2 (aheadL H m).pre (aheadL H m).pub fun σ s => Mid1 .r9 5 σ s ∧ σ.gpr .r9 = 0)
        (relInv (I' := Mid2 .r9 H 7) (fun σ s _ h => WP.block_nil ⟨h.1.mid, h.1.out, fun h0 => absurd h.2 h0⟩)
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
    refine ⟨_, _, _, _, (pre1 p₁ hH (by decide) (by decide) h₁).1, (pre1 p₂ hH (by decide) (by decide) h₂).1, ?_, (cov1 p₁ hH h₁.mid).1, (cov1 p₁ hH h₁.mid).2,
      (cov1 p₂ hH h₂.mid).1, (cov1 p₂ hH h₂.mid).2, hsp⟩
    simp only [aheadK, VG.Proof.MlDsa.X86_64.Sample.Ahead.aheadC, State.withRegions_gpr, State.callEntry_rsp,
      ce_gpr _ (by decide : Reg.rdi ≠ .rsp), ce_gpr _ (by decide : Reg.rsi ≠ .rsp), ce_gpr _ (by decide : Reg.rdx ≠ .rsp),
      ce_gpr _ (by decide : Reg.rcx ≠ .rsp), ce_gpr _ (by decide : Reg.r8 ≠ .rsp), hsp,
      h₁.arg .rdi (by simp), h₂.arg .rdi (by simp), h₁.arg .rsi (by simp), h₂.arg .rsi (by simp), h₁.arg .rdx (by simp), h₂.arg .rdx (by simp),
      h₁.arg .rcx (by simp), h₂.arg .rcx (by simp), h₁.arg .r8 (by simp), h₂.arg .r8 (by simp),
      ce_gpr _ (by decide : Reg.r9 ≠ .rsp), h₁.r9, h₂.r9]
    exact ⟨⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, trivial⟩, trivial⟩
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


/-! # Eight states, then four -/

namespace Split

open VG.Impl.MlDsa.X86_64.Sample
open VG.Impl.Sha3.X86_64.Shake34 (xorBlockK srcK cpK shufK outK)
open VG.Impl.Sha3.X86_64.X4R (lreg rcInit)
open VG.X86_64 (byte_readW)
open VG.Proof.MlKem.X86_64 (wp_countdown)
open VG.Proof.MlKem.X86_64 (ifp ifn)
open VG.Proof.Sha3 (iterF iterF_succ byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.Seed66 (A0 sByte_A0)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov32i wp_nil wp_addi wp_subi wp_test wp_mov)
open VG.Proof.Sha3.X86_64.X4 (la)
open VG.Proof.Sha3.X86_64.X4R (qz Same YUpd)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok)
open VG.Proof.Sha3.X86_64.Shake34 (TU wp_cpK wp_shufK wp_unpK wp_e5st quad_wr F_congr srcK_ne lreg_tmp keep_upd tmps wp_scal xorK_regs XK_block saveK_regs)
open VG.Spec.Sha3 (keccakF xorBytes)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (X_seed B B_length vol)

/-! ## The outputs of a block -/

section
variable {o : Addr} {F : Nat → Nat → BitVec 64} {s₀ s : State} {G : Nat → Nat → Prop} {is : List Instr} {P : State → Prop}

/-- `vshufi32x4 d, a, b, 0x44`: the low halves of `a` and `b`. -/
theorem wp_halves {d a b : XReg} (k : ∀ s', YUpd true s s' (.lo d) (fun j => qz s (.lo (if j < 4 then a else b)) (j % 4)) → WP isa (.block is) s' P) :
    WP isa (.block (.zop (.vshufi32x4 d a b 0x44) :: is)) s P := by
  have e : ∀ c < 4, ((0x44 : BitVec 8).extractLsb' (2 * c) 2).toNat = c % 2 := by decide
  refine VG.X86_64.Steps.WP.cons rfl (k _ (YUpd.setVz s (.lo d) (shuf4Lanes (s.zlane a) (s.zlane b) 0x44) fun j hj => ?_))
  rw [shuf4Lanes, e _ (by omega_using [hj]), qz, show j % 4 / 2 = j / 2 % 2 by omega_using [], show j % 4 % 2 = j % 2 by omega_using []]
  by_cases h : j < 4
  · rw [ifp (show j / 2 < 2 by omega_using [h]), ifp h]; rfl
  · rw [ifn (show ¬ j / 2 < 2 by omega_using [h]), ifn h]; rfl

theorem wp_halvesK {d : XReg} {i : Nat} (hi : i + 2 < 25) (hF : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = F k i)
    (k : ∀ s', TU [.xmm14, .xmm15, d] s s' → (∀ j < 8, qz s' (.lo d) j = F (j % 4) (i + 2 * (j / 4))) → WP isa (.block is) s' P) :
    WP isa (.block (halvesK d i ++ is)) s P := by
  unfold halvesK
  rw [List.append_assoc, List.append_assoc]
  refine wp_cpK fun s₁ u₁ v₁ => wp_cpK fun s₂ u₂ v₂ => wp_halves fun s₃ u₃ => k s₃ ((u₁.trans u₂).trans (.of u₃)) fun j hj => ?_
  have hq : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have hq' : j % 4 < 8 := Nat.lt_trans hq (by decide)
  rw [u₃.val j hj]
  by_cases h : j < 4
  · rw [ifp h, u₂.other _ (fun t ht => by
      rw [List.mem_singleton.mp ht]; exact fun e => srcK_ne i (by omega_using [hi]) (VReg.lo.inj e)) _ hq', v₁ _ hq', hF i (by omega_using [hi]) _ hq]
    exact F_congr rfl (by omega_using [h])
  · rw [ifn h, v₂ _ hq', u₁.other _ (fun t ht => by rw [List.mem_singleton.mp ht]; exact lreg_tmp _ hi _ (by decide)) _ hq', hF _ hi _ hq]
    exact F_congr rfl (by omega_using [h, hj])

/-- The regions at `o` of a block of outputs 1 to 3. -/
abbrev blk3 (o : Addr) : List Region := (List.range 3).map fun k => ⟨o + BitVec.ofNat 64 (680 * (k + 1)), 136⟩

/-- `o` is where `s` writes them. -/
structure Out3 (o : Addr) (s : State) : Prop where
  r8 : s.gpr .r8 = o
  wr : ∀ a, a + 64 ≤ 2176 → InRegions s.wr (o + BitVec.ofNat 64 a) 64

/-- While the lanes `G` of the states `F` in the registers are written. -/
structure X3 (o : Addr) (F : Nat → Nat → BitVec 64) (s₀ : State) (G : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [] s₀ s
  regs : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = F k i
  fr : Frame (blk3 o) s₀.mem s.mem
  row : ∀ k, 1 ≤ k → k < 4 → ∀ i < 17, G k i → s.mem.readW (o + BitVec.ofNat 64 (680 * k + 8 * i)) 64 = F k i

theorem X3.tu {s' : State} (h : X3 o F s₀ G s) {ts : List XReg} (hts : ∀ t ∈ ts, t ∈ tmps) (hu : TU ts s s') : X3 o F s₀ G s' :=
  ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [hu.same.gpr], hu.same.rd, hu.same.wr⟩).mono (by simp),
    fun i hi k hk => (hu.other _ (fun t ht => lreg_tmp i hi t (hts t ht)) k (Nat.lt_trans hk (by decide))).trans (h.regs i hi k hk),
    by rw [hu.same.mem]; exact h.fr, by rw [hu.same.mem]; exact h.row⟩

theorem wp_out3 (ho : Out3 o s₀) (h : X3 o F s₀ G s) {b k : Nat} (h1 : 1 ≤ k) (hk : k < 4) (hb : b + 8 ≤ 17) {r : XReg}
    (hv : ∀ j < 8, qz s (.lo r) j = F k (b + j))
    (kont : ∀ s', X3 o F s₀ (fun k' i => G k' i ∨ k' = k ∧ b ≤ i ∧ i < b + 8) s' → (∀ r j, qz s' r j = qz s r j) → WP isa (.block is) s' P) :
    WP isa (.block (outK 680 b k r :: is)) s P := by
  have ha : s.ea (at_ .r8 (680 * k + 8 * b)) = o + BitVec.ofNat 64 (680 * k + 8 * b) := by rw [ea_at, h.keep.gpr (by decide), ho.r8]
  have hin : InRegions s.wr (o + BitVec.ofNat 64 (680 * k + 8 * b)) 64 := by
    rw [h.keep.2.2]; exact ho.wr _ (by omega_using [hk, hb])
  refine wp_e5st ha hin fun s' g hm r' w' hq => kont s' ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [g], r', w'⟩).mono (by simp),
    fun i hi k hk => (hq _ _).trans (h.regs i hi k hk), ?_, ?_⟩ hq
  · rw [hm]
    refine h.fr.writeW (List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega_using [h1, hk]), rfl⟩) _ ?_
    rw [Nat.sub_add_cancel h1]
    exact Offset.contains _ (by omega_using []) (by omega_using [hb]) (by omega_using [hb, hk])
  · intro k' h1' hk' i hi hG
    by_cases e : k' = k ∧ b ≤ i ∧ i < b + 8
    · obtain ⟨rfl, h1, h2⟩ := e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hj : j < 8 := by omega_using [h2]
      rw [hm, ← hv j hj, show 680 * k' + 8 * (b + j) = 680 * k' + 8 * b + 8 * j by omega_using [], ← Offset.add_add _ (680 * k' + 8 * b) (8 * j)]
      exact quad_wr _ _ (s.vz (.lo r)) hj
    · rw [hm, Mem.readW_writeW_sep (Offset.sep _ (n := 8) (k := 64) (by omega_using [e, hi, hb]) (by omega_using [hk', hi]) (by omega_using [hk, hb])) (by decide)]
      exact h.row k' h1' hk' i hi (hG.resolve_right e)

/-- The quadwords of eight lanes of the four states, those of two states in a register. -/
theorem wp_quads {b : Nat} (hb : b + 8 ≤ 17) (hF : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = F k i)
    (k : ∀ s', TU tmps s s' → (∀ j < 8, qz s' (.lo .xmm14) j = F (2 * (j / 2 % 2) + false.toNat) (b + 2 * (j / 4) + j % 2)) →
      (∀ j < 8, qz s' (.lo .xmm15) j = F (2 * (j / 2 % 2) + false.toNat) (b + 4 + 2 * (j / 4) + j % 2)) →
      (∀ j < 8, qz s' (.lo .xmm10) j = F (2 * (j / 2 % 2) + true.toNat) (b + 2 * (j / 4) + j % 2)) →
      (∀ j < 8, qz s' (.lo .xmm11) j = F (2 * (j / 2 % 2) + true.toNat) (b + 4 + 2 * (j / 4) + j % 2)) → WP isa (.block is) s' P) :
    WP isa (.block (halvesK .xmm10 b ++ (halvesK .xmm11 (b + 1) ++ (halvesK .xmm12 (b + 4) ++ (halvesK .xmm13 (b + 5) ++
      unpK false .xmm14 .xmm10 .xmm11 :: unpK true .xmm10 .xmm10 .xmm11 :: unpK false .xmm15 .xmm12 .xmm13 :: unpK true .xmm11 .xmm12 .xmm13 :: is))))) s P := by
  have reg : ∀ {ts : List XReg} {t t' : State}, (∀ r ∈ ts, r ∈ tmps) → TU ts t t' → (∀ i < 25, ∀ k < 4, qz t (lreg i) k = F k i) →
      ∀ i < 25, ∀ k < 4, qz t' (lreg i) k = F k i := fun hts u h i hi k hk =>
    (u.other _ (fun r hr => lreg_tmp i hi r (hts r hr)) k (Nat.lt_trans hk (by decide))).trans (h i hi k hk)
  refine wp_halvesK (by omega_using [hb]) hF fun s₁ u₁ v₁ => ?_
  have h₁ := reg (by decide) u₁ hF
  refine wp_halvesK (by omega_using [hb]) h₁ fun s₂ u₂ v₂ => ?_
  have h₂ := reg (by decide) u₂ h₁
  refine wp_halvesK (by omega_using [hb]) h₂ fun s₃ u₃ v₃ => ?_
  have h₃ := reg (by decide) u₃ h₂
  refine wp_halvesK (by omega_using [hb]) h₃ fun s₄ u₄ v₄ => ?_
  replace v₁ : ∀ j < 8, qz s₄ (.lo .xmm10) j = F (j % 4) (b + 2 * (j / 4)) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, u₃.other _ (by decide) j hj, u₂.other _ (by decide) j hj, v₁ j hj]
  replace v₂ : ∀ j < 8, qz s₄ (.lo .xmm11) j = F (j % 4) (b + 1 + 2 * (j / 4)) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, u₃.other _ (by decide) j hj, v₂ j hj]
  replace v₃ : ∀ j < 8, qz s₄ (.lo .xmm12) j = F (j % 4) (b + 4 + 2 * (j / 4)) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, v₃ j hj]
  have t4 := ((u₁.trans u₂).trans u₃).trans u₄
  clear u₁ u₂ u₃ u₄ h₁ h₂ h₃
  -- Pairs of lanes of two of the states.
  have unp : ∀ {t : State} {a a' : XReg} {c : Nat} (odd : Bool), (∀ j < 8, qz t (.lo a) j = F (j % 4) (c + 2 * (j / 4))) →
      (∀ j < 8, qz t (.lo a') j = F (j % 4) (c + 1 + 2 * (j / 4))) → ∀ j < 8,
      qz t (.lo (if j % 2 = 0 then a else a')) (2 * (j / 2) + odd.toNat) = F (2 * (j / 2 % 2) + odd.toNat) (c + 2 * (j / 4) + j % 2) := by
    intro t a a' c odd x y j hj
    have ho : odd.toNat < 2 := by cases odd <;> decide
    have hq : 2 * (j / 2) + odd.toNat < 8 := by omega_using [ho, hj]
    by_cases e : j % 2 = 0
    · rw [ifp e, x _ hq]; exact F_congr (by omega_using [ho]) (by omega_using [e, ho])
    · rw [ifn e, y _ hq]; exact F_congr (by omega_using [ho]) (by omega_using [e, ho])
  refine wp_unpK (odd := false) fun s₅ u₅ => wp_unpK (odd := true) fun s₆ u₆ => wp_unpK (odd := false) fun s₇ u₇ => wp_unpK (odd := true) fun s₈ u₈ => ?_
  have w₅ : ∀ j < 8, qz s₅ (.lo .xmm14) j = _ := fun j hj => (u₅.val j hj).trans (unp false v₁ v₂ j hj)
  have w₆ : ∀ j < 8, qz s₆ (.lo .xmm10) j = _ := fun j hj => (u₆.val j hj).trans (unp true
    (fun j hj => (u₅.other _ (by decide) j hj).trans (v₁ j hj)) (fun j hj => (u₅.other _ (by decide) j hj).trans (v₂ j hj)) j hj)
  have t6 := (TU.of u₅).trans (.of u₆)
  have w₇ : ∀ j < 8, qz s₇ (.lo .xmm15) j = _ := fun j hj => (u₇.val j hj).trans (unp false
    (fun j hj => (t6.other _ (by decide) j hj).trans (v₃ j hj)) (fun j hj => (t6.other _ (by decide) j hj).trans (v₄ j hj)) j hj)
  have t7 := t6.trans (.of u₇)
  have w₈ : ∀ j < 8, qz s₈ (.lo .xmm11) j = _ := fun j hj => (u₈.val j hj).trans (unp true
    (fun j hj => (t7.other _ (by decide) j hj).trans (v₃ j hj)) (fun j hj => (t7.other _ (by decide) j hj).trans (v₄ j hj)) j hj)
  have t8 := ((TU.of u₆).trans (.of u₇)).trans (.of u₈)
  have x₁ := fun j hj => (t8.other (.lo .xmm14) (by decide) j hj).trans (w₅ j hj)
  have x₂ := fun j hj => ((TU.of u₈).other (.lo .xmm15) (by decide) j hj).trans (w₇ j hj)
  have x₃ := fun j hj => (((TU.of u₇).trans (.of u₈)).other (.lo .xmm10) (by decide) j hj).trans (w₆ j hj)
  exact k s₈ (((t4.trans t7).trans (.of u₈)).mono (by decide)) x₁ x₂ x₃ w₈

/-- Eight lanes of a state, from `wp_quads`. -/
theorem shuf_val {t : State} {a a' : XReg} {b : Nat} (odd o : Bool) (x : ∀ j < 8, qz t (.lo a) j = F (2 * (j / 2 % 2) + odd.toNat) (b + 2 * (j / 4) + j % 2))
    (y : ∀ j < 8, qz t (.lo a') j = F (2 * (j / 2 % 2) + odd.toNat) (b + 4 + 2 * (j / 4) + j % 2)) (j : Nat) (hj : j < 8) :
    qz t (.lo (if j < 4 then a else a')) (4 * (j / 2 % 2) + 2 * o.toNat + j % 2) = F (2 * o.toNat + odd.toNat) (b + j) := by
  have ho' : o.toNat < 2 := by cases o <;> decide
  have hq : 4 * (j / 2 % 2) + 2 * o.toNat + j % 2 < 8 := by omega_using [ho']
  by_cases e : j < 4
  · rw [ifp e, x _ hq]; exact F_congr (by omega_using [ho']) (by omega_using [e, ho'])
  · rw [ifn e, y _ hq]; exact F_congr (by omega_using [ho']) (by omega_using [e, hj, ho'])

/-- Eight lanes of three of the states to their outputs. -/
theorem rows3_ok (hO : Out3 o s₀) (h : X3 o F s₀ G s) {b : Nat} (hb : b + 8 ≤ 17) :
    WP isa (.block (rows3 680 b)) s (X3 o F s₀ fun k i => G k i ∨ b ≤ i ∧ i < b + 8) := by
  unfold rows3
  refine wp_quads hb h.regs fun s₈ t8 x₁ x₂ x₃ w₈ => ?_
  have h₈ := h.tu (fun _ h => h) t8
  -- The three outputs.
  refine wp_shufK fun t₁ a₁ => wp_out3 hO (h₈.tu (by decide) (.of a₁)) (by decide) (by decide) hb
    (fun j hj => (a₁.val j hj).trans (shuf_val false true x₁ x₂ j hj)) fun t₂ h₂ q₂ => ?_
  have y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₂ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₂ _ _).trans (a₁.other _ (fun e => hr (VReg.lo.inj e)) j hj)
  refine wp_shufK fun t₃ a₃ => wp_out3 hO (h₂.tu (by decide) (.of a₃)) (by decide) (by decide) hb
    (fun j hj => (a₃.val j hj).trans (shuf_val true false (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj)) fun t₄ h₄ q₄ => ?_
  replace y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₄ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₄ _ _).trans ((a₃.other _ (fun e => hr (VReg.lo.inj e)) j hj).trans (y r hr j hj))
  refine wp_shufK fun t₅ a₅ => wp_out3 hO (h₄.tu (by decide) (.of a₅)) (by decide) (by decide) hb
    (fun j hj => (a₅.val j hj).trans (shuf_val true true (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj)) fun t₆ h₆ _ => wp_nil ?_
  refine ⟨h₆.keep, h₆.regs, h₆.fr, fun k h1 hk i hi hG => h₆.row k h1 hk i hi ?_⟩
  rcases hG with hG | hG
  · exact .inl (.inl (.inl hG))
  · rcases (by omega_using [h1, hk] : k = 1 ∨ k = 2 ∨ k = 3) with e | e | e
    · exact .inl (.inr ⟨e, hG⟩)
    · exact .inl (.inl (.inr ⟨e, hG⟩))
    · exact .inr ⟨e, hG⟩

end

/-! ## Four states -/

section
variable (σ : State)
/-- The message. -/
abbrev msgs : List Byte := bytesAt σ.mem (σ.gpr .rsi) 952
/-- State `k`: the message's after `q` blocks, or that of the seed of `k + d` after `c`. -/
def T (d c q k : Nat) : Spec.Sha3.State := if k = 0 then absorbN 136 (msgs σ) q else X σ c (k + d)

/-- What holds before a block. -/
structure Q (d c q : Nat) (D : Nat → Nat → Prop) (s : State) : Prop where
  mid : Mid .rdx σ s
  rdi : s.gpr .rdi = sc σ 792
  r8 : s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (680 * d + 136 * c)
  r11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * q)
  regs : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = (T σ d c q k)[i]!
  sv : ∀ i < 25, ∀ k < 4, s.mem.readW (la (sc σ 800) i k) 64 = (X σ 3 (k + 4))[i]!
  out : ∀ j, 1 ≤ j → j < 7 → ∀ p < 680, D j p → s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * j + p)) = sByte (B σ j) p
end

variable {d c q : Nat} {D : Nat → Nat → Prop}

theorem Q.upd {d' c' q' : Nat} {s s' : State} (h : Q σ d c q D s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) (h8 : s'.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (680 * d' + 136 * c'))
    (h11 : s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * q')) (hr : ∀ i < 25, ∀ k < 4, qz s' (lreg i) k = (T σ d' c' q' k)[i]!) :
    Q σ d' c' q' D s' :=
  ⟨h.mid.keep hm hk fun r hr h => (by decide : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14, .r15], r ∉ [Reg.rax, .rdx, .r8, .r10, .r11]) r hr (hrs r h),
    (hk.gpr fun h => absurd (hrs _ h) (by decide)).trans h.rdi,
    h8, h11, hr, by rw [hm]; exact h.sv, by rw [hm]; exact h.out⟩

/-- State `k` before its permutation. -/
def Y (σ : State) (d c q k : Nat) : Spec.Sha3.State := if k = 0 then xorBytes (absorbN 136 (msgs σ) q) (Spec.Sha3.block 136 (msgs σ) q) else X σ c (k + d)

theorem Y_perm (d c q k : Nat) : keccakF (Y σ d c q k) = T σ d (c + 1) (q + 1) k := by
  unfold Y T
  by_cases h : k = 0
  · rw [ifp h, ifp h, ← absorbN_succ]
  · have h' : k + d ≠ 0 := by omega_using [h]
    rw [ifn h, ifn h, X_seed h', X_seed h', iterF_succ]

section
variable {m : Nat} (hp : (aheadL 7 m).pre σ)
include hp

theorem in_msg {s : State} (hk : Mid .rdx σ s) {a n : Nat} (h : a + n ≤ 952) : InRegions (s.rd ++ s.wr) (σ.gpr .rsi + BitVec.ofNat 64 a) n :=
  ⟨msgR σ 7, by rw [hk.rd, hp.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

/-- Absorb a block, and permute. -/
theorem perm_ok (hq : q < 7) {s : State} (h : Q σ d c q D s) : WP isa (.block xorBlockK) s fun s₁ => WP isa (.block rcInit) s₁ fun s₂ =>
    WP isa (.loop (.block (Impl.Sha3.X86_64.X4R.body false)) .ne) s₂ fun s' => s'.mem = s.mem ∧ Keep [.rax, .rdx] s s' ∧
      ∀ i < 25, ∀ k < 4, qz s' (lreg i) k = (T σ d (c + 1) (q + 1) k)[i]! := by
  refine WP.mono (xorK_regs (F := fun k i => qz s (lreg i) k) (fun _ _ _ _ => rfl) h.r11 fun i hi => by
    rw [Offset.add_add]; exact in_msg hp h.mid (by omega_using [hq, hi])) fun s₁ ⟨r, hm, hk⟩ => ?_
  have hd : ∀ r ∈ [oR σ, sR σ, cR σ, kR σ], (msgR σ 7).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [(dis hp (by simp)).2.1, (dis hp (by simp)).2.1, (dis hp (by simp)).2.1, hp.2.2.2.2.2.1]
  have r₁ : ∀ i < 25, ∀ k < 4, qz s₁ (lreg i) k = (Y σ d c q k)[i]! := fun i hi k hk => by
    rw [r i hi k (Nat.lt_trans hk (by decide)), XK_block (A := absorbN 136 (msgs σ) q) (M := σ.mem) (N := 952) (by omega_using [hq]) hi
      (fun e => by rw [h.regs i hi k hk, T, ifp e]) fun i hi => h.mid.frame.readW (Offset.contains_base _ (show 136 * q + 8 * i + 8 ≤ 952 by omega_using [hq, hi])
        (by omega_using [hq, hi])) hd (by decide), Y]
    by_cases e : k = 0
    · rw [ifp e, ifp e]
    · rw [ifn e, ifn e, h.regs i hi k hk, T, ifn e]
  refine WP.mono (Proof.Sha3.X86_64.X4R.init_ok (w := false) (A := Y σ d c q) (Same.refl s₁) r₁) fun s₂ ⟨st, r⟩ =>
    WP.mono (Proof.Sha3.X86_64.X4R.rounds_ok st r) fun s' h' => ⟨h'.st.mem.trans hm, (hk.trans (rs' := [.rax, .rdx]) ⟨fun g hg =>
      h'.st.rest g (fun e => hg (by simp [e])) (fun e => hg (by simp [e])), h'.st.rd, h'.st.wr⟩).mono (by simp), fun i hi k hk => ?_⟩
  rw [← Y_perm]
  exact (h'.regs i hi k hk).trans rfl

/-- The outputs of a block, of the states after it. -/
theorem ext_ok (hd : d ≤ 3) (hc : c < 5) (hD : ∀ j, d + 1 ≤ j → j < d + 4 → ∀ p < 136 * c, D j p) {s₀ s : State} (h : Q σ d c q D s₀) (hm : s.mem = s₀.mem)
    (hk : Keep [.rax, .rdx] s₀ s) (hr : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = (T σ d (c + 1) (q + 1) k)[i]!) :
    WP isa (.block ([0, 8, 9].flatMap (rows3 680))) s fun s' => Keep [.rax, .rdx] s₀ s' ∧ (∀ i < 25, ∀ k < 4, qz s' (lreg i) k = (T σ d (c + 1) (q + 1) k)[i]!) ∧
      Mid .rdx σ s' ∧ (∀ i < 25, ∀ k < 4, s'.mem.readW (la (sc σ 800) i k) 64 = (X σ 3 (k + 4))[i]!) ∧
      ∀ j, 1 ≤ j → j < 7 → ∀ p < 680, D j p ∨ d + 1 ≤ j ∧ j < d + 4 ∧ p < 136 * (c + 1) →
        s'.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * j + p)) = sByte (B σ j) p := by
  have hO : Out3 (σ.gpr .rdx + BitVec.ofNat 64 (680 * d + 136 * c)) s := ⟨(hk.gpr (by decide)).trans h.r8, fun a ha => by
    rw [hk.2.2, h.mid.wr, hp.2.1, Offset.add_add]
    exact ⟨oR σ, by simp, Offset.contains_base _ (by omega_using [ha, hc, hd]) (by omega_using [ha, hc, hd])⟩⟩
  have hx : WP isa (.block ([0, 8, 9].flatMap (rows3 680))) s (X3 (σ.gpr .rdx + BitVec.ofNat 64 (680 * d + 136 * c))
      (fun k i => (T σ d (c + 1) (q + 1) k)[i]!) s fun _ _ => True) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [WP.block_append_iff]
    refine WP.mono (rows3_ok (G := fun _ _ => False) hO ⟨Keep.refl _ _, hr, Frame.refl _ _, fun _ _ _ _ _ h => h.elim⟩ (by decide)) fun s₁ h₁ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rows3_ok hO h₁ (by decide)) fun s₂ h₂ => ?_
    refine WP.mono (rows3_ok hO h₂ (by decide)) fun s₃ h₃ => ⟨h₃.keep, h₃.regs, h₃.fr, fun k h1 hk i hi _ => h₃.row k h1 hk i hi ?_⟩
    omega_using [hi]
  refine WP.mono hx fun s' u => ?_
  have hR : ∀ r ∈ blk3 (σ.gpr .rdx + BitVec.ofNat 64 (680 * d + 136 * c)), ∃ k, 1 ≤ k ∧ k < 4 ∧ r = ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + d) + 136 * c), 136⟩ := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k + 1, Nat.le_add_left _ _, Nat.succ_lt_succ (List.mem_range.mp hk), by
      rw [Offset.add_add, show 680 * d + 136 * c + 680 * (k + 1) = 680 * (k + 1 + d) + 136 * c by omega_using []]⟩
  have hf : Frame [oR σ] s.mem s'.mem := u.fr.sub fun r hr => by
    obtain ⟨k, _, hk, rfl⟩ := hR r hr
    exact ⟨oR σ, by simp, Offset.sub_base _ (by omega_using [hk, hc, hd])⟩
  rw [hm] at hf
  have hk' : Keep [.rax, .rdx] s₀ s' := (hk.trans u.keep).mono (by simp)
  refine ⟨hk', u.regs, ?_, fun i hi k hk => ?_,
    fun j h1 h7 p hp' hj => ?_⟩
  · exact h.mid.call hp hk'.2.1 hk'.2.2 (fun r hr => hk'.gpr (by revert r; decide)) (hf.sub fun r hr => ⟨r, List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)), fun _ h => h⟩)
  · rw [hf.readW (r := cR σ) (by
        rw [la, Offset.add_add]
        exact Offset.contains_base _ (by omega_using [hi, hk]) (by omega_using [hi, hk])) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.1.symm) (by decide)]
    exact h.sv i hi k hk
  · by_cases e : (d + 1 ≤ j ∧ j < d + 4) ∧ 136 * c ≤ p ∧ p < 136 * (c + 1)
    · obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
      obtain ⟨k, rfl⟩ : ∃ k, j = k + d := ⟨j - d, by omega_using [e1]⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le e3
      have hr' : r < 136 := by omega_using [e4]
      have h0 : k ≠ 0 := by omega_using [e1]
      have hj : r % 8 < 8 := Nat.mod_lt _ (by decide)
      have hrow := u.row k (by omega_using [e1]) (by omega_using [e2]) (r / 8) (by omega_using [hr']) trivial
      have hb := congrArg (fun x => x.extractLsb' (8 * (r % 8)) 8) hrow
      rw [byte_readW _ _ (by omega_using [hj]), Offset.add_add, Offset.add_add, T, ifn h0, X_seed (by omega_using [h0]), getElem!_eq _ (show r / 8 < 25 by omega_using [hr']),
        ← byteOf_eq _ (show r / 8 < 25 by omega_using [hr']) hj, Nat.div_add_mod] at hb
      rw [show 680 * (k + d) + (136 * c + r) = 680 * d + 136 * c + (680 * k + 8 * (r / 8) + r % 8) by omega_using [], hb, sByte_A0 (B_length _) hr']
    · have hD' : D j p := by
        rcases hj with hj | hj
        · exact hj
        · exact hD j hj.1 hj.2.1 p (by omega_using [e, hj])
      have := u.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * j + p), 1⟩) (fun r hr => by
        obtain ⟨k', h1', hk', rfl⟩ := hR r hr
        exact Offset.disjoint _ (by omega_using [e, h1', hk', hp', hc]) (by omega_using [h7, hp']) (by omega_using [hk', hc, hd])) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this, hm]
      exact h.out j h1 h7 p hp' hD'

/-! ## The change of the states -/

omit hp in
theorem wp_blend {is : List Instr} {s : State} {P : State → Prop} {d a b : VReg} (hk : s.kreg .k1 = 1)
    (k : ∀ s', YUpd true s s' d (fun i => if i = 0 then qz s b i else qz s a i) → s'.kreg = s.kreg → WP isa (.block is) s' P) :
    WP isa (.block (.vpblendmq d .k1 a b :: is)) s P := by
  refine VG.X86_64.Steps.WP.cons (s' := s.setVz d (maskBlendQ (s.kreg .k1) (s.vz a 0) (s.vz b 0) 0) (maskBlendQ (s.kreg .k1) (s.vz a 1) (s.vz b 1) 1)
    (maskBlendQ (s.kreg .k1) (s.vz a 2) (s.vz b 2) 2) (maskBlendQ (s.kreg .k1) (s.vz a 3) (s.vz b 3) 3)) rfl
    (k _ (YUpd.setVz s d (fun i => maskBlendQ (s.kreg .k1) (s.vz a i) (s.vz b i) i) fun i hi => ?_) (by cases d <;> rfl))
  have hb : ∀ n < 8, (1 : BitVec 64).getLsbD n = decide (n = 0) := by decide
  rw [hk, maskBlendQ, hb _ (by omega_using [hi]), hb _ (by omega_using [hi]), qz, qz]
  rcases (by omega_using [] : i % 2 = 0 ∨ i % 2 = 1) with e | e
  · rw [e, VG.Proof.Sha3.X86_64.X4.qword_app0]
    by_cases h : i = 0
    · rw [ifp h, ifp (by simp [h])]; rfl
    · rw [ifn h, ifn (by simp; omega_using [h, e])]; rfl
  · rw [e, VG.Proof.Sha3.X86_64.X4.qword_app1, ifn (show ¬ i = 0 by omega_using [e]), ifn (by simp)]; rfl

/-- After the first `n` lanes. -/
structure Sw (d c q : Nat) (σ s₀ : State) (n : Nat) (s : State) : Prop where
  mem : s.mem = s₀.mem
  keep : Keep [] s₀ s
  k1 : s.kreg .k1 = 1
  regs : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = (T σ (if i < n then 3 else d) (if i < n then 3 else c) q k)[i]!

theorem swap_ok (hd : 680 * d + 136 * c = 680) {s : State} (h : Q σ d c q D s) : WP isa (.block Wide.swap) s fun s' => Q σ 3 3 q D s' ∧ Keep [.rax, .r8] s s' := by
  unfold Wide.swap
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => (s'.mem = s.mem ∧ Keep [.rax, .r8] s s') ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 1768 ∧ s'.kreg .k1 = 1 ∧ ∀ r k, qz s' r k = qz s r k)
    (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl (wp_nil ⟨⟨rfl, fun r hr => ?_, rfl, rfl⟩, rfl, rfl, fun r k => ?_⟩)))) fun s₁ ⟨⟨m₁, k₁⟩, e8, ek, z₁⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (ite_eq_right hr.1).trans (ite_eq_right hr.2)
  · cases r <;> rfl
  refine WP.mono (wp_range_flatMap (M := isa) (Sw d c q σ s₁) (fun n t hn ht => ?_) 25 (Nat.le_refl _) s₁
    ⟨rfl, Keep.refl _ _, ek, fun i hi k hk => by rw [ifn (Nat.not_lt_zero _), ifn (Nat.not_lt_zero _), z₁, h.regs i hi k hk]⟩) fun s' h' => ?_
  · have hin : InRegions (t.rd ++ t.wr) (sc σ (792 + 32 * n)) 32 := by
      rw [ht.keep.2.1, ht.keep.2.2, k₁.2.1, k₁.2.2, h.mid.rd, h.mid.wr]
      obtain ⟨r, hr, hc⟩ := in_c hp (a := 792 + 32 * n) (n := 32) (by omega_using [hn])
      exact ⟨r, List.mem_append_right _ hr, hc⟩
    refine VG.X86_64.Steps.WP.cons (s' := t.setVy (.lo .xmm10) (t.mem.readW (sc σ (792 + 32 * n)) 256)) ?_ ?_
    · have ha : t.ea (at_ .rdi (32 * n)) = sc σ (792 + 32 * n) := by rw [ea_at, ht.keep.gpr (by simp), k₁.gpr (by decide), h.rdi, Offset.add_add]
      simp only [exec, ha, State.load256, hin, ite_true, Option.map_some]
    have u₂ := YUpd.setVy t (.lo .xmm10) (t.mem.readW (sc σ (792 + 32 * n)) 256) fun _ hi => Proof.Sha3.X86_64.X4R.qword_readW _ _ hi
    generalize e2 : t.setVy (.lo .xmm10) (t.mem.readW (sc σ (792 + 32 * n)) 256) = t₂ at u₂
    have ek₂ : t₂.kreg .k1 = 1 := by rw [← e2]; exact ht.k1
    refine wp_blend ek₂ fun t₃ u₃ e₃ => wp_nil ⟨u₃.mem.trans (u₂.mem.trans ht.mem), (ht.keep.trans ((keep_upd u₂).trans (keep_upd u₃))).mono (by simp),
      by rw [e₃, ek₂], fun i hi k hk => ?_⟩
    have hk8 : k < 8 := Nat.lt_trans hk (by decide)
    by_cases e : i = n
    · subst e
      rw [u₃.val k hk8, ifp (Nat.lt_succ_self _), ifp (Nat.lt_succ_self _)]
      by_cases e0 : k = 0
      · rw [ifp e0, u₂.other _ (lreg_tmp i hi _ (by decide)) k hk, ht.regs i hi k hk, T, T, ifp e0, ifp e0]
      · have := h.sv i hi (k - 1) (by omega_using [hk])
        rw [ifn e0, u₂.val k hk, ht.mem, m₁, T, ifn e0]
        rw [la, Offset.add_add, show 800 + (32 * i + 8 * (k - 1)) = 792 + 32 * i + 8 * k by omega_using [e0], show k - 1 + 4 = k + 3 by omega_using [e0]] at this
        rw [Offset.add_add]
        exact this
    · rw [u₃.other _ (Proof.Sha3.X86_64.X4R.lreg_ne hi hn e) k hk8, u₂.other _ (lreg_tmp i hi _ (by decide)) k hk, ht.regs i hi k hk]
      by_cases e' : i < n
      · rw [ifp e', ifp e', ifp (Nat.lt_succ_of_lt e'), ifp (Nat.lt_succ_of_lt e')]
      · rw [ifn e', ifn e', ifn (show ¬ i < n + 1 by omega_using [e, e']), ifn (show ¬ i < n + 1 by omega_using [e, e'])]
  · have k' := (k₁.trans h'.keep).mono (rs' := [.rax, .r8]) (by simp)
    refine ⟨h.upd (h'.mem.trans m₁) k' (by decide) ?_ ((k'.gpr (by decide)).trans h.r11) fun i hi k hk => ?_, k'⟩
    · rw [h'.keep.gpr (by simp), e8, h.r8, Offset.add_add, hd]
    · rw [h'.regs i hi k hk, ifp hi, ifp hi]

/-! ## The loop -/

omit hp in
/-- The pointers and the counter, and the comparison with 2. -/
theorem adv_ok {s : State} : WP isa (.block ([.alu .add .r8 (.imm 136), .alu .add .r11 (.imm 136), .alu .sub .r10 (.imm 1), .alu .cmp .r10 (.imm 2)] : List Instr)) s fun t =>
    ((t.mem = s.mem ∧ Keep [.r8, .r11, .r10] s t) ∧ t.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 136 ∧ t.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 136 ∧
      t.gpr .r10 = s.gpr .r10 - 1 ∧ t.zf = some (s.gpr .r10 - 1 - 2 == 0)) ∧ ∀ r k, qz t r k = qz s r k := by
  refine wp_scal (by rfl) (by rfl) (wp_addi fun s₅ u₅ => wp_addi fun s₆ u₆ => wp_subi fun s₇ u₇ z₇ => VG.X86_64.Steps.WP.cons rfl (wp_nil ?_))
  have e : s₆.gpr .r10 = s.gpr .r10 := by rw [u₆.other _ (by decide), u₅.other _ (by decide)]
  have e' : s₇.gpr .r10 = s.gpr .r10 - 1 := by rw [u₇.gpr, e]; rfl
  refine ⟨⟨u₇.mem.trans (u₆.mem.trans u₅.mem), fun r hr => ?_, u₇.rd.trans (u₆.rd.trans u₅.rd), u₇.wr.trans (u₆.wr.trans u₅.wr)⟩,
    (u₇.other .r8 (by decide)).trans ((u₆.other _ (by decide)).trans u₅.gpr), (u₇.other .r11 (by decide)).trans (u₆.gpr.trans (by rw [u₅.other _ (by decide)]; rfl)),
    e', congrArg (fun x => some (x - 2 == 0)) e'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact (u₇.other r hr.2.2).trans ((u₆.other r hr.2.1).trans (u₅.other r hr.1))

/-- The states of block `n` of the four. -/
def dN (n : Nat) : Nat := if n < 2 then 0 else 3
/-- The blocks they have squeezed. -/
def cN (n : Nat) : Nat := if n < 2 then 3 + n else 1 + n
/-- The bytes of output `j` before it. -/
def wN (n j : Nat) : Nat := 136 * if j < 4 then min (3 + n) 5 else max 3 (1 + n)

omit hp in
theorem idx_le : ∀ n < 4, dN n ≤ 3 ∧ cN n < 5 := by decide
omit hp in
theorem idx_done : ∀ n < 4, ∀ j < 7, dN n + 1 ≤ j → j < dN n + 4 → 136 * cN n ≤ wN n j := by decide
omit hp in
theorem idx_next : ∀ n < 4, ∀ j < 7, 1 ≤ j → wN (n + 1) j ≤ wN n j ∨ dN n + 1 ≤ j ∧ j < dN n + 4 ∧ wN (n + 1) j ≤ 136 * (cN n + 1) := by decide
omit hp in
theorem idx_same : ∀ n < 4, n ≠ 1 → dN (n + 1) = dN n ∧ cN (n + 1) = cN n + 1 := by decide

abbrev QN (σ : State) (n : Nat) : State → Prop := Q σ (dN n) (cN n) (3 + n) fun j p => p < wN n j

theorem step_ok {n : Nat} (hn : n < 4) {s : State} (h : QN σ n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (4 - n)) :
    WP isa block4 s fun s' => QN σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨hd, hc⟩ := idx_le n hn
  refine WP.seq (WP.mono (perm_ok hp (by omega_using [hn]) h) fun s₁ hr => WP.seq (WP.mono hr fun s₂ hr => WP.seq (WP.mono hr fun s₃ ⟨m₃, k₃, r₃⟩ => ?_)))
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok hp hd hc (fun j h1 h2 p hp' => Nat.lt_of_lt_of_le hp' (idx_done n hn j (by omega_using [h2, hd]) h1 h2)) h m₃ k₃ r₃) fun s₄ ⟨k₄, r₄, M₄, v₄, o₄⟩ => ?_
  refine WP.mono adv_ok fun s₅ ⟨⟨⟨m₅, k₅⟩, e8, e11, e10, z⟩, q₅⟩ => ?_
  have k₀ := k₄.trans k₅
  have hQ : Q σ (dN n) (cN n + 1) (3 + (n + 1)) (fun j p => p < wN (n + 1) j) s₅ := by
    refine ⟨M₄.keep m₅ k₅ (by decide), (k₀.gpr (by decide)).trans h.rdi, ?_, ?_,
      fun i hi k hk => (q₅ _ _).trans (r₄ i hi k hk), by rw [m₅]; exact v₄, fun j j1 j7 p hp' hj => ?_⟩
    · rw [e8, k₄.gpr (by decide), h.r8]; exact Offset.add_add _ _ _
    · rw [e11, k₄.gpr (by decide), h.r11]; exact Offset.add_add _ _ _
    · rw [m₅]
      exact o₄ j j1 j7 p hp' ((idx_next n hn j j7 j1).imp (Nat.lt_of_lt_of_le hj) fun h => ⟨h.1, h.2.1, Nat.lt_of_lt_of_le hj h.2.2⟩)
  have e : s₅.gpr .r10 = s.gpr .r10 - 1 := by rw [e10, k₄.gpr (by decide)]
  rw [k₄.gpr (by decide), h10] at z
  have hz : ∀ n < 4, (BitVec.ofNat 64 (4 - n) - 1 - 2 == 0) = decide (n = 1) := by decide
  rw [hz n hn] at z
  refine WP.seq (WP.mono (Q := fun s' : State => QN σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1) (WP.ite (decide (n = 1)) z (fun hb => ?_) fun hb => wp_nil ?_) fun s₆ ⟨h₆, e₆⟩ => ?_)
  · obtain rfl := of_decide_eq_true hb
    exact WP.mono (swap_ok hp (by decide) hQ) fun s₆ ⟨h₆, k₆⟩ => ⟨h₆, (k₆.gpr (by decide)).trans e⟩
  · obtain ⟨h3, h4⟩ := idx_same n hn (of_decide_eq_false hb)
    refine ⟨?_, e⟩
    rw [QN, h3, h4]; exact hQ
  · refine WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t : State => t.gpr = s₆.gpr ∧ t.mem = s₆.mem ∧ t.rd = s₆.rd ∧ t.wr = s₆.wr ∧ t.zf = some (s₆.gpr .r10 &&& s₆.gpr .r10 == 0))
      (wp_test fun t g m r w z => wp_nil ⟨g, m, r, w, z⟩)) fun t ⟨⟨g, m, r, w, z⟩, q₇⟩ => ?_
    rw [BitVec.and_self, e₆] at z
    exact ⟨h₆.upd m (rs := []) ⟨fun _ _ => by rw [g], r, w⟩ (by simp) (by rw [g]; exact h₆.r8) (by rw [g]; exact h₆.r11) fun i hi k hk => (q₇ _ _).trans (h₆.regs i hi k hk),
      by rw [g]; exact e₆, z⟩

/-! ## The eight states -/

theorem load4_ok {s : State} (h : Mid1 .rdx 3 σ s) : WP isa (.block load4) s fun s' => QN σ 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 4 := by
  unfold load4
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rdi, .r11, .r8] (Q := fun t => t.mem = s.mem ∧ t.gpr .rdi = σ.gpr .r8 ∧ t.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 408 ∧
      t.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 408)
    (by xrun [h.mid.rbx, h.mid.r13, h.mid.r14]; exact ⟨rfl, rfl⟩) (by rfl)) fun s₁ ⟨⟨m₁, e7, e11, e8⟩, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Proof.Sha3.X86_64.X4R.load_ok s₁ (σ.gpr .r8) (X σ 3) e7 (fun i hi => by rw [k₁.2.2, h.mid.wr]; exact in_c hp (by omega_using [hi])) fun i hi k hk => by
    have := h.lanes k (Nat.lt_trans hk (by decide)) i hi
    rwa [show 800 * (k / 4) + (32 * i + 8 * (k % 4)) = 32 * i + 8 * k by omega_using [hk], ← m₁] at this) fun s₂ ⟨k₂, r₂⟩ => ?_
  refine WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t : State => (t.mem = s₂.mem ∧ Keep [.rdi, .r10] s₂ t) ∧ t.gpr .rdi = sc σ 792 ∧ t.gpr .r10 = BitVec.ofNat 64 4)
    (wp_addi fun s₃ u₃ => wp_mov32i fun s₄ u₄ => wp_nil ⟨⟨u₄.mem.trans u₃.mem, fun r hr => ?_, u₄.rd.trans u₃.rd, u₄.wr.trans u₃.wr⟩, ?_, u₄.gpr⟩)) fun t ⟨⟨⟨mt, kt⟩, e7', e10⟩, qt⟩ => ⟨?_, e10⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (u₄.other r hr.2).trans (u₃.other r hr.1)
  · rw [u₄.other _ (by decide), u₃.gpr, k₂.gpr, e7]; rfl
  have m₂ : t.mem = s.mem := mt.trans (k₂.mem.trans m₁)
  have k : Keep [.rdi, .r11, .r8, .rdi, .r10] s t := k₁.trans (rs' := [.rdi, .r10]) ⟨fun r hr => (kt.gpr hr).trans (by rw [k₂.gpr]), kt.2.1.trans k₂.rd, kt.2.2.trans k₂.wr⟩
  refine ⟨h.mid.keep m₂ k (by decide), e7', ?_, ?_, fun i hi k hk => ?_, fun i hi k hk => ?_, fun j h1 h7 p _ hj => ?_⟩
  · rw [kt.gpr (by decide), k₂.gpr, e8]; rfl
  · rw [kt.gpr (by decide), k₂.gpr, e11]
  · rw [qt, r₂ i hi k hk, T]
    by_cases e : k = 0
    · rw [ifp e, X, ifp e, msgs, show (952 : Nat) = 680 + 272 from rfl, VG.Proof.MlKem.bytesAt_add, VG.Proof.Sha3.absorbN_append _ (by rw [VG.Proof.Sha3.bytesAt_length]; decide)]
    · rw [ifn e]; rfl
  · have := h.lanes (k + 4) (by omega_using [hk]) i hi
    rw [la, Offset.add_add, m₂]
    rwa [show 800 * ((k + 4) / 4) + (32 * i + 8 * ((k + 4) % 4)) = 800 + (32 * i + 8 * k) by omega_using [hk]] at this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [m₂, h.out j (by omega_using [h7]) p (Nat.lt_of_lt_of_le hj ((by decide : ∀ j < 7, wN 0 j ≤ 408) _ h7)), B, Nat.add_sub_cancel]

theorem split_ok (hm : m ≤ 6) : WP isa Wide.split σ fun s' => (aheadL 7 m).post σ s' ∧ gprPreserved σ s' := by
  refine WP.seq (WP.mono (pro_ok hp (.inr rfl) (n := 3) (by decide)) fun s₀ h₀ => WP.seq (WP.mono (call1_ok hp (by decide) (by decide) (by decide) (by decide) h₀) fun s₁ h₁ =>
    WP.seq (WP.mono (load4_ok hp h₁) fun s₂ ⟨h₂, h10⟩ => ?_)))
  refine WP.seq (WP.mono (wp_countdown (N := 4) (cnt := .r10) (by decide) (by decide) (QN σ) (fun n hn s h hc => step_ok hp hn h hc) (fun s h => h) (s := s₂) h₂ h10) fun s₃ h₃ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (saveK_regs (F := fun k i => qz s₃ (lreg i) k) (fun _ _ _ _ => rfl) h₃.mid.r12 fun i hi => by
    rw [h₃.mid.wr, hp.2.1]; exact ⟨sR σ, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩) fun s₄ h₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok s₄) fun s₅ ⟨hm', hk⟩ => epi_ok hp hm (m' := 6) (g := .rdx) ⟨(h₃.mid.call hp h₄.keep.2.1 h₄.keep.2.2 (fun r _ => h₄.keep.gpr (by simp)) (h₄.fr.sub fun r hr =>
    ⟨sR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩)).keep hm' hk (by simp), fun k hk' p hp' => ?_, fun _ => ?_⟩
  · rw [hm']
    have := h₄.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.1.sub_left (Offset.sub_base _ (by omega_using [hk', hp']))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    have hw : ∀ j < 7, wN 4 j = 680 := by decide
    rw [this, h₃.out (k + 1) (by omega_using []) (by omega_using [hk']) p hp' (by rw [hw _ (by omega_using [hk'])]; exact hp'), B, Nat.add_sub_cancel]
  · rw [hm', absorb_eq, VG.Proof.Sha3.bytesAt_length]
    refine Vector.ext fun i hi => ?_
    rw [stateAt, Vector.getElem_ofFn, h₄.row i hi, h₃.regs i hi 0 (by decide), T, ifp rfl, getElem!_eq _ hi]

/-! ## Without the hash -/

/-- The call, from a state whose registers but the count of blocks and whose memory are the function's. -/
theorem call8_ok (hm7 : m ≤ 7) {f : String} {s : State} (hg : ∀ r, r ≠ .r9 → s.gpr r = σ.gpr r) (h9 : s.gpr .r9 = BitVec.ofNat 64 5) (hm : s.mem = σ.mem) (hrd : s.rd = σ.rd) (hwr : s.wr = σ.wr)
    (h0 : σ.gpr .r9 = 0) :
    WP isa (.call f Impl.MlDsa.X86_64.Sample.Ahead.masksAhead) s (Lanes.Res 7 m σ) := by
  have hfe : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.callEntry.mem := by
    rw [← hm]
    exact (Frame.writeW (rs := [below (s.gpr .rsp) 8]) (Frame.refl _ _) (List.mem_singleton_self _) _
      (below_call _ (by omega_using []) (by omega_using []))).sub fun r hr => ⟨kR σ, by simp, by rw [List.mem_singleton.mp hr, hg _ (by decide)]; exact sub_b8 _⟩
  have hcv := cover hp (by decide)
  rw [← hrd, ← hwr] at hcv
  obtain ⟨hpre, hk⟩ := pre8 hp (by decide) (s := s.callEntry) (fun r hr => (ce_gpr s (by revert r; decide)).trans (hg r (by revert r; decide))) hfe (fun r hr => by
    rw [show retR s.callEntry = ⟨σ.gpr .rsp - 8, 8⟩ by rw [retR, State.callEntry_rsp, hg _ (by decide)]]
    exact (dis hp hr).2.2.2.sub_left (sub_ret _)) (n := 5) ((ce_gpr s (by decide)).trans h9) (by decide) (by decide)
  refine WP.call (k := aheadK) VG.Proof.MlDsa.X86_64.Sample.Ahead.verified.1 nosp1 (by rw [depth1]; decide) hpre hcv.1 hcv.2
    fun s₃ hrd' hwr' hcs hf _ ⟨s₃', hm₃, _, hpost, _⟩ => ?_
  rw [depth1, hg _ (by decide), hm] at hf
  refine ⟨⟨fun k hk' p hp' => ?_, fun h => absurd h0 h⟩, ⟨fun r hr => ?_, hrd'.trans hrd, hwr'.trans hwr⟩, hf.sub fun r hr => ?_⟩
  · have := hpost k (Nat.lt_of_lt_of_le hk' hm7) p (by
      simp only [VG.Proof.MlDsa.X86_64.Sample.Ahead.cnt, State.withRegions_gpr, ce_gpr s (by decide : Reg.r9 ≠ .rsp), h9]; exact hp')
    rw [hk] at this
    simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
      hg .rdi (by decide), hg .rdx (by decide), hm₃, (rho_eq hp hfe).1] at this
    exact this
  · rw [hcs r (by cases r <;> first | decide | exact absurd (by decide) hr), hg r fun e => hr (by rw [e]; decide)]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact ⟨oR σ, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨sR σ, by simp, fun _ h => h⟩
    · exact ⟨cR σ, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨kR σ, by simp, sub_b8 _⟩

omit hp in
/-- The contract says nothing of the flags. -/
theorem flags_ok {s : State} (hg : s.gpr = σ.gpr) (hm : s.mem = σ.mem) (hr : s.rd = σ.rd) (hw : s.wr = σ.wr) :
    ((aheadL 7 m).pre σ → (aheadL 7 m).pre s) ∧ ∀ s', (aheadL 7 m).post s s' ∧ gprPreserved s s' → (aheadL 7 m).post σ s' ∧ gprPreserved σ s' := by
  cases σ; cases s
  dsimp only at hg hm hr hw
  subst hg hm hr hw
  exact ⟨fun h => h, fun s' h => h⟩

theorem masksSplit_ok (hm : m ≤ 6) : WP isa masksSplit σ fun s' => (aheadL 7 m).post σ s' ∧ gprPreserved σ s' := by
  refine WP.seq (wp_test fun s₁ g m₁ r w z => wp_nil ?_)
  have hz : isa.eval .ne s₁ = some !(σ.gpr .r9 == 0) := by
    show s₁.zf.map _ = _
    rw [z, BitVec.and_self]; rfl
  refine WP.ite _ hz (fun _ => ?_) fun hb => WP.seq (wp_mov32i fun s₂ u => wp_nil (WP.mono (call8_ok hp (Nat.le_succ_of_le hm) (fun r hr => (u.other r hr).trans (by rw [g]))
    u.gpr (u.mem.trans m₁) (u.rd.trans r) (u.wr.trans w) (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb))) fun s' h => ⟨h.post, h.gpr hp⟩))
  obtain ⟨h1, h2⟩ := flags_ok (m := m) g m₁ r w
  exact WP.mono (split_ok (h1 hp) hm) h2

end

theorem verified : Verified X86_64.target masksSplit (aheadL 7 5) :=
  ⟨fun σ hp => by
      obtain ⟨t, s', he, h, hg⟩ := masksSplit_ok hp (by decide)
      exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he hg, h⟩,
    VG.Taint.constantTime (A := X86_64.taint) _ VG.Proof.MlDsa.X86_64.Sample.Lanes.agree (by taint_decide), VG.Proof.MlDsa.X86_64.Sample.Lanes.sat (.inl rfl) _⟩

end Split

end VG.Proof.MlDsa.X86_64.Sample.Wide
