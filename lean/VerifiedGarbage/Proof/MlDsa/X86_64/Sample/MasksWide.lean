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
# ML-DSA on x86-64: `vg_mldsa_masks_ahead7` with AVX-512, proven

`masksWide` meets the contract of the four-lane functions, `aheadL`: `Mid` is what holds between
its calls, `call1_ok` the one of `vg_mldsa_masks_ahead8`, from its contract, and `call2_ok` that of the
sponge, which `others_ok` makes unless there is no hash.

`Split` has what `MasksRegs` uses of four states kept in registers, and of the call of `vg_mldsa_masks_ahead8` that is all
there is to do without a hash.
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

/-! # Four states in registers -/

namespace Split

open VG.Impl.Sha3.X86_64.X4R (lreg)
open VG.Proof.MlKem.X86_64 (ifp ifn)
open VG.Proof.Sha3.X86_64.X4R (qz YUpd)
open VG.Proof.Sha3.X86_64.Shake34 (TU wp_cpK wp_unpK F_congr srcK_ne lreg_tmp tmps)

/-! ## The outputs of a block -/

section
variable {F : Nat → Nat → BitVec 64} {s : State} {is : List Instr} {P : State → Prop}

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

end

/-! ## Four states -/

/-- The message. -/
abbrev msgs (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rsi) 952

/-- The change of a state. -/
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

/-! ## Without the hash -/

section
variable {m : Nat} (hp : (aheadL 7 m).pre σ)
include hp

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

end

end Split

end VG.Proof.MlDsa.X86_64.Sample.Wide
