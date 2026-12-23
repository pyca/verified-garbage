module

public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.MlDsa.Pack.Stream
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.Pack.Arith
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_pack`

The value of a coefficient `x` is `b - x`, plus `q` if that borrows
(`subModQ`), which is `b - (x mod± q)` for a reduced `x` (`Pack/Arith.lean`).
The loop is proven once for every width (`groups_ok`), and the function by
its five cases.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep retR pR dArg regsLo agree_regsLo
  gprPreserved_of toNat_setWidth64 xmm_setXmm)
open VG.Proof.MlDsa.X86_64.Arith (qV caddL caddV subD_toNat dword_caddV dword_psubd)
open VG.Impl.MlKem.X86_64 (bcast)
open VG.Proof.MlDsa.Pack

/-- `V b x` is `b - x` modulo `q` of reduced `b` and `x`. -/
def SubOk (V : BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ b x : BitVec 32, b.toNat < q → x.toNat < q → (V b x).toNat = (b.toNat + q - x.toNat) % q

/-- `b - x`, plus `q` if it borrows, as the code computes it in 32 bits. -/
def subModQ (b x : BitVec 32) : BitVec 32 :=
  b - x + (0#32 - BitVec.setWidth 32 (BitVec.ofBool (decide (b.toNat < x.toNat))) &&& qImm)

theorem subModQ_ok : SubOk subModQ := fun b x hb hx => by
  have hq : q = 8380417 := rfl
  rw [hq] at hb hx ⊢
  unfold subModQ
  by_cases h : b.toNat < x.toNat
  · have e : (0#32 - BitVec.setWidth 32 (BitVec.ofBool (decide (b.toNat < x.toNat))) &&& qImm) = 8380417#32 := by
      rw [decide_eq_true h]; decide
    rw [e, Nat.mod_eq_of_lt (by omega_arith)]
    bv_omega
  · have e : (0#32 - BitVec.setWidth 32 (BitVec.ofBool (decide (b.toNat < x.toNat))) &&& qImm) = 0#32 := by
      rw [decide_eq_false h]; decide
    rw [e, show (b.toNat + 8380417 - x.toNat) % 8380417 = b.toNat - x.toNat by omega_arith]
    bv_omega

/-- `b - x`, plus `q` if it is negative, as `bpVld` computes it. -/
def subModV (b x : BitVec 32) : BitVec 32 := caddL (b - x)

theorem subModV_ok : SubOk subModV := fun b x hb hx => (subD_toNat hb hx).trans (by
  have hq : q = 8380417 := rfl
  unfold Arith.condSub; rw [hq] at hb hx ⊢; split <;> omega_arith)

/-- The value of a word, for `b = B`. -/
abbrev bpVal (V : BitVec 32 → BitVec 32 → BitVec 32) (B : Nat) (w : BitVec 32) : Nat := (V (BitVec.ofNat 32 B) w).toNat

/-- `b` and `q` in the constants of `bpVld`. -/
def BpConsts (B : Nat) (s : State) : Prop :=
  (∀ j < 4, dword (s.xmm .xmm4) j = BitVec.ofNat 32 B) ∧ s.xmm .xmm5 = qV

theorem BpConsts.keep {B : Nat} (s s' : State) (h : Keep01 s s') (hs : BpConsts B s) : BpConsts B s' := by
  unfold BpConsts
  rw [h .xmm4 (by decide) (by decide), h .xmm5 (by decide) (by decide)]; exact hs

theorem bpPre_ok {B : Nat} (hB : B = 2 ∨ B = 4 ∨ B = 4096) (s : State) :
    WP isa (.block (bpPre B ++ ([.mov32 .rcx (.imm 32)] : List Instr))) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 8) ∧ s'.mem = s.mem ∧ BpConsts B s') ∧ Keep [.rax, .rcx] s s' := by
  refine WP.keep _ ?_ (by rcases hB with rfl | rfl | rfl <;> rfl)
  unfold bpPre bcast BpConsts
  rcases hB with rfl | rfl | rfl <;> vrunm <;> exact ⟨rfl, by decide, by decide⟩

theorem bpVld_ok (B : Nat) : VldOk bpVld (bpVal subModV B) (BpConsts B) := fun k s ⟨h4, h5⟩ hin => by
  refine WP.keep _ ?_ (by rfl)
  unfold bpVld
  vrunm [ea_at', hin, eval_movdqa]
  refine ⟨fun j hj => ?_, fun r h0 h1 => by simp only [xmm_setXmm, h0, h1, ite_false]⟩
  rw [h5]
  change (dword (caddV (XBinOp.eval .psubd (s.xmm .xmm4) _)) j).toNat = _
  rw [dword_caddV _ hj, dword_psubd _ _ hj, h4 j hj, dword_readW _ _ hj, off_add, bpVal, subModV,
    show 16 * k + 4 * j = 4 * (4 * k + j) by omega_arith]

theorem bpLd_ok (B : Nat) : LdOk (bpLd B) (bpVal subModQ B) := fun j s hin => by
  refine WP.keep _ ?_ (by rfl)
  unfold bpLd
  xrun [ea_at', hin]
  rw [toNat_setWidth64]
  rfl

theorem bpPro_ok (s : State) :
    WP isa (.block [.mov32 .rdx (.reg .rdx), .mov .r8 (.reg .rcx)]) s fun s' =>
      (dArg s' .rdx = dArg s .rdx ∧ s'.gpr .r8 = s.gpr .rcx ∧ s'.mem = s.mem) ∧ Keep [.rdx, .r8] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  xrun [dArg]

theorem mem_bitPackParams {a b : Nat} (h : (a, b) ∈ bitPackParams) :
    (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 4) ∨ (a = 4095 ∧ b = 4096) ∨ (a = 131071 ∧ b = 131072) ∨
      (a = 524287 ∧ b = 524288) := by
  simp only [bitPackParams, d, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  exact h

/-- The values the loop packs are those of `BitPack`. -/
theorem bitPack_vals {m : Mem} {f : Addr} (hr : Reduced m f) {b : Nat} (hb : b ≤ q / 2) {V : BitVec 32 → BitVec 32 → BitVec 32} (hV : SubOk V)
    (hle : ∀ i < n, modPm (coeffAt m f i).toNat q ≤ b) :
    ((polyAt m f).map fun c => modPm c.val q).toList.map (fun wi => ((b : Int) - wi).toNat) = vals (bpVal V b) m f := by
  obtain hbq : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; have : q = 8380417 := rfl; omega_arith
  rw [Vector.toList_map, polyAt, toList_ofFn (fun i => Fin.ofNat q (coeffAt m f i).toNat), List.map_map,
    List.map_map]
  refine List.map_congr_left fun i hi => ?_
  obtain hi := List.mem_range.mp hi
  obtain hx := hr i hi
  simp only [Function.comp_apply, Fin.val_ofNat, Nat.mod_eq_of_lt hx]
  rw [bpVal, hV _ _ (by omega_arith) hx, hbq, sub_modPm hx hb (hle i hi)]

/-- The loop of one width. -/
theorem bp_loop {s₀ : State} (hp : bitPackK.pre s₀) {V : BitVec 32 → BitVec 32 → BitVec 32} {d c nb B : Nat} {pre body : List Instr} {I : State → Prop}
    (hV : SubOk V) (hG : GroupOk body (bpVal V B) d c nb I) (hpre : ∀ s, WP isa (.block pre) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / c) ∧ s'.mem = s.mem ∧ I s') ∧ Keep [.rax, .rcx] s s')
    (hs : Shape d c nb) (hB : dArg s₀ .rdx = B) (hB19 : B ≤ 2 ^ 19) (hd : bitlen (dArg s₀ .rsi + B) = d) (s : State)
    (h1 : s.gpr .rdi = s₀.gpr .rdi) (h2 : s.gpr .r8 = s₀.gpr .rcx) (h3 : s.rd = s₀.rd) (h4 : s.wr = s₀.wr) (h5 : s.mem = s₀.mem) :
    WP isa (.seq (.block pre) (.loop (.block body) .ne)) s fun s' =>
      bitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -, hab, hlen, hred, hbnd⟩ := hp
  rw [hB, hd] at hlen
  have hq : q = 8380417 := rfl
  obtain hBq : (BitVec.ofNat 32 B).toNat = B := by rw [BitVec.toNat_ofNat]; omega_arith
  refine WP.mono (groups_ok hG hs (f := s₀.gpr .rdi) (o := s₀.gpr .rcx) (s₀ := s₀)
    (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr, hlen]; exact List.mem_singleton_self _) (by rw [← hlen]; exact hsep)
    (fun i hi => ?_) (hpre s) h1 h2 h3 h4 h5)
    fun s' ⟨hB', hf, _⟩ => ⟨?_, by rw [hlen]; exact hf⟩
  · obtain ⟨h₁, h₂⟩ := hbnd i hi
    rw [hB] at h₂
    obtain hx := hred i hi
    rw [bpVal, hV _ _ (by omega_arith) hx, hBq, ← sub_modPm hx (by omega_arith) h₂, ← hd, ← hB]
    exact lt_bitlen (sub_modPm_le h₁ (by rw [hB]; exact h₂))
  · show bytesAt s'.mem (s₀.gpr .rcx) (s₀.gpr .r8).toNat = bitPack _ _ _
    rw [hlen, hB', bitPack_eq, bitPack_vals hred (by omega_arith) hV (fun i hi => (hbnd i hi).2),
      hB, hd]

theorem bp_wp {s₀ : State} (hp : bitPackK.pre s₀) :
    WP isa Impl.MlDsa.X86_64.Pack.bitPack s₀ fun s' =>
      bitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := by
  have hab := hp.2.2.2.2.2.1
  unfold Impl.MlDsa.X86_64.Pack.bitPack
  refine WP.seq (WP.mono (bpPro_ok s₀) fun s₁ ⟨⟨dx₁, r8₁, m₁⟩, k₁⟩ => ?_)
  obtain di₁ : s₁.gpr .rdi = s₀.gpr .rdi := k₁.gpr (by decide)
  obtain cases := mem_bitPackParams hab
  refine sel_ok .rdx 2 _ _ s₁ (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_) (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_)
  · have e : dArg s₀ .rdx = 2 := by rw [← dx₁, lo_of_eq h]
    obtain ea : dArg s₀ .rsi = 2 := by omega_arith
    exact bp_loop hp subModV_ok (packVec_ok (bpVld_ok 2) BpConsts.keep (d := 3) (by decide)) (bpPre_ok (by decide))
      ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ e
      (by decide) (by rw [ea]; decide) s₂ (by rw [g₂, di₁]) (by rw [g₂, r8₁]) (by rw [rd₂, k₁.2.1])
      (by rw [wr₂, k₁.2.2]) (by rw [m₂, m₁])
  obtain n2 : dArg s₀ .rdx ≠ 2 := by rw [← dx₁]; exact lo_ne h
  obtain ds₂ : dArg s₂ .rdx = dArg s₀ .rdx := by unfold dArg; rw [g₂]; exact dx₁
  refine sel_ok .rdx 4 _ _ s₂ (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_) (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_)
  · have e : dArg s₀ .rdx = 4 := by rw [← ds₂, lo_of_eq h]
    obtain ea : dArg s₀ .rsi = 4 := by omega_arith
    exact bp_loop hp subModV_ok (packVec_ok (bpVld_ok 4) BpConsts.keep (d := 4) (by decide)) (bpPre_ok (by decide))
      ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ e
      (by decide) (by rw [ea]; decide) s₃ (by rw [g₃, g₂, di₁]) (by rw [g₃, g₂, r8₁])
      (by rw [rd₃, rd₂, k₁.2.1]) (by rw [wr₃, wr₂, k₁.2.2]) (by rw [m₃, m₂, m₁])
  obtain n4 : dArg s₀ .rdx ≠ 4 := by rw [← ds₂]; exact lo_ne h
  obtain ds₃ : dArg s₃ .rdx = dArg s₀ .rdx := by unfold dArg; rw [g₃]; exact ds₂
  refine sel_ok .rdx 4096 _ _ s₃ (fun s₄ ⟨g₄, m₄, rd₄, wr₄⟩ h => ?_) (fun s₄ ⟨g₄, m₄, rd₄, wr₄⟩ h => ?_)
  · have e : dArg s₀ .rdx = 4096 := by rw [← ds₃, lo_of_eq h]
    obtain ea : dArg s₀ .rsi = 4095 := by omega_arith
    exact bp_loop hp subModV_ok (packVec_ok (bpVld_ok 4096) BpConsts.keep (d := 13) (by decide)) (bpPre_ok (by decide))
      ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ e
      (by decide) (by rw [ea]; decide) s₄ (by rw [g₄, g₃, g₂, di₁]) (by rw [g₄, g₃, g₂, r8₁])
      (by rw [rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₄, m₃, m₂, m₁])
  obtain n4096 : dArg s₀ .rdx ≠ 4096 := by rw [← ds₃]; exact lo_ne h
  obtain ds₄ : dArg s₄ .rdx = dArg s₀ .rdx := by unfold dArg; rw [g₄]; exact ds₃
  refine sel_ok .rdx 131072 _ _ s₄ (fun s₅ ⟨g₅, m₅, rd₅, wr₅⟩ h => ?_) (fun s₅ ⟨g₅, m₅, rd₅, wr₅⟩ h => ?_)
  · have e : dArg s₀ .rdx = 131072 := by rw [← ds₄, lo_of_eq h]
    obtain ea : dArg s₀ .rsi = 131071 := by omega_arith
    exact bp_loop hp subModQ_ok (packBody_group (bpLd_ok 131072) (d := 18) (c := 4) (nb := 9) (by decide) rfl (by decide))
      (packPre_ok 4) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ e
      (by decide) (by rw [ea]; decide) s₅ (by rw [g₅, g₄, g₃, g₂, di₁]) (by rw [g₅, g₄, g₃, g₂, r8₁])
      (by rw [rd₅, rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₅, wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₅, m₄, m₃, m₂, m₁])
  · have n131072 : dArg s₀ .rdx ≠ 131072 := by rw [← ds₄]; exact lo_ne h
    obtain e : dArg s₀ .rdx = 524288 := by omega_arith
    obtain ea : dArg s₀ .rsi = 524287 := by omega_arith
    exact bp_loop hp subModQ_ok (packBody_group (bpLd_ok 524288) (d := 20) (c := 2) (nb := 5) (by decide) rfl (by decide))
      (packPre_ok 2) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ e
      (by decide) (by rw [ea]; decide) s₅ (by rw [g₅, g₄, g₃, g₂, di₁]) (by rw [g₅, g₄, g₃, g₂, r8₁])
      (by rw [rd₅, rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₅, wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₅, m₄, m₃, m₂, m₁])

theorem bitPack_correct (s : State) (hs : bitPackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Pack.bitPack s t s' ∧ abiPreserved s s' ∧ bitPackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := Impl.MlDsa.X86_64.Pack.bitPack)
    [.rax, .rcx, .rdx, .rdi, .r8, .r10, .r11] (bp_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf
    (by simpa using hs.2.2.2.2.1)), hb⟩

theorem bitPack_ct : ConstantTime isa bitPackK.pre bitPackK.pub Impl.MlDsa.X86_64.Pack.bitPack :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rcx, .r8, .rsp] [.rsi, .rdx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [hp.2.2.2.2.1, hp.2.2.2.2.2])
    (by taint_decide)

/-- A state satisfying the precondition. -/
def bitPackSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 2 | .rdx => 2 | .rcx => 0x2000 | .r8 => 96 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 96⟩]

theorem bitPack_implies : bitPackK.Implies (bitPackContract X86_64.abi) where
  pre := by sig_implies_pre [bitPackContract, bitPackSig, bitPackK, X86_64.abi, X86_64.argRegs]
  post := by sig_implies_post [bitPackContract, bitPackSig, bitPackK, X86_64.abi, X86_64.argRegs]
  pub := by sig_implies_pub [bitPackContract, bitPackSig, bitPackK, X86_64.abi, X86_64.argRegs]
  sat := by
    refine ⟨bitPackSat, ?_⟩
    sig_pre [bitPackContract, bitPackSig, X86_64.abi, X86_64.argRegs]
    and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | exact fun i _ => by rw [coeffAt_zero]; decide
      | (simp only [bitPackParams]; decide)
      | decide

theorem bitPack_verified : Verified X86_64.target Impl.MlDsa.X86_64.Pack.bitPack (bitPackContract X86_64.abi) :=
  Verified.of_correct bitPack_correct bitPack_ct bitPack_implies

end VG.Proof.MlDsa.X86_64.Pack

end

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_unpack` and `vg_mldsa_unpack_t1`, and with AVX2

The coefficient of a field `y` is `b - y`, plus `q` if that borrows
(`subModQ`), which is `b - y` in `ℤ_q` (`Pack/Arith.lean`), or `y · 2¹³`. The
loop is proven once for every width and body (`ugroups_ok`), and
`vg_mldsa_bit_unpack` by its five cases. The body of the AVX2 functions is
`UnpackY.vec_group`, for any width and any end (`UnpackY.FinY`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep retR pR dArg regsLo agree_regsLo
  gprPreserved_of rotr_toNat)
open VG.Proof.MlDsa.Pack

/-- The word `buFin B` stores for the field `y`. -/
abbrev buWord (B y : Nat) : BitVec 32 := subModQ (BitVec.ofNat 32 B) (BitVec.ofNat 32 y)

theorem buFin_ok (B d : Nat) : FinOk (buFin B) d (buWord B) := fun j s hout _ => by
  refine WP.keep _ ?_ (by rfl)
  unfold buFin
  xrun [ea_at', hout]
  rw [buWord, BitVec.ofNat_toNat]
  rfl

/-- The word `t1Fin` stores for the field `y`. -/
abbrev t1Word (y : Nat) : BitVec 32 := (BitVec.ofNat 32 y).rotateRight 19

theorem t1Fin_ok : FinOk t1Fin 10 t1Word := fun j s hout _ => by
  refine WP.keep _ ?_ (by rfl)
  unfold t1Fin
  xrun [ea_at', hout]
  rw [t1Word, BitVec.ofNat_toNat]

theorem buPro_ok (s : State) :
    WP isa (.block [.mov32 .rcx (.reg .rcx), .mov .rsi (.reg .r8)]) s fun s' =>
      (dArg s' .rcx = dArg s .rcx ∧ s'.gpr .rsi = s.gpr .r8 ∧ s'.mem = s.mem) ∧ Keep [.rcx, .rsi] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  xrun [dArg]

/-- A field of `d ≤ 20` bits of the input. -/
theorem field_lt (X d k : Nat) (hd : d ≤ 20) : X / 2 ^ (d * k) % 2 ^ d < 2 ^ 20 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by decide) hd)

theorem bu_wp {s₀ : State} (hp : bitUnpackK.pre s₀) :
    WP isa Impl.MlDsa.X86_64.Pack.bitUnpack s₀ fun s' =>
      bitUnpackK.post s₀ s' ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -, hab, hlen⟩ := hp
  obtain go : ∀ {d c nb B : Nat}, Shape d c nb → c ≤ 8 ∧ 2 ≤ nb ∧ (nb < 4 → d ≤ 9) → dArg s₀ .rcx = B → B ≤ 2 ^ 19 →
      bitlen (dArg s₀ .rdx + B) = d → ∀ s : State,
      s.gpr .rdi = s₀.gpr .rdi → s.gpr .rsi = s₀.gpr .r8 → s.rd = s₀.rd → s.wr = s₀.wr → s.mem = s₀.mem →
      WP isa (unpackLoop (buFin B) d c nb) s fun s' =>
        bitUnpackK.post s₀ s' ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
    intro d c nb B hs hu hB hB19 hd s h1 h2 h3 h4 h5
    rw [hB, hd] at hlen
    have hq : q = 8380417 := rfl
    refine WP.mono (ugroups_ok (unpackBody_group (buFin_ok B d) hs hu) hs (v := s₀.gpr .rdi) (p := s₀.gpr .r8) (s₀ := s₀)
      (by rw [hrd, hlen]; exact List.mem_append_left _ (List.mem_singleton_self _))
      (by rw [hwr]; exact List.mem_singleton_self _) (by rw [← hlen]; exact hsep) (packPre_ok c s) h1 h2 h3 h4 h5)
      fun s' ⟨hc, hf, _⟩ => ⟨?_, hf⟩
    show PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) (s₀.gpr .rsi).toNat) _ _))
    refine polyIs_of_toNat fun i hi => ?_
    obtain hy := field_lt (inNum s₀.mem (s₀.gpr .rdi) d) d i hs.d20
    have hy' := hy
    unfold inNum at hy'
    rw [hc i hi, buWord, subModQ_ok _ _ (by rw [BitVec.toNat_ofNat]; omega_using [hB19, hq]) (by rw [BitVec.toNat_ofNat]; omega_using [hq, hy]),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show B < 2 ^ 32 by omega_using [hB19]),
      Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using [hy]), toRq, Vector.getElem_map, bitUnpack_get _ _ _ hi,
      hlen, hB, hd, ofInt_sub (by omega_using [hq, hy'])]
  unfold Impl.MlDsa.X86_64.Pack.bitUnpack
  refine WP.seq (WP.mono (buPro_ok s₀) fun s₁ ⟨⟨cx₁, si₁, m₁⟩, k₁⟩ => ?_)
  obtain di₁ : s₁.gpr .rdi = s₀.gpr .rdi := k₁.gpr (by decide)
  obtain cases := mem_bitPackParams hab
  refine sel_ok .rcx 2 _ _ s₁ (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_) (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_)
  · have e : dArg s₀ .rcx = 2 := by rw [← cx₁, lo_of_eq h]
    obtain ea : dArg s₀ .rdx = 2 := by omega_using [cases, e]
    exact go (d := 3) (c := 8) (nb := 3) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide) e
      (by decide) (by rw [ea]; decide) s₂ (by rw [g₂, di₁]) (by rw [g₂, si₁]) (by rw [rd₂, k₁.2.1])
      (by rw [wr₂, k₁.2.2]) (by rw [m₂, m₁])
  obtain n2 : dArg s₀ .rcx ≠ 2 := by rw [← cx₁]; exact lo_ne h
  obtain ds₂ : dArg s₂ .rcx = dArg s₀ .rcx := by unfold dArg; rw [g₂]; exact cx₁
  refine sel_ok .rcx 4 _ _ s₂ (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_) (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_)
  · have e : dArg s₀ .rcx = 4 := by rw [← ds₂, lo_of_eq h]
    obtain ea : dArg s₀ .rdx = 4 := by omega_using [cases, e]
    exact go (d := 4) (c := 4) (nb := 2) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide) e
      (by decide) (by rw [ea]; decide) s₃ (by rw [g₃, g₂, di₁]) (by rw [g₃, g₂, si₁])
      (by rw [rd₃, rd₂, k₁.2.1]) (by rw [wr₃, wr₂, k₁.2.2]) (by rw [m₃, m₂, m₁])
  obtain n4 : dArg s₀ .rcx ≠ 4 := by rw [← ds₂]; exact lo_ne h
  obtain ds₃ : dArg s₃ .rcx = dArg s₀ .rcx := by unfold dArg; rw [g₃]; exact ds₂
  refine sel_ok .rcx 4096 _ _ s₃ (fun s₄ ⟨g₄, m₄, rd₄, wr₄⟩ h => ?_) (fun s₄ ⟨g₄, m₄, rd₄, wr₄⟩ h => ?_)
  · have e : dArg s₀ .rcx = 4096 := by rw [← ds₃, lo_of_eq h]
    obtain ea : dArg s₀ .rdx = 4095 := by omega_using [cases, e]
    exact go (d := 13) (c := 8) (nb := 13) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide) e
      (by decide) (by rw [ea]; decide) s₄ (by rw [g₄, g₃, g₂, di₁]) (by rw [g₄, g₃, g₂, si₁])
      (by rw [rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₄, m₃, m₂, m₁])
  obtain n4096 : dArg s₀ .rcx ≠ 4096 := by rw [← ds₃]; exact lo_ne h
  obtain ds₄ : dArg s₄ .rcx = dArg s₀ .rcx := by unfold dArg; rw [g₄]; exact ds₃
  refine sel_ok .rcx 131072 _ _ s₄ (fun s₅ ⟨g₅, m₅, rd₅, wr₅⟩ h => ?_) (fun s₅ ⟨g₅, m₅, rd₅, wr₅⟩ h => ?_)
  · have e : dArg s₀ .rcx = 131072 := by rw [← ds₄, lo_of_eq h]
    obtain ea : dArg s₀ .rdx = 131071 := by omega_using [cases, e]
    exact go (d := 18) (c := 4) (nb := 9) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide) e
      (by decide) (by rw [ea]; decide) s₅ (by rw [g₅, g₄, g₃, g₂, di₁]) (by rw [g₅, g₄, g₃, g₂, si₁])
      (by rw [rd₅, rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₅, wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₅, m₄, m₃, m₂, m₁])
  · have n131072 : dArg s₀ .rcx ≠ 131072 := by rw [← ds₄]; exact lo_ne h
    obtain e : dArg s₀ .rcx = 524288 := by omega_using [cases, n2, n4, n4096, n131072]
    obtain ea : dArg s₀ .rdx = 524287 := by omega_using [cases, e]
    exact go (d := 20) (c := 2) (nb := 5) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide) e
      (by decide) (by rw [ea]; decide) s₅ (by rw [g₅, g₄, g₃, g₂, di₁]) (by rw [g₅, g₄, g₃, g₂, si₁])
      (by rw [rd₅, rd₄, rd₃, rd₂, k₁.2.1]) (by rw [wr₅, wr₄, wr₃, wr₂, k₁.2.2]) (by rw [m₅, m₄, m₃, m₂, m₁])

theorem bitUnpack_correct (s : State) (hs : bitUnpackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Pack.bitUnpack s t s' ∧ abiPreserved s s' ∧ bitUnpackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := Impl.MlDsa.X86_64.Pack.bitUnpack)
    [.rax, .rcx, .rsi, .rdi, .r10, .r11] (bu_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf
    (by simpa using hs.2.2.2.2.1)), hb⟩

theorem bitUnpack_ct : ConstantTime isa bitUnpackK.pre bitUnpackK.pub Impl.MlDsa.X86_64.Pack.bitUnpack :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rsi, .r8, .rsp] [.rdx, .rcx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [hp.2.2.2.2.1, hp.2.2.2.2.2])
    (by taint_decide)

/-- A state satisfying the precondition. -/
def bitUnpackSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 96 | .rdx => 2 | .rcx => 2 | .r8 => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 96⟩]
  wr := [⟨0x2000, 1024⟩]

theorem bitUnpack_implies : bitUnpackK.Implies (bitUnpackContract X86_64.abi) where
  pre := by sig_implies_pre [bitUnpackContract, bitUnpackSig, bitUnpackK, X86_64.abi, X86_64.argRegs]
  post := by sig_implies_post [bitUnpackContract, bitUnpackSig, bitUnpackK, X86_64.abi, X86_64.argRegs]
  pub := by sig_implies_pub [bitUnpackContract, bitUnpackSig, bitUnpackK, X86_64.abi, X86_64.argRegs]
  sat := by
    refine ⟨bitUnpackSat, ?_⟩
    sig_pre [bitUnpackContract, bitUnpackSig, X86_64.abi, X86_64.argRegs]
    and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | (simp only [bitPackParams]; decide)
      | decide

theorem bitUnpack_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.bitUnpack (bitUnpackContract X86_64.abi) :=
  Verified.of_correct bitUnpack_correct bitUnpack_ct bitUnpack_implies

/-! ## `vg_mldsa_unpack_t1` -/

theorem t1_wp {s₀ : State} (hp : unpackT1K.pre s₀) :
    WP isa Impl.MlDsa.X86_64.Pack.unpackT1 s₀ fun s' =>
      unpackT1K.post s₀ s' ∧ Frame [pR (s₀.gpr .rsi)] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -⟩ := hp
  have hs : Shape 10 4 5 := ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
  refine WP.mono (ugroups_ok (unpackBody_group t1Fin_ok hs (by decide)) hs
    (v := s₀.gpr .rdi) (p := s₀.gpr .rsi) (s₀ := s₀)
    (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr]; exact List.mem_singleton_self _) hsep (packPre_ok 4 s₀) rfl rfl rfl rfl rfl) fun s' ⟨hc, hf, _⟩ => ⟨?_, hf⟩
  refine polyIs_of_toNat fun i hi => ?_
  obtain hy : inNum s₀.mem (s₀.gpr .rdi) 10 / 2 ^ (10 * i) % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  rw [hc i hi, t1Word, rotr_toNat _ (by decide) (by rw [BitVec.toNat_ofNat]; omega_using []), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using []), Vector.getElem_map, simpleBitUnpack_get _ _ hi,
    show bitlen t1Max = 10 by decide, ofInt_t1 hy]

theorem unpackT1_correct (s : State) (hs : unpackT1K.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Pack.unpackT1 s t s' ∧ abiPreserved s s' ∧ unpackT1K.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := Impl.MlDsa.X86_64.Pack.unpackT1)
    [.rax, .rcx, .rsi, .rdi, .r10, .r11] (t1_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf
    (by simpa using hs.2.2.2.2)), hb⟩

theorem unpackT1_ct : ConstantTime isa unpackT1K.pre unpackT1K.pub Impl.MlDsa.X86_64.Pack.unpackT1 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rsi, .rsp] [])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2])
      fun r hr => absurd hr List.not_mem_nil)
    (by taint_decide)

/-- A state satisfying the precondition. -/
def unpackT1Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 320⟩]
  wr := [⟨0x2000, 1024⟩]

theorem unpackT1_implies : unpackT1K.Implies (unpackT1Contract X86_64.abi) where
  pre := by sig_implies_pre [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
  post := by sig_implies_post [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
  pub := by sig_implies_pub [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
  sat := by
    refine ⟨unpackT1Sat, ?_⟩
    sig_pre [unpackT1Contract, unpackT1Sig, X86_64.abi, X86_64.argRegs]
    and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | decide

theorem unpackT1_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.unpackT1 (unpackT1Contract X86_64.abi) :=
  Verified.of_correct unpackT1_correct unpackT1_ct unpackT1_implies

/-! ## `vg_mldsa_bit_unpack_avx2` and `vg_mldsa_unpack_t1_avx2` -/

namespace UnpackY

open VG.Proof.MlKem.X86_64.S4 (LUpd GUpd wp_vbin wp_vvar wp_vst256 wp_vtbl wp_vins1 wp_vshift wp_addi' toNat_dword_ofBytes
  ext_app2)
open VG.Proof.MlKem (digits digits_lt mod_pow_div_mod)
open VG.Proof.MlKem.X86_64.D12Y (yconst_ok' wp_mov32i wp_subi' wp_vzu wp_vmovq)
open VG.Proof.Sha3.X86_64 (WP.cons)
open VG.Impl.MlKem.X86_64 (yconst)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Proof.MlDsa.X86_64.Arith (qV dword_pand)

/-- The widths. -/
abbrev Ds : List Nat := [3, 4, 10, 13, 18, 20]

/-- Two words of the table, from word `w` of the part for `d`. -/
abbrev tb (d w : Nat) : BitVec 128 := unpackTab.getD (8 * unpackRow d + w + 1) 0 ++ unpackTab.getD (8 * unpackRow d + w) 0

/-- `v` in each doubleword. -/
abbrev dup (v : BitVec 32) : BitVec 128 := ofDwords v v v v

/-- The constants for fields of `d` bits. -/
structure Cst (d : Nat) (s : State) : Prop where
  m : ∀ l < 2, s.lane .xmm2 l = tb d (2 * l)
  c : ∀ l < 2, s.lane .xmm3 l = tb d (4 + 2 * l)
  k : ∀ l < 2, s.lane .xmm4 l = dup (BitVec.ofNat 32 (2 ^ d - 1))

/-- Only `ymm0` and `ymm1` changed. -/
def Keep2 (s s' : State) : Prop := ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → ∀ l < 2, s'.lane r l = s.lane r l

theorem Keep2.trans {s s' s'' : State} (h : Keep2 s s') (h' : Keep2 s' s'') : Keep2 s s'' :=
  fun r h0 h1 l hl => (h' r h0 h1 l hl).trans (h r h0 h1 l hl)

private theorem Keep2.upd {s s' : State} {r : XReg} {v : Nat → BitVec 128} (u : LUpd s s' r v) (h : r = .xmm0 ∨ r = .xmm1) : Keep2 s s' :=
  fun x h0 h1 l hl => u.other x (by rintro rfl; exact h.elim h0 h1) l hl

theorem Cst.keep {d : Nat} {s s' : State} (h : Cst d s) (e : Keep2 s s') : Cst d s' :=
  ⟨fun l hl => by rw [e _ (by decide) (by decide) l hl, h.m l hl], fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c l hl],
    fun l hl => by rw [e _ (by decide) (by decide) l hl, h.k l hl]⟩

/-- The bytes loaded for a lane. -/
abbrev ldN (d : Nat) : Nat := if 16 ≤ d then 16 else if 8 ≤ d then 8 else d

/-- The byte of the group lane `l` starts at. -/
abbrev bas (d l : Nat) : Nat := l * (d - ldN d)

/-- The byte of the 16 in lane `l` that field `j` starts in. -/
abbrev byt (d l j : Nat) : Nat := d * j / 8 - bas d l

theorem pshufb_tb {d : Nat} (hd : d ∈ Ds) {l : Nat} (hl : l < 2) (a : BitVec 128) : XBinOp.eval .pshufb a (tb d (2 * l)) =
    ofBytes fun i => if i % 4 < 3 then byte a (byt d l (4 * l + i / 4) + i % 4) else 0 := by
  simp only [Ds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl <;>
    simp only [XBinOp.eval, ofBytes] <;> rfl

theorem cnt_tb : ∀ d ∈ Ds, ∀ l < 2, ∀ e < 4, (dword (tb d (4 + 2 * l)) e).toNat = d * (4 * l + e) % 8 ∧
    (dword (dup (BitVec.ofNat 32 (2 ^ d - 1))) e).toNat = 2 ^ d - 1 := by
  decide

/-- The fields in lane `l`, from its bytes. -/
abbrev fldV (d l : Nat) (a : BitVec 128) : BitVec 128 :=
  XBinOp.eval .pand (VVarOp.eval .vpsrlvd (XBinOp.eval .pshufb a (tb d (2 * l))) (tb d (4 + 2 * l))) (dup (BitVec.ofNat 32 (2 ^ d - 1)))

theorem three {H o s d : Nat} (h : s + d ≤ 24) : (H / 2 ^ (8 * o) % 2 ^ 8 + 256 * (H / 2 ^ (8 * (o + 1)) % 2 ^ 8) +
    65536 * (H / 2 ^ (8 * (o + 2)) % 2 ^ 8)) / 2 ^ s % 2 ^ d = H / 2 ^ (8 * o + s) % 2 ^ d := by
  have e : ∀ k, H / 2 ^ (8 * o + k) = H / 2 ^ (8 * o) / 2 ^ k := fun k => by rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [show 8 * (o + 1) = 8 * o + 8 by omega_using [], show 8 * (o + 2) = 8 * o + 16 by omega_using [], e 8, e 16, e s]
  generalize H / 2 ^ (8 * o) = X
  rw [show X % 2 ^ 8 + 256 * (X / 2 ^ 8 % 2 ^ 8) + 65536 * (X / 2 ^ 16 % 2 ^ 8) = X % 2 ^ 24 by omega_using []]
  exact VG.Proof.MlKem.mod_pow_div_mod _ h

theorem dword_srlv (a b : BitVec 128) {e : Nat} (he : e < 4) (h : (dword b e).toNat < 32) :
    dword (VVarOp.eval .vpsrlvd a b) e = dword a e >>> (dword b e).toNat := by
  rcases cases4 he with rfl | rfl | rfl | rfl <;>
    simp only [VVarOp.eval, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3, h, ite_true]

theorem fits : ∀ d ∈ Ds, ∀ l < 2, ∀ e < 4, d * (4 * l + e) % 8 + d ≤ 24 ∧ byt d l (4 * l + e) + 2 < 16 ∧
    bas d l + byt d l (4 * l + e) = d * (4 * l + e) / 8 ∧
    ∀ u < 3, byt d l (4 * l + e) + u < ldN d ∨ d ≤ bas d l + (byt d l (4 * l + e) + u) := by decide

/-- The bytes of lane `l` are those of `H` from the one it starts at, where they were loaded or are after the group. -/
abbrev Lane (d H l : Nat) (a : BitVec 128) : Prop :=
  ∀ t < 16, t < ldN d ∨ d ≤ bas d l + t → (byte a t).toNat = H / 2 ^ (8 * (bas d l + t)) % 2 ^ 8

theorem fld_ok {d : Nat} (hd : d ∈ Ds) {l e : Nat} (hl : l < 2) (he : e < 4) {a : BitVec 128} {H : Nat} (ha : Lane d H l a) :
    (dword (fldV d l a) e).toNat = H / 2 ^ (d * (4 * l + e)) % 2 ^ d := by
  obtain ⟨hc, hk⟩ := cnt_tb d hd l hl e he
  obtain ⟨h1, h2, h3, h4⟩ := fits d hd l hl e he
  rw [fldV, dword_pand, BitVec.toNat_and, hk, Nat.and_two_pow_sub_one_eq_mod, dword_srlv _ _ he (by rw [hc]; omega_using []), pshufb_tb hd hl,
    BitVec.toNat_ushiftRight, hc, toNat_dword_ofBytes _ he, Nat.shiftRight_eq_div_pow]
  have m : ∀ u < 4, (4 * e + u) / 4 = e ∧ (4 * e + u) % 4 = u := fun u hu => by omega_using [hu]
  obtain ⟨m0, n0⟩ := m 0 (by decide); obtain ⟨m1, n1⟩ := m 1 (by decide)
  obtain ⟨m2, n2⟩ := m 2 (by decide); obtain ⟨m3, n3⟩ := m 3 (by decide)
  simp only [Nat.add_zero] at m0 n0
  simp only [m0, n0, m1, n1, m2, n2, n3, Nat.reduceLT, ↓reduceIte, Nat.add_zero, show (0 : BitVec 8).toNat = 0 from rfl, Nat.mul_zero]
  rw [ha _ (by omega_using [h2]) (by simpa using h4 0 (by decide)), ha _ (by omega_using [h2]) (h4 1 (by decide)), ha _ (by omega_using [h2]) (h4 2 (by decide)),
    h3, ← Nat.add_assoc (bas d l), h3, ← Nat.add_assoc (bas d l), h3, three h1, Nat.div_add_mod]

private theorem wp_vld128 {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 16)
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then s.mem.readW a 128 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquLoad .l128 d m :: is)) s Q :=
  WP.cons (s' := s.setV .l128 d (s.mem.readW a 128) 0) (by simp [exec, ha, State.load128, hin]) (k _ (LUpd.setV128 s d _ 0))

/-- The group's bytes as a number. -/
abbrev grp (d : Nat) (m : Mem) (v : Addr) : Nat := digits 8 ((List.range d).map fun t => (m (v + BitVec.ofNat 64 t)).toNat)

theorem grp_byte {d : Nat} {m : Mem} {v : Addr} {t : Nat} (ht : t < d) : grp d m v / 2 ^ (8 * t) % 2 ^ 8 = (m (v + BitVec.ofNat 64 t)).toNat :=
  digits_range_get (fun _ _ => BitVec.isLt _) ht

theorem grp_lt {d : Nat} {m : Mem} {v : Addr} : grp d m v < 2 ^ (8 * d) := by
  have := digits_lt (w := 8) (L := (List.range d).map fun t => (m (v + BitVec.ofNat 64 t)).toNat) fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact BitVec.isLt _
  rwa [List.length_map, List.length_range] at this

/-- What a load changes. -/
structure Ld (s s' : State) : Prop where
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  gpr : ∀ r ∉ [Reg.rax, .r11], s'.gpr r = s.gpr r
  keep : Keep2 s s'

theorem ldG_ok {d o : Nat} (hd : d ∈ Ds) (ho : d < 16 ∧ o + ldN d ≤ d) {s : State}
    (hin : ∀ t n, t + n ≤ d → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) :
    WP isa (.block (ldG d o)) s fun s' => (s'.gpr .rax).toNat = grp d s.mem (s.gpr .rdi) / 2 ^ (8 * o) % 2 ^ (8 * ldN d) ∧
      (∀ r l, s'.lane r l = s.lane r l) ∧ s'.mem = s.mem ∧ Keep [.rax, .r11] s s' := by
  obtain ⟨hd16, ho⟩ := ho
  have hs : ∀ u n, u + n ≤ d → (s.mem.read (s.gpr .rdi + BitVec.ofNat 64 u) n).toNat = grp d s.mem (s.gpr .rdi) / 2 ^ (8 * u) % 2 ^ (8 * n) :=
    fun u n h => read_slice _ _ _ _ _ fun t ht => (grp_byte (by omega_using [h, ht])).symm
  suffices h : WP isa (.block (ldG d o)) s fun s' => ((s'.gpr .rax).toNat = grp d s.mem (s.gpr .rdi) / 2 ^ (8 * o) % 2 ^ (8 * ldN d) ∧
      (∀ r l, s'.lane r l = s.lane r l) ∧ s'.mem = s.mem) ∧ Keep [.rax, .r11] s s' from
    WP.mono h fun _ ⟨⟨a, b, c⟩, e⟩ => ⟨a, b, c, e⟩
  simp only [Ds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : o = 0 := by omega_using [ho, (by decide : ldN 3 = 3)]
    have h0 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 2 := by simpa using hin 0 2 (by decide)
    have h2 := hin 2 1 (by decide)
    have e0 := hs 0 2 (by decide)
    have e2 := grp_byte (d := 3) (m := s.mem) (v := s.gpr .rdi) (t := 2) (by decide)
    rw [Proof.MlKem.X86_64.add_ofNat_zero] at e0
    refine WP.keep _ ?_ (by rfl)
    unfold ldG
    xrun [ea_at', h0, h2, State.load16, State.load8]
    refine ⟨?_, fun _ _ => rfl⟩
    have hG := grp_lt (d := 3) (m := s.mem) (v := s.gpr .rdi)
    have hr := (s.mem.read (s.gpr .rdi) 2).isLt
    have hb := (s.mem (s.gpr .rdi + 2#64)).isLt
    simp only [Mem.readW, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [show 16 / 8 = 2 from rfl, show ldN 3 = 3 by decide]
    generalize (s.mem.read (s.gpr .rdi) 2).toNat = W at *
    generalize (s.mem (s.gpr .rdi + 2#64)).toNat = B at *
    generalize grp 3 s.mem (s.gpr .rdi) = G at *
    omega_using [e0, e2, hG, hr, hb]
  · obtain rfl : o = 0 := by omega_using [ho, (by decide : ldN 4 = 4)]
    have h0 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 4 := by simpa using hin 0 4 (by decide)
    have e0 := hs 0 4 (by decide)
    rw [Proof.MlKem.X86_64.add_ofNat_zero] at e0
    refine WP.keep _ ?_ (by rfl)
    unfold ldG
    xrun [ea_at', h0]
    refine ⟨?_, fun _ _ => rfl⟩
    rw [BitVec.toNat_setWidth]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))).trans e0
  · have h0 := hin o 8 ho
    refine WP.keep _ ?_ (by rfl)
    unfold ldG
    xrun [ea_at', h0]
    exact ⟨hs o 8 ho, fun _ _ => rfl⟩
  · have h0 := hin o 8 ho
    refine WP.keep _ ?_ (by rfl)
    unfold ldG
    xrun [ea_at', h0]
    exact ⟨hs o 8 ho, fun _ _ => rfl⟩
  · omega_using [hd16]
  · omega_using [hd16]

theorem ldV_ok {d : Nat} (hd : d ∈ Ds) {s : State}
    (hin : ∀ t n, t + n ≤ d → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) :
    WP isa (.block (ldV d)) s fun s' => (∀ l < 2, Lane d (grp d s.mem (s.gpr .rdi)) l (s'.lane .xmm0 l)) ∧ Ld s s' := by
  have hG := grp_lt (d := d) (m := s.mem) (v := s.gpr .rdi)
  unfold ldV
  by_cases h16 : 16 ≤ d
  · have hN : ldN d = 16 := ite_eq_left h16
    rw [ite_eq_left h16]
    refine wp_vld128 (a := s.gpr .rdi + BitVec.ofNat 64 0) (ea_at' _ _ _) (hin 0 16 (by omega_using [h16])) fun s1 u1 => ?_
    refine wp_vld128 (a := s.gpr .rdi + BitVec.ofNat 64 (d - 16)) (by rw [ea_at', u1.gpr]) (by rw [u1.rd, u1.wr]; exact hin _ 16 (by omega_using [h16])) fun s2 u2 => ?_
    refine wp_vins1 fun s3 u3 => WP.block_nil ⟨fun l hl t ht _ => ?_, by rw [u3.mem, u2.mem, u1.mem], by rw [u3.rd, u2.rd, u1.rd],
      by rw [u3.wr, u2.wr, u1.wr], fun r _ => by rw [u3.gpr, u2.gpr, u1.gpr],
      ((Keep2.upd u1 (.inl rfl)).trans (.upd u2 (.inr rfl))).trans (.upd u3 (.inl rfl))⟩
    have e : s3.lane .xmm0 l = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (l * (d - 16))) 128 := by
      rw [u3.val l hl]
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
      · rw [ite_eq_left rfl, u2.other _ (by decide) 0 (by decide), u1.val 0 (by decide), ite_eq_left rfl, Nat.zero_mul]
      · rw [ite_eq_right (by decide), show s2.xmm .xmm1 = s2.lane .xmm1 0 from rfl, u2.val 0 (by decide), ite_eq_left rfl, u1.mem, Nat.one_mul]
    have hb : l * (d - 16) ≤ d - 16 := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hl)) (Nat.le_of_eq (Nat.one_mul _))
    rw [e, byte, byte_readW _ _ (by omega_using [ht]), Offset.add_add, bas, hN, grp_byte (by omega_using [hb, ht, h16])]
  · rw [ite_eq_right h16]
    have hN : ldN d ≤ d ∧ d - 8 + ldN d ≤ d ∧ ldN d ≤ 8 := (by decide : ∀ d ∈ Ds, ¬ 16 ≤ d → ldN d ≤ d ∧ d - 8 + ldN d ≤ d ∧ ldN d ≤ 8) d hd h16
    have hB : d - ldN d = d - 8 := (by decide : ∀ d ∈ Ds, ¬ 16 ≤ d → d - ldN d = d - 8) d hd h16
    simp only [List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (ldG_ok (o := 0) hd ⟨by omega_using [h16], by omega_using [hN]⟩ hin) fun s1 ⟨v1, l1, m1, k1⟩ => ?_
    refine wp_vmovq fun s2 u2 => ?_
    have di2 : s2.gpr .rdi = s.gpr .rdi := by rw [u2.gpr, k1.gpr (by decide)]
    have m2 : s2.mem = s.mem := by rw [u2.mem, m1]
    show WP isa (.block (ldG d (d - 8) ++ _)) s2 _
    rw [WP.block_append_iff]
    refine WP.mono (ldG_ok (o := d - 8) hd ⟨by omega_using [h16], hN.2.1⟩ (s := s2) (by rw [u2.rd, u2.wr, k1.2.1, k1.2.2, di2]; exact hin)) fun s3 ⟨v3, l3, m3, k3⟩ => ?_
    rw [di2, m2] at v3
    refine wp_vmovq fun s4 u4 => wp_vins1 fun s5 u5 => WP.block_nil ⟨fun l hl t ht hc => ?_, by rw [u5.mem, u4.mem, m3, m2],
      by rw [u5.rd, u4.rd, k3.2.1, u2.rd, k1.2.1], by rw [u5.wr, u4.wr, k3.2.2, u2.wr, k1.2.2],
      fun r hr => by rw [u5.gpr, u4.gpr, k3.gpr hr, u2.gpr, k1.gpr hr], fun r h0 h1 l hl => by
        rw [u5.other _ h0 l hl, u4.other _ h1 l hl, l3, u2.other _ h0 l hl, l1]⟩
    have e : ∃ x : BitVec 64, s5.lane .xmm0 l = (0 : BitVec 64) ++ x ∧ x.toNat = grp d s.mem (s.gpr .rdi) / 2 ^ (8 * bas d l) % 2 ^ (8 * ldN d) := by
      rw [u5.val l hl]
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
      · exact ⟨_, by rw [ite_eq_left rfl, u4.other _ (by decide) 0 (by decide), l3, u2.val 0 (by decide), ite_eq_left rfl], by rw [v1, bas, Nat.zero_mul]⟩
      · exact ⟨_, by rw [ite_eq_right (by decide), show s4.xmm .xmm1 = s4.lane .xmm1 0 from rfl, u4.val 0 (by decide), ite_eq_left rfl],
          by rw [v3, bas, Nat.one_mul, hB]⟩
    obtain ⟨x, e, hx⟩ := e
    have hb : (byte (s5.lane .xmm0 l) t).toNat = x.toNat / 2 ^ (8 * t) % 2 ^ 8 := by
      rw [e, byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_append]; simp
    rw [hb, hx]
    by_cases h : t < ldN d
    · rw [mod_pow_div_mod _ (by omega_using [h]), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]
    · have hd' := hc.resolve_left h
      rw [Nat.div_eq_of_lt (a := _ % _) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega_using [h]))),
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hG (Nat.pow_le_pow_right (by decide) (by omega_using [hd'])))]

/-- `fin` turns the fields `y` in `ymm0` into `W y`. -/
def FinY (fin : List Instr) (W : Nat → BitVec 32) (J : State → Prop) : Prop :=
  ∀ s, J s → WP isa (.block fin) s fun s' => (∀ l < 2, ∀ e < 4, dword (s'.lane .xmm0 l) e = W (dword (s.lane .xmm0 l) e).toNat) ∧
    s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Keep2 s s'

private theorem tail_run {d : Nat} (hd : d ≤ 20) {s : State} (hout : InRegions s.wr (s.gpr .rsi) 32) :
    WP isa (.block [.vmovdquStore .l256 (at_ .rsi 0) .xmm0,
      .alu .add .rdi (.imm (BitVec.ofNat 32 d)), .alu .add .rsi (.imm 32), .alu .sub .rcx (.imm 1)]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rsi) (s.ymm .xmm0) ∧
      s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 d ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (4 * 8) ∧
      s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∉ [Reg.rcx, .rsi, .rdi], s'.gpr r = s.gpr r) ∧ Keep2 s s' := by
  refine wp_vst256 (a := s.gpr .rsi) (by rw [ea_at']; simp) hout fun s11 g11 l11 m11 r11 w11 => ?_
  refine wp_addi' fun s12 u12 => wp_addi' fun s13 u13 => wp_subi' fun s14 u14 hz => WP.block_nil ?_
  refine ⟨by rw [u14.mem, u13.mem, u12.mem, m11], ?_, ?_, ?_, ?_, by rw [u14.rd, u13.rd, u12.rd, r11],
    by rw [u14.wr, u13.wr, u12.wr, w11], fun r hr' => ?_, fun r _ _ l _ => by rw [u14.lane, u13.lane, u12.lane, l11]⟩
  · rw [u14.other _ (by decide), u13.other _ (by decide), u12.gpr, g11, Proof.MlKem.X86_64.sx_ofNat (by omega_using [hd])]
  · rw [u14.other _ (by decide), u13.gpr, u12.other _ (by decide), g11]; rfl
  · rw [u14.gpr, u13.other _ (by decide), u12.other _ (by decide), g11]; rfl
  · rw [hz, u13.other _ (by decide), u12.other _ (by decide), g11]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [u14.other _ hr'.1, u13.other _ hr'.2.1, u12.other _ hr'.2.2, g11]

theorem vec_group {fin : List Instr} {W : Nat → BitVec 32} {J : State → Prop} (hf : FinY fin W J)
    (hJ : ∀ s s', Keep2 s s' → J s → J s') {d : Nat} (hd : d ∈ Ds) : UGroupOk (unpackVec fin d) W d 8 d fun s => Cst d s ∧ J s := by
  intro s ⟨hc, hj⟩ hin hout _
  have hd20 : d ≤ 20 := (by decide : ∀ d ∈ Ds, d ≤ 20) d hd
  unfold unpackVec
  rw [WP.block_append_iff]
  refine WP.mono (ldV_ok hd hin) fun s3 ⟨h3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => (∀ l < 2, s'.lane .xmm0 l = fldV d l (s3.lane .xmm0 l)) ∧ s'.gpr = s3.gpr ∧ s'.mem = s3.mem ∧
    s'.rd = s3.rd ∧ s'.wr = s3.wr ∧ Keep2 s3 s') ?_ fun s6 ⟨h6, g6, m6, r6, w6, k6⟩ => ?_
  · have c3 := hc.keep k3.keep
    refine wp_vbin fun s4 u4 => wp_vvar fun s5 u5 => wp_vbin fun s6 u6 => WP.block_nil ⟨fun l hl => ?_, by rw [u6.gpr, u5.gpr, u4.gpr],
      by rw [u6.mem, u5.mem, u4.mem], by rw [u6.rd, u5.rd, u4.rd], by rw [u6.wr, u5.wr, u4.wr],
      ((Keep2.upd u4 (.inl rfl)).trans (.upd u5 (.inl rfl))).trans (.upd u6 (.inl rfl))⟩
    rw [u6.val l hl, u5.other .xmm4 (by decide) l hl, u4.other .xmm4 (by decide) l hl, c3.k l hl, u5.val l hl, u4.other .xmm3 (by decide) l hl, c3.c l hl,
      u4.val l hl, c3.m l hl]; rfl
  rw [WP.block_append_iff]
  refine WP.mono (hf s6 (hJ _ _ (k3.keep.trans k6) hj)) fun s7 ⟨h7, g7, m7, r7, w7, k7⟩ => ?_
  have hg : ∀ r ∉ [Reg.rax, .r11], s7.gpr r = s.gpr r := fun r hr => by rw [g7, g6, k3.gpr r hr]
  have hw : s7.wr = s.wr := by rw [w7, w6, k3.wr]
  have hm : s7.mem = s.mem := by rw [m7, m6, k3.mem]
  refine WP.mono (tail_run hd20 (by
    have := hout 0 32 (by decide)
    rwa [show s.gpr .rsi + BitVec.ofNat 64 (4 * 0) = s.gpr .rsi by simp, ← hw, ← hg .rsi (by decide)] at this))
    fun s' ⟨hm', di, si, cx, z, r, w, g, k⟩ => ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_, ?_⟩, hc.keep ?_, hJ _ _ ?_ hj⟩
  · have hl : j / 4 < 2 := by omega_using [hj]
    have he : j % 4 < 4 := Nat.mod_lt _ (by decide)
    have e := readW_writeW_inside s7.mem (s7.gpr .rsi) (s7.ymm .xmm0) (k := 4 * j) (n := 4) (by omega_using [hj]) (by decide)
    rw [show 8 * (4 * j) = 32 * j by omega_using [], ← hm', hg .rsi (by decide)] at e
    refine e.trans ?_
    have hv : (s7.ymm .xmm0).extractLsb' (32 * j) 32 = dword (s7.lane .xmm0 (j / 4)) (j % 4) := by
      rw [State.ymm_eq, ext_app2 _ _ hj]
      by_cases h4 : j < 4
      · rw [ite_eq_left h4, show j / 4 = 0 by omega_using [h4]]
      · rw [ite_eq_right h4, show j / 4 = 1 by omega_using [h4, hj]]
    have hF := fld_ok hd hl he (h3 _ hl)
    rw [Nat.div_add_mod] at hF
    rw [hv, h7 _ hl _ he, h6 _ hl, hF]
  · rw [hm', hm, hg .rsi (by decide)]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · rw [di, hg .rdi (by decide)]
  · rw [si, hg .rsi (by decide)]
  · rw [cx, hg .rcx (by decide)]
  · rw [z, hg .rcx (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [g x (by simp [hx]), hg x (by simp [hx])]
  · rw [r, r7, r6, k3.rd]
  · rw [w, hw]
  all_goals exact ((k3.keep.trans k6).trans k7).trans k

/-- The constants of `buFinY`. -/
structure BuC (B : Nat) (s : State) : Prop where
  b : ∀ l < 2, s.lane .xmm5 l = dup (BitVec.ofNat 32 B)
  q : ∀ l < 2, s.lane .xmm6 l = qV

theorem BuC.keep {B : Nat} (s s' : State) (e : Keep2 s s') (h : BuC B s) : BuC B s' :=
  ⟨fun l hl => by rw [e _ (by decide) (by decide) l hl, h.b l hl], fun l hl => by rw [e _ (by decide) (by decide) l hl, h.q l hl]⟩

/-- The coefficient of a field. -/
abbrev word (B y : Nat) : BitVec 32 := subModV (BitVec.ofNat 32 B) (BitVec.ofNat 32 y)

theorem buFinY_ok (B : Nat) : FinY buFinY (word B) (BuC B) := fun s h => by
  simp only [buFinY, vb]
  refine wp_vbin fun s1 u1 => wp_vshift fun s2 u2 => wp_vbin fun s3 u3 => wp_vbin fun s4 u4 => WP.block_nil ⟨fun l hl e he => ?_,
    by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr], by rw [u4.mem, u3.mem, u2.mem, u1.mem], by rw [u4.rd, u3.rd, u2.rd, u1.rd],
    by rw [u4.wr, u3.wr, u2.wr, u1.wr],
    (((Keep2.upd u1 (.inl rfl)).trans (.upd u2 (.inr rfl))).trans (.upd u3 (.inr rfl))).trans (.upd u4 (.inl rfl))⟩
  have v : s4.lane .xmm0 l = Arith.caddV (XBinOp.eval .psubd (dup (BitVec.ofNat 32 B)) (s.lane .xmm0 l)) := by
    rw [u4.val l hl, u3.other .xmm0 (by decide) l hl, u3.val l hl, u2.other .xmm0 (by decide) l hl, u2.other .xmm6 (by decide) l hl, u2.val l hl,
      u1.other .xmm6 (by decide) l hl, u1.val l hl, h.b l hl, h.q l hl]; rfl
  rw [v, Arith.dword_caddV _ he, Arith.dword_psubd _ _ he, word, subModV, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 2
  rcases cases4 he with rfl | rfl | rfl | rfl <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem t1FinY_ok : FinY [.vop (.vshift .pslld .l256 .xmm0 .xmm0 13)] (fun y => BitVec.ofNat 32 y <<< 13) fun _ => True := fun s _ =>
  wp_vshift fun s1 u1 => WP.block_nil ⟨fun l hl e he => by
    rw [u1.val l hl, dword_pslld _ _ (by decide) he]; show _ = BitVec.ofNat 32 _ <<< 13; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl, u1.gpr, u1.mem, u1.rd, u1.wr, .upd u1 (.inl rfl)⟩

/-- `pre` sets the constants `J`, after those of the fields. -/
def PreY (pre : List Instr) (J : State → Prop) : Prop :=
  ∀ s, WP isa (.block pre) s fun s' => J s' ∧ (∀ r, r ≠ .xmm5 → r ≠ .xmm6 → ∀ l < 2, s'.lane r l = s.lane r l) ∧ s'.mem = s.mem ∧ Keep [.rax] s s'

theorem buCst_ok (B : Nat) : PreY (buCst B) (BuC B) := fun s => by
  rw [buCst, ← List.append_nil (yconst .xmm6 qImm)]
  exact yconst_ok' _ _ fun s1 a1 o1 g1 m1 r1 w1 => yconst_ok' _ _ fun s2 a2 o2 g2 m2 r2 w2 => WP.block_nil
    ⟨⟨fun l hl => by rw [o2 _ (by decide) l hl, a1 l hl], fun l hl => by rw [a2 l hl]; rfl⟩,
      fun r h5 h6 l hl => by rw [o2 r h6 l hl, o1 r h5 l hl], by rw [m2, m1],
      fun r hr => by rw [g2 _ (by simpa using hr), g1 _ (by simpa using hr)], by rw [r2, r1], by rw [w2, w1]⟩

theorem cst_ok {pre : List Instr} {J : State → Prop} (hp : PreY pre J) (hJ : ∀ s s', Keep2 s s' → J s → J s') {d : Nat} (hd : d ∈ Ds) (s : State) :
    WP isa (.block (unpackCst d ++ (pre ++ ([.mov32 .rcx (.imm 32)] : List Instr)))) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 8) ∧ s'.mem = s.mem ∧ Cst d s' ∧ J s') ∧ Keep [.rax, .rcx] s s' := by
  have hr5 : unpackRow d ≤ 5 := (by decide : ∀ d ∈ Ds, unpackRow d ≤ 5) d hd
  simp only [unpackCst, List.append_assoc, List.cons_append]
  have u1 := GUpd.setReg s .rax (s.syms unpackTabName)
  refine WP.cons (s' := s.setReg .rax (s.syms unpackTabName)) rfl ?_
  generalize s.setReg .rax (s.syms unpackTabName) = s1 at u1
  have hb : s1.gpr .rax = s1.syms unpackTabName := by rw [u1.gpr, u1.syms]
  have ho : ∀ o < 2, (s1.ea (at_ .rax (64 * unpackRow d + 32 * o)) - s1.syms unpackTabName).toNat = 8 * (8 * unpackRow d + 4 * o) := fun o h => by
    rw [ea_at', hb, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega_using [h, hr5]
  have hl : ∀ o < 2, 8 * unpackRow d + 4 * o + 4 ≤ unpackTab.length := fun o h => by
    rw [show unpackTab.length = 48 from rfl]; omega_using [h, hr5]
  refine wp_vtbl (o := 8 * unpackRow d) hb (ho 0 (by decide)) (hl 0 (by decide)) fun s2 u2 =>
    wp_vtbl (o := 8 * unpackRow d + 4) (by rw [u2.gpr, u2.syms]; exact hb) ?_ (hl 1 (by decide)) fun s3 u3 =>
    yconst_ok' _ _ fun s4 a4 o4 g4 m4 r4 w4 => ?_
  · have := ho 1 (by decide)
    rwa [ea_at', ← u2.gpr, ← u2.syms, ← ea_at'] at this
  rw [WP.block_append_iff]
  refine WP.mono (hp s4) fun s5 ⟨j5, o5, m5, k5⟩ => wp_mov32i fun s7 u7 => WP.block_nil
    ⟨⟨u7.gpr, by rw [u7.mem, m5, m4, u3.mem, u2.mem, u1.mem], ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, hJ _ _ (fun r _ _ l _ => u7.lane r l) j5⟩,
    fun r hr => ?_, by rw [u7.rd, k5.2.1, r4, u3.rd, u2.rd, u1.rd], by rw [u7.wr, k5.2.2, w4, u3.wr, u2.wr, u1.wr]⟩
  · rw [u7.lane, o5 _ (by decide) (by decide) l hl, o4 _ (by decide) l hl, u3.other _ (by decide) l hl, u2.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  · rw [u7.lane, o5 _ (by decide) (by decide) l hl, o4 _ (by decide) l hl, u3.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  · rw [u7.lane, o5 _ (by decide) (by decide) l hl, a4 l hl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u7.other _ hr.2, k5.gpr (by simpa using hr.1), g4 _ hr.1, u3.gpr, u2.gpr, u1.other _ hr.1]

theorem shape : ∀ d ∈ Ds, Shape d 8 d := fun d hd => by
  simp only [Ds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩

/-- The polynomial of the words that `word` gives for the fields. -/
theorem poly_of_words {s₀ : State} {len a B d : Nat} {m : Mem} (hB : dArg s₀ .rcx = B) (hB19 : B ≤ 2 ^ 19) (hd20 : d ≤ 20)
    (hl : bitlen (a + B) = d) (hlen : len = 32 * bitlen (a + dArg s₀ .rcx))
    (hc : ∀ k < 256, coeffAt m (s₀.gpr .r8) k = word B (inNum s₀.mem (s₀.gpr .rdi) d / 2 ^ (d * k) % 2 ^ d)) :
    PolyIs m (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) := by
  have hq : q = 8380417 := rfl
  rw [hB, hl] at hlen
  refine polyIs_of_toNat fun i hi => ?_
  obtain hy := field_lt (inNum s₀.mem (s₀.gpr .rdi) d) d i hd20
  have hy' := hy
  unfold inNum at hy'
  rw [hc i hi, word, subModV_ok _ _ (by rw [BitVec.toNat_ofNat]; omega_using [hB19, hq]) (by rw [BitVec.toNat_ofNat]; omega_using [hq, hy]),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show B < 2 ^ 32 by omega_using [hB19]),
    Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using [hy]), toRq, Vector.getElem_map, bitUnpack_get _ _ _ hi,
    hlen, hB, hl, ofInt_sub (by omega_using [hq, hy'])]

/-- The loop for fields of `d` bits, from a state `s` that differs from `s₁`, the one after the prologue, in the flags alone. -/
theorem vecs_ok {s₀ s₁ s : State} {len a B d : Nat} (hrd : s₀.rd = [⟨s₀.gpr .rdi, len⟩]) (hwr : s₀.wr = [pR (s₀.gpr .r8)])
    (hsep : Region.Disjoint ⟨s₀.gpr .rdi, len⟩ (pR (s₀.gpr .r8))) (hlen : len = 32 * bitlen (a + dArg s₀ .rcx))
    (hdi : s₁.gpr .rdi = s₀.gpr .rdi) (hsi : s₁.gpr .rsi = s₀.gpr .r8) (hr : s₁.rd = s₀.rd) (hw : s₁.wr = s₀.wr) (hm : s₁.mem = s₀.mem)
    (hB : dArg s₀ .rcx = B) (hd : d ∈ Ds) (hB19 : B ≤ 2 ^ 19) (hl : bitlen (a + B) = d) (e : Same s₁ s) :
    WP isa (unpackVecs (buCst B) buFinY d) s fun s' => PolyIs s'.mem (s₀.gpr .r8)
      (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  obtain ⟨g, m, rd, wr⟩ := e
  have hs := shape d hd
  have hlen' := hlen
  rw [hB, hl] at hlen'
  exact WP.mono (ugroups_ok (vec_group (buFinY_ok B) BuC.keep hd) hs (v := s₀.gpr .rdi) (p := s₀.gpr .r8) (s₀ := s₀)
    (by rw [hrd, hlen']; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr]; exact List.mem_singleton_self _) (by rw [← hlen']; exact hsep) (cst_ok (buCst_ok B) BuC.keep hd s)
    (by rw [g, hdi]) (by rw [g, hsi]) (by rw [rd, hr]) (by rw [wr, hw]) (by rw [m, hm]))
    fun s' ⟨hc, hf, _⟩ => ⟨poly_of_words hB hB19 hs.d20 hl hlen hc, hf⟩

/-- `vg_mldsa_bit_unpack_avx2`, for the `len` bytes at `rdi`. -/
theorem wp {s₀ : State} {len a : Nat} (hrd : s₀.rd = [⟨s₀.gpr .rdi, len⟩]) (hwr : s₀.wr = [pR (s₀.gpr .r8)])
    (hsep : Region.Disjoint ⟨s₀.gpr .rdi, len⟩ (pR (s₀.gpr .r8))) (hab : (a, dArg s₀ .rcx) ∈ bitPackParams)
    (hlen : len = 32 * bitlen (a + dArg s₀ .rcx)) :
    WP isa bitUnpackAvx2 s₀ fun s' => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧
      Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  unfold bitUnpackAvx2
  refine WP.seq (WP.mono (buPro_ok s₀) fun s₁ ⟨⟨cx₁, si₁, m₁⟩, k₁⟩ => ?_)
  obtain go : ∀ {B : Nat} (d A : Nat), dArg s₀ .rcx = B → (dArg s₀ .rcx = B → a = A) → d ∈ Ds ∧ B ≤ 2 ^ 19 ∧ bitlen (A + B) = d → ∀ {s : State}, Same s₁ s →
      WP isa (unpackVecs (buCst B) buFinY d) s fun s' => PolyIs s'.mem (s₀.gpr .r8)
        (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem :=
    fun d A hB hA ⟨hd, hB19, hl⟩ s e => vecs_ok hrd hwr hsep hlen (k₁.gpr (by decide)) si₁ k₁.2.1 k₁.2.2 m₁ hB hd hB19 (by rw [hA hB]; exact hl) e
  obtain cases := mem_bitPackParams hab
  have sm : ∀ {s s' : State}, Same s₁ s → Same s s' → Same s₁ s' := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  have cx : ∀ {s : State}, Same s₁ s → dArg s .rcx = dArg s₀ .rcx := fun h => by unfold dArg; rw [h.1]; exact cx₁
  refine WP.seq (WP.mono (Q := fun s' : State => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧
    Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem) ?_ fun s₃ ⟨hP, hF⟩ => wp_vzu fun s₄ _ m₄ _ _ => WP.block_nil ⟨by rw [m₄]; exact hP, by rw [m₄]; exact hF⟩)
  refine sel_ok .rcx 131072 _ _ s₁ (fun s₂ e₂ h => ?_) fun s₂ e₂ h => ?_
  · exact go 18 131071 (by rw [← cx₁, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) e₂
  have n1 : dArg s₀ .rcx ≠ 131072 := by rw [← cx₁]; exact lo_ne h
  refine sel_ok .rcx 524288 _ _ s₂ (fun s₃ e₃ h => ?_) fun s₃ e₃ h => ?_
  · exact go 20 524287 (by rw [← cx e₂, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₂ e₃)
  have n2 : dArg s₀ .rcx ≠ 524288 := by rw [← cx e₂]; exact lo_ne h
  replace e₃ := sm e₂ e₃
  refine sel_ok .rcx 4096 _ _ s₃ (fun s₄ e₄ h => ?_) fun s₄ e₄ h => ?_
  · exact go 13 4095 (by rw [← cx e₃, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₃ e₄)
  have n3 : dArg s₀ .rcx ≠ 4096 := by rw [← cx e₃]; exact lo_ne h
  replace e₄ := sm e₃ e₄
  refine sel_ok .rcx 4 _ _ s₄ (fun s₅ e₅ h => ?_) fun s₅ e₅ h => ?_
  · exact go 4 4 (by rw [← cx e₄, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₄ e₅)
  · have n4 : dArg s₀ .rcx ≠ 4 := by rw [← cx e₄]; exact lo_ne h
    exact go (B := 2) 3 2 (by omega_using [cases, n1, n2, n3, n4]) (fun e => by omega_using [cases, e]) (by decide) (sm e₄ e₅)

/-- The length of a polynomial's encoding. -/
abbrev uLen (s : State) : Nat := 32 * (1 + bitlen (dArg s .rcx - 1))

/-- `vg_mldsa_bit_unpack_avx2(v = rdi, b = ecx, f = r8)`, for `γ₁ = b`. -/
def K : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, uLen s⟩] ∧ s.wr = [pR (s.gpr .r8)] ∧ Region.Disjoint ⟨s.gpr .rdi, uLen s⟩ (pR (s.gpr .r8)) ∧
    (retR s).Disjoint (pR (s.gpr .r8)) ∧ (dArg s .rcx = 2 ^ 17 ∨ dArg s .rcx = 2 ^ 19)
  post s s' := PolyIs s'.mem (s.gpr .r8)
    (toRq (bitUnpack (bytesAt s.mem (s.gpr .rdi) (uLen s)) (dArg s .rcx - 1) (dArg s .rcx)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    (s₁.gpr .rcx).setWidth 32 = (s₂.gpr .rcx).setWidth 32

theorem exec_of {s : State} {P : State → Prop} (h : WP isa bitUnpackAvx2 s fun s' => P s' ∧ Frame [pR (s.gpr .r8)] s.mem s'.mem)
    (hr : (retR s).Disjoint (pR (s.gpr .r8))) : ∃ t s', Exec isa bitUnpackAvx2 s t s' ∧ abiPreserved s s' ∧ P s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := bitUnpackAvx2) [.rax, .rcx, .rsi, .rdi, .r10, .r11] h (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hr)), hb⟩

theorem correct (s : State) (hs : K.pre s) : ∃ t s', Exec isa bitUnpackAvx2 s t s' ∧ abiPreserved s s' ∧ K.post s s' := by
  obtain ⟨hrd, hwr, hsep, hr, hB⟩ := hs
  refine exec_of (wp (a := dArg s .rcx - 1) hrd hwr hsep ?_ ?_) hr
  · rcases hB with h | h <;> rw [h] <;> simp only [bitPackParams] <;> decide
  · rcases hB with h | h <;> rw [uLen, h] <;> decide

theorem correctK (s : State) (hs : bitUnpackK.pre s) :
    ∃ t s', Exec isa bitUnpackAvx2 s t s' ∧ abiPreserved s s' ∧ bitUnpackK.post s s' :=
  exec_of (wp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2) hs.2.2.2.2.1

theorem ct' : ConstantTime isa (fun _ => True) K.pub bitUnpackAvx2 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .r8, .rsp] [.rcx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1])
      fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr; exact hp.2.2.2)
    (by taint_decide)

theorem ct : ConstantTime isa K.pre K.pub bitUnpackAvx2 :=
  fun _ _ _ _ _ _ _ _ h => ct' _ _ _ _ _ _ trivial trivial h

theorem verified : Verified X86_64.target bitUnpackAvx2 (bitUnpackContract X86_64.abi) :=
  Verified.of_correct correctK (fun _ _ _ _ _ _ _ _ h => ct' _ _ _ _ _ _ trivial trivial ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩) bitUnpack_implies

/-- What the code that calls an implementation of `vg_mldsa_bit_unpack` for `γ₁` needs of it. -/
structure UnpackerOk (u : Unpacker) : Prop where
  correct : ∀ s, K.pre s → ∃ t s', Exec isa u.2 s t s' ∧ abiPreserved s s' ∧ K.post s s'
  ct : ConstantTime isa K.pre K.pub u.2
  nosp : NoSp u.2
  depth : u.2.depth = 0

theorem unpackerOk : UnpackerOk unpackerAvx2 := ⟨correct, ct, VG.Proof.MlKem.X86_64.nosp_of (by decide +kernel), by decide +kernel⟩

/-! ### `vg_mldsa_unpack_t1_avx2` -/

theorem t1_wp {s₀ : State} (hp : unpackT1K.pre s₀) :
    WP isa unpackT1Avx2 s₀ fun s' => unpackT1K.post s₀ s' ∧ Frame [pR (s₀.gpr .rsi)] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -⟩ := hp
  have hs := shape 10 (by decide)
  refine WP.seq (WP.mono (Q := fun s' => unpackT1K.post s₀ s' ∧ Frame [pR (s₀.gpr .rsi)] s₀.mem s'.mem) (WP.mono
    (ugroups_ok (vec_group t1FinY_ok (fun _ _ _ h => h) (by decide)) hs (v := s₀.gpr .rdi) (p := s₀.gpr .rsi) (s₀ := s₀)
    (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _)) (by rw [hwr]; exact List.mem_singleton_self _) hsep
    (cst_ok (fun s => WP.block_nil ⟨trivial, fun _ _ _ _ _ => rfl, rfl, Keep.refl _ _⟩) (fun _ _ _ h => h) (by decide) s₀) rfl rfl rfl rfl rfl)
    fun s' ⟨hc, hf, _⟩ => ⟨?_, hf⟩) fun s₃ ⟨hP, hF⟩ => wp_vzu fun s₄ _ m₄ _ _ => WP.block_nil ⟨by simp only [unpackT1K, m₄]; exact hP, by rw [m₄]; exact hF⟩)
  refine polyIs_of_toNat fun i hi => ?_
  obtain hy : inNum s₀.mem (s₀.gpr .rdi) 10 / 2 ^ (10 * i) % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  rw [hc i hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using []), Nat.shiftLeft_eq, Vector.getElem_map,
    simpleBitUnpack_get _ _ hi, show bitlen t1Max = 10 by decide, ofInt_t1 hy, Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))]

theorem t1_correct (s : State) (hs : unpackT1K.pre s) :
    ∃ t s', Exec isa unpackT1Avx2 s t s' ∧ abiPreserved s s' ∧ unpackT1K.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := unpackT1Avx2) [.rax, .rcx, .rsi, .rdi, .r10, .r11] (t1_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.2)), hb⟩

theorem t1_ct : ConstantTime isa unpackT1K.pre unpackT1K.pub unpackT1Avx2 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rsi, .rsp] [])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2])
      fun r hr => absurd hr List.not_mem_nil)
    (by taint_decide)

theorem t1_verified : Verified X86_64.target unpackT1Avx2 (unpackT1Contract X86_64.abi) :=
  Verified.of_correct t1_correct t1_ct unpackT1_implies

end UnpackY

end VG.Proof.MlDsa.X86_64.Pack
