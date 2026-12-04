module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.BitPack
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.MlDsa.Pack.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.BitPack
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
meta import VerifiedGarbage.Proof.MlDsa.Pack.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_unpack`, `vg_mldsa_unpack_t1` and `vg_mldsa_bit_unpack_avx2`

The coefficient of a field `y` is `b - y`, plus `q` if that borrows
(`subModQ`), which is `b - y` in `ℤ_q` (`Pack/Arith.lean`), or `y · 2¹³`. The
loop is proven once for every width and body (`ugroups_ok`), and
`vg_mldsa_bit_unpack` by its five cases. The body of
`vg_mldsa_bit_unpack_avx2` is `UnpackY.vec_group`.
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
  obtain go : ∀ {d c nb B : Nat}, Shape d c nb → 2 ≤ nb ∧ (nb < 4 → d ≤ 9) → dArg s₀ .rcx = B → B ≤ 2 ^ 19 →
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

theorem bitUnpack_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.bitUnpack (bitUnpackContract X86_64.abi) :=
  Verified.of_correct bitUnpack_correct bitUnpack_ct
    { pre := by sig_implies_pre [bitUnpackContract, bitUnpackSig, bitUnpackK, X86_64.abi, X86_64.argRegs]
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
          | decide }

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

theorem unpackT1_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.unpackT1 (unpackT1Contract X86_64.abi) :=
  Verified.of_correct unpackT1_correct unpackT1_ct
    { pre := by sig_implies_pre [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
      post := by sig_implies_post [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
      pub := by sig_implies_pub [unpackT1Contract, unpackT1Sig, unpackT1K, X86_64.abi, X86_64.argRegs]
      sat := by
        refine ⟨unpackT1Sat, ?_⟩
        sig_pre [unpackT1Contract, unpackT1Sig, X86_64.abi, X86_64.argRegs]
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

/-! ## `vg_mldsa_bit_unpack_avx2` -/

namespace UnpackY

open VG.Proof.MlKem.X86_64.S4 (LUpd GUpd wp_vbin wp_vvar wp_vst256 wp_vtbl wp_vins1 wp_vshift wp_addi' toNat_dword_ofBytes
  ext_app2)
open VG.Proof.MlKem (digits)
open VG.Proof.MlKem.X86_64.D12Y (yconst_ok' wp_mov32i wp_subi' wp_vzu)
open VG.Proof.Sha3.X86_64 (WP.cons)
open VG.Impl.MlKem.X86_64 (yconst)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Proof.MlDsa.X86_64.Arith (qV dword_pand)

/-- Two words of the table, from word `w` of the part for `d`. -/
abbrev tb (d w : Nat) : BitVec 128 := unpackTab.getD (4 * (d - 18) + w + 1) 0 ++ unpackTab.getD (4 * (d - 18) + w) 0

/-- `v` in each doubleword. -/
abbrev dup (v : BitVec 32) : BitVec 128 := ofDwords v v v v

/-- The constants for fields of `d` bits. -/
structure Cst (d : Nat) (s : State) : Prop where
  m : ∀ l < 2, s.lane .xmm2 l = tb d (2 * l)
  c : ∀ l < 2, s.lane .xmm3 l = tb d (4 + 2 * l)
  k : ∀ l < 2, s.lane .xmm4 l = dup (BitVec.ofNat 32 (2 ^ d - 1))
  b : ∀ l < 2, s.lane .xmm5 l = dup (BitVec.ofNat 32 (2 ^ (d - 1)))
  q : ∀ l < 2, s.lane .xmm6 l = qV

theorem Cst.lanes {d : Nat} {s s' : State} (h : Cst d s)
    (e : ∀ r ∈ [XReg.xmm2, .xmm3, .xmm4, .xmm5, .xmm6], ∀ l < 2, s'.lane r l = s.lane r l) : Cst d s' :=
  ⟨fun l hl => by rw [e _ (by simp) l hl, h.m l hl], fun l hl => by rw [e _ (by simp) l hl, h.c l hl],
    fun l hl => by rw [e _ (by simp) l hl, h.k l hl], fun l hl => by rw [e _ (by simp) l hl, h.b l hl],
    fun l hl => by rw [e _ (by simp) l hl, h.q l hl]⟩

/-- The byte of the 16 loaded for lane `l` that field `j` starts in. -/
abbrev byt (d l j : Nat) : Nat := d * j / 8 - l * (d - 16)

theorem pshufb_tb {d : Nat} (hd : d = 18 ∨ d = 20) {l : Nat} (hl : l < 2) (a : BitVec 128) : XBinOp.eval .pshufb a (tb d (2 * l)) =
    ofBytes fun i => if i % 4 < 3 then byte a (byt d l (4 * l + i / 4) + i % 4) else 0 := by
  rcases hd with rfl | rfl <;> rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl <;> simp only [XBinOp.eval, ofBytes] <;> rfl

theorem cnt_tb : ∀ d ∈ [18, 20], ∀ l < 2, ∀ e < 4, (dword (tb d (4 + 2 * l)) e).toNat = d * (4 * l + e) % 8 ∧
    (dword (dup (BitVec.ofNat 32 (2 ^ d - 1))) e).toNat = 2 ^ d - 1 ∧ dword (dup (BitVec.ofNat 32 (2 ^ (d - 1)))) e = BitVec.ofNat 32 (2 ^ (d - 1)) := by
  decide

/-- The fields in lane `l`, from the 16 bytes loaded for it. -/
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

theorem fits : ∀ d ∈ [18, 20], ∀ l < 2, ∀ e < 4, d * (4 * l + e) % 8 + d ≤ 24 ∧ byt d l (4 * l + e) + 2 < 16 ∧
    l * (d - 16) + byt d l (4 * l + e) = d * (4 * l + e) / 8 := by decide

theorem fld_ok {d : Nat} (hd : d = 18 ∨ d = 20) {l e : Nat} (hl : l < 2) (he : e < 4) {a : BitVec 128} {H : Nat}
    (ha : ∀ t < 16, (byte a t).toNat = H / 2 ^ (8 * (l * (d - 16) + t)) % 2 ^ 8) :
    (dword (fldV d l a) e).toNat = H / 2 ^ (d * (4 * l + e)) % 2 ^ d := by
  have hm : d ∈ [18, 20] := by simpa using hd
  obtain ⟨hc, hk, -⟩ := cnt_tb d hm l hl e he
  obtain ⟨h1, h2, h3⟩ := fits d hm l hl e he
  rw [fldV, dword_pand, BitVec.toNat_and, hk, Nat.and_two_pow_sub_one_eq_mod, dword_srlv _ _ he (by rw [hc]; omega_using []), pshufb_tb hd hl,
    BitVec.toNat_ushiftRight, hc, toNat_dword_ofBytes _ he, Nat.shiftRight_eq_div_pow]
  have m : ∀ u < 4, (4 * e + u) / 4 = e ∧ (4 * e + u) % 4 = u := fun u hu => by omega_using [hu]
  obtain ⟨m0, n0⟩ := m 0 (by decide); obtain ⟨m1, n1⟩ := m 1 (by decide)
  obtain ⟨m2, n2⟩ := m 2 (by decide); obtain ⟨m3, n3⟩ := m 3 (by decide)
  simp only [Nat.add_zero] at m0 n0
  simp only [m0, n0, m1, n1, m2, n2, n3, Nat.reduceLT, ↓reduceIte, Nat.add_zero, show (0 : BitVec 8).toNat = 0 from rfl, Nat.mul_zero]
  rw [ha _ (by omega_using [h2]), ha _ (by omega_using [h2]), ha _ (by omega_using [h2]), h3, ← Nat.add_assoc (l * (d - 16)), h3,
    ← Nat.add_assoc (l * (d - 16)), h3, three h1, Nat.div_add_mod]

/-- The coefficient of a field. -/
abbrev word (d y : Nat) : BitVec 32 := subModV (BitVec.ofNat 32 (2 ^ (d - 1))) (BitVec.ofNat 32 y)

private theorem wp_vld128 {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 16)
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then s.mem.readW a 128 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquLoad .l128 d m :: is)) s Q :=
  WP.cons (s' := s.setV .l128 d (s.mem.readW a 128) 0) (by simp [exec, ha, State.load128, hin]) (k _ (LUpd.setV128 s d _ 0))

/-- The eight coefficients of the `d` bytes at `a`. -/
abbrev lnV (d l : Nat) (m : Mem) (a : Addr) : BitVec 128 := Arith.caddV (XBinOp.eval .psubd (dup (BitVec.ofNat 32 (2 ^ (d - 1))))
  (fldV d l (m.readW (a + BitVec.ofNat 64 (l * (d - 16))) 128)))

private theorem vec_run {d : Nat} (hd : d = 18 ∨ d = 20) {s : State} (hc : Cst d s)
    (hin : ∀ t n, t + n ≤ d → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) (hout : InRegions s.wr (s.gpr .rsi) 32) :
    WP isa (.block (unpackVec d)) s fun s' => ∃ V : BitVec 256, s'.mem = s.mem.writeW (s.gpr .rsi) V ∧
      (∀ i < 8, V.extractLsb' (32 * i) 32 = dword (lnV d (i / 4) s.mem (s.gpr .rdi)) (i % 4)) ∧
      s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 d ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 32 ∧
      s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∉ [Reg.rcx, .rsi, .rdi], s'.gpr r = s.gpr r) ∧ Cst d s' := by
  have hd16 : 16 ≤ d ∧ d ≤ 20 := by omega_using [hd]
  simp only [unpackVec, vb]
  refine wp_vld128 (a := s.gpr .rdi + BitVec.ofNat 64 0) (ea_at' _ _ _) (hin 0 16 (by omega_using [hd16])) fun s1 u1 => ?_
  refine wp_vld128 (a := s.gpr .rdi + BitVec.ofNat 64 (d - 16)) (by rw [ea_at', u1.gpr]) (by rw [u1.rd, u1.wr]; exact hin _ 16 (by omega_using [hd16])) fun s2 u2 => ?_
  refine wp_vins1 fun s3 u3 => wp_vbin fun s4 u4 => wp_vvar fun s5 u5 => wp_vbin fun s6 u6 => wp_vbin fun s7 u7 =>
    wp_vshift fun s8 u8 => wp_vbin fun s9 u9 => wp_vbin fun s10 u10 => ?_
  have hg : s10.gpr = s.gpr := by
    rw [u10.gpr, u9.gpr, u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  have hw : s10.wr = s.wr := by rw [u10.wr, u9.wr, u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]
  have hr : s10.rd = s.rd := by rw [u10.rd, u9.rd, u8.rd, u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd]
  have hm : s10.mem = s.mem := by rw [u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  have step : ∀ {a b : State} {r : XReg} {v : Nat → BitVec 128}, Cst d a → LUpd a b r v → r = .xmm0 ∨ r = .xmm1 → Cst d b :=
    fun h u hr => h.lanes fun x hx l hl => u.other x (by rintro rfl; revert hx; rcases hr with rfl | rfl <;> decide) l hl
  have c2 := step (step hc u1 (.inl rfl)) u2 (.inr rfl)
  have c3 := step c2 u3 (.inl rfl)
  have c4 := step c3 u4 (.inl rfl)
  have c5 := step c4 u5 (.inl rfl)
  have c6 := step c5 u6 (.inl rfl)
  have c7 := step c6 u7 (.inl rfl)
  have c8 := step c7 u8 (.inr rfl)
  have c9 := step c8 u9 (.inr rfl)
  have c10 := step c9 u10 (.inl rfl)
  have h3 : ∀ l < 2, s3.lane .xmm0 l = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (l * (d - 16))) 128 := fun l hl => by
    rw [u3.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
    · rw [ite_eq_left rfl, u2.other _ (by decide) 0 (by decide), u1.val 0 (by decide), ite_eq_left rfl, Nat.zero_mul]
    · rw [ite_eq_right (by decide), show s2.xmm .xmm1 = s2.lane .xmm1 0 from rfl, u2.val 0 (by decide), ite_eq_left rfl, u1.mem, Nat.one_mul]
  have h7 : ∀ l < 2, s7.lane .xmm0 l = XBinOp.eval .psubd (dup (BitVec.ofNat 32 (2 ^ (d - 1))))
      (fldV d l (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (l * (d - 16))) 128)) := fun l hl => by
    rw [u7.val l hl, c6.b l hl, u6.val l hl, c5.k l hl, u5.val l hl, c4.c l hl, u4.val l hl, c3.m l hl, h3 l hl]; rfl
  have h10 : ∀ l < 2, s10.lane .xmm0 l = lnV d l s.mem (s.gpr .rdi) := fun l hl => by
    rw [u10.val l hl, u9.other _ (by decide) l hl, u9.val l hl, u8.other _ (by decide) l hl, u8.val l hl, c8.q l hl, h7 l hl]; rfl
  refine wp_vst256 (a := s.gpr .rsi) (by rw [ea_at', hg]; simp) (by rw [hw]; exact hout) fun s11 g11 l11 m11 r11 w11 => ?_
  refine wp_addi' fun s12 u12 => wp_addi' fun s13 u13 => wp_subi' fun s14 u14 hz => WP.block_nil ?_
  refine ⟨s10.ymm .xmm0, by rw [u14.mem, u13.mem, u12.mem, m11, hm], fun i hi => ?_, ?_, ?_, ?_, ?_, by rw [u14.rd, u13.rd, u12.rd, r11, hr],
    by rw [u14.wr, u13.wr, u12.wr, w11, hw], fun r hr' => ?_, c10.lanes fun r _ l _ => by rw [u14.lane, u13.lane, u12.lane, l11]⟩
  · rw [State.ymm_eq, ext_app2 _ _ hi]
    by_cases h4 : i < 4
    · rw [ite_eq_left h4, h10 0 (by decide), show i / 4 = 0 by omega_using [h4]]
    · rw [ite_eq_right h4, h10 1 (by decide), show i / 4 = 1 by omega_using [h4, hi]]
  · rw [u14.other _ (by decide), u13.other _ (by decide), u12.gpr, g11, hg, Proof.MlKem.X86_64.sx_ofNat (by omega_using [hd16])]
  · rw [u14.other _ (by decide), u13.gpr, u12.other _ (by decide), g11, hg]; rfl
  · rw [u14.gpr, u13.other _ (by decide), u12.other _ (by decide), g11, hg]; rfl
  · rw [hz, u13.other _ (by decide), u12.other _ (by decide), g11, hg]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [u14.other _ hr'.1, u13.other _ hr'.2.1, u12.other _ hr'.2.2, g11, hg]

theorem vec_group {d : Nat} (hd : d = 18 ∨ d = 20) : UGroupOk (unpackVec d) (word d) d 8 d (Cst d) := fun s hc hin hout _ => by
  refine WP.mono (vec_run hd hc hin (by have := hout 0 32 (by decide); rwa [show s.gpr .rsi + BitVec.ofNat 64 (4 * 0) = s.gpr .rsi by simp] at this))
    fun s' ⟨V, hm, hV, di, si, cx, z, r, w, g, c⟩ => ⟨⟨fun j hj => ?_, ?_, di, si, cx, z, fun x hx => g x ?_, r, w⟩, c⟩
  · have hl : j / 4 < 2 := by omega_using [hj]
    have he : j % 4 < 4 := Nat.mod_lt _ (by decide)
    have hf := fld_ok hd hl he (a := s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (j / 4 * (d - 16))) 128)
      (H := digits 8 ((List.range d).map fun t => (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat)) fun t ht => by
        rw [byte, byte_readW _ _ (by omega_using [ht]), Offset.add_add,
          digits_range_get (fun _ _ => BitVec.isLt _) (by
            have : j / 4 * (d - 16) ≤ 1 * (d - 16) := Nat.mul_le_mul_right _ (by omega_using [hl])
            omega_using [this, ht, hd])]
    rw [Nat.div_add_mod] at hf
    have e := readW_writeW_inside s.mem (s.gpr .rsi) V (k := 4 * j) (n := 4) (by omega_using [hj]) (by decide)
    rw [show 8 * (4 * j) = 32 * j by omega_using []] at e
    rw [hm]
    refine e.trans ((hV j hj).trans ?_)
    rw [lnV, Arith.dword_caddV _ he, Arith.dword_psubd _ _ he, (cnt_tb d (by simpa using hd) _ hl _ he).2.2, ← hf, word, subModV,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hm]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · rintro h; exact hx (by revert h; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl) <;> simp)

theorem cst_ok {d : Nat} (hd : d = 18 ∨ d = 20) (s : State) :
    WP isa (.block (unpackCst d ++ ([.mov32 .rcx (.imm 32)] : List Instr))) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 8) ∧ s'.mem = s.mem ∧ Cst d s') ∧ Keep [.rax, .rcx] s s' := by
  simp only [unpackCst, List.append_assoc, List.cons_append, List.nil_append]
  have u1 := GUpd.setReg s .rax (s.syms unpackTabName)
  refine WP.cons (s' := s.setReg .rax (s.syms unpackTabName)) rfl ?_
  generalize s.setReg .rax (s.syms unpackTabName) = s1 at u1
  have hb : s1.gpr .rax = s1.syms unpackTabName := by rw [u1.gpr, u1.syms]
  have ho : ∀ o < 2, (s1.ea (at_ .rax (32 * (d - 18) + 32 * o)) - s1.syms unpackTabName).toNat = 8 * (4 * (d - 18) + 4 * o) := fun o h => by
    rw [ea_at', hb, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega_using [h, hd]
  have hl : ∀ o < 2, 4 * (d - 18) + 4 * o + 4 ≤ unpackTab.length := fun o h => by
    rw [show unpackTab.length = 16 from rfl]; omega_using [h, hd]
  refine wp_vtbl (o := 4 * (d - 18)) hb (ho 0 (by decide)) (hl 0 (by decide)) fun s2 u2 =>
    wp_vtbl (o := 4 * (d - 18) + 4) (by rw [u2.gpr, u2.syms]; exact hb) ?_ (hl 1 (by decide)) fun s3 u3 =>
    yconst_ok' _ _ fun s4 a4 o4 g4 m4 r4 w4 => yconst_ok' _ _ fun s5 a5 o5 g5 m5 r5 w5 => yconst_ok' _ _ fun s6 a6 o6 g6 m6 r6 w6 =>
    wp_mov32i fun s7 u7 => WP.block_nil ?_
  · have := ho 1 (by decide)
    rwa [ea_at', ← u2.gpr, ← u2.syms, ← ea_at'] at this
  refine ⟨⟨u7.gpr, by rw [u7.mem, m6, m5, m4, u3.mem, u2.mem, u1.mem], fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩,
    fun r hr => ?_, by rw [u7.rd, r6, r5, r4, u3.rd, u2.rd, u1.rd], by rw [u7.wr, w6, w5, w4, u3.wr, u2.wr, u1.wr]⟩
  · rw [u7.lane, o6 _ (by decide) l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, u3.other _ (by decide) l hl, u2.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  · rw [u7.lane, o6 _ (by decide) l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, u3.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  · rw [u7.lane, o6 _ (by decide) l hl, o5 _ (by decide) l hl, a4 l hl]
  · rw [u7.lane, o6 _ (by decide) l hl, a5 l hl]
  · rw [u7.lane, a6 l hl]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u7.other _ hr.2, g6 _ hr.1, g5 _ hr.1, g4 _ hr.1, u3.gpr, u2.gpr, u1.other _ hr.1]

/-- The length of a polynomial's encoding. -/
abbrev uLen (s : State) : Nat := 32 * (1 + bitlen (dArg s .rcx - 1))

/-- `vg_mldsa_bit_unpack_avx2(v = rdi, b = ecx, f = r8)`. -/
def K : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, uLen s⟩] ∧ s.wr = [pR (s.gpr .r8)] ∧ Region.Disjoint ⟨s.gpr .rdi, uLen s⟩ (pR (s.gpr .r8)) ∧
    (retR s).Disjoint (pR (s.gpr .r8)) ∧ (dArg s .rcx = 2 ^ 17 ∨ dArg s .rcx = 2 ^ 19)
  post s s' := PolyIs s'.mem (s.gpr .r8)
    (toRq (bitUnpack (bytesAt s.mem (s.gpr .rdi) (uLen s)) (dArg s .rcx - 1) (dArg s .rcx)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    (s₁.gpr .rcx).setWidth 32 = (s₂.gpr .rcx).setWidth 32

theorem wp {s₀ : State} (hp : K.pre s₀) :
    WP isa bitUnpackAvx2 s₀ fun s' => K.post s₀ s' ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, hB⟩ := hp
  obtain go : ∀ {d : Nat}, d = 18 ∨ d = 20 → dArg s₀ .rcx = 2 ^ (d - 1) → ∀ s : State,
      s.gpr .rdi = s₀.gpr .rdi → s.gpr .rsi = s₀.gpr .r8 → s.rd = s₀.rd → s.wr = s₀.wr → s.mem = s₀.mem →
      WP isa (unpackVecs d) s fun s' => K.post s₀ s' ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
    intro d hd hb s h1 h2 h3 h4 h5
    have hl : uLen s₀ = 32 * d := by rw [uLen, hb]; rcases hd with rfl | rfl <;> decide
    have hs : Shape d 8 d := by rcases hd with rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
    have hB19 : 2 ^ (d - 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega_using [hd])
    have hq : q = 8380417 := rfl
    rw [hl] at hrd hsep
    refine WP.mono (ugroups_ok (vec_group hd) hs (v := s₀.gpr .rdi) (p := s₀.gpr .r8) (s₀ := s₀)
      (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _))
      (by rw [hwr]; exact List.mem_singleton_self _) hsep (cst_ok hd s) h1 h2 h3 h4 h5)
      fun s' ⟨hc, hf, _⟩ => ⟨?_, hf⟩
    refine polyIs_of_toNat fun i hi => ?_
    obtain hy := field_lt (inNum s₀.mem (s₀.gpr .rdi) d) d i hs.d20
    have hy' := hy
    unfold inNum at hy'
    rw [hc i hi, word, subModV_ok _ _ (by rw [BitVec.toNat_ofNat]; omega_using [hB19, hq]) (by rw [BitVec.toNat_ofNat]; omega_using [hq, hy]),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ (d - 1) < 2 ^ 32 by omega_using [hB19]),
      Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using [hy]), toRq, Vector.getElem_map, bitUnpack_get _ _ _ hi,
      hl, hb, show bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = d by rcases hd with rfl | rfl <;> decide, ofInt_sub (by omega_using [hq, hy'])]
  unfold bitUnpackAvx2
  refine WP.seq (WP.mono (buPro_ok s₀) fun s₁ ⟨⟨cx₁, si₁, m₁⟩, k₁⟩ => WP.seq (WP.mono (Q := fun s' => K.post s₀ s' ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem)
    (sel_ok .rcx 131072 _ _ s₁ (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_) fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_)
    fun s₃ ⟨hP, hF⟩ => wp_vzu fun s₄ g₄ m₄ _ _ => WP.block_nil ⟨by simp only [K, m₄]; exact hP, by rw [m₄]; exact hF⟩))
  · exact go (d := 18) (.inl rfl) (by rw [← cx₁, lo_of_eq h]) s₂ (by rw [g₂, k₁.gpr (by decide)]) (by rw [g₂, si₁])
      (by rw [rd₂, k₁.2.1]) (by rw [wr₂, k₁.2.2]) (by rw [m₂, m₁])
  · exact go (d := 20) (.inr rfl) (hB.resolve_left (by rw [← cx₁]; exact lo_ne h)) s₂ (by rw [g₂, k₁.gpr (by decide)])
      (by rw [g₂, si₁]) (by rw [rd₂, k₁.2.1]) (by rw [wr₂, k₁.2.2]) (by rw [m₂, m₁])

theorem correct (s : State) (hs : K.pre s) : ∃ t s', Exec isa bitUnpackAvx2 s t s' ∧ abiPreserved s s' ∧ K.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := bitUnpackAvx2) [.rax, .rcx, .rsi, .rdi, .r10, .r11] (wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.1)), hb⟩

theorem ct : ConstantTime isa K.pre K.pub bitUnpackAvx2 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .r8, .rsp] [.rcx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1])
      fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr; exact hp.2.2.2)
    (by taint_decide)

end UnpackY

end VG.Proof.MlDsa.X86_64.Pack
