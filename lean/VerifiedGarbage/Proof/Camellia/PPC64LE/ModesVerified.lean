module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Modes
public import VerifiedGarbage.Impl.Modes.Ops
public import VerifiedGarbage.Proof.Camellia.CbcScratch
public import VerifiedGarbage.Proof.Camellia.CtrCipher
public import VerifiedGarbage.Proof.Camellia.CtrScratch
public import VerifiedGarbage.Proof.Camellia.FbScratch
public import VerifiedGarbage.Proof.Camellia.PPC64LE.ModesConstantTime
public import VerifiedGarbage.Proof.Camellia.PPC64LE.Verified
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Modes.PPC64LE.Core
public import VerifiedGarbage.Proof.Modes.PPC64LE.Seq
public import VerifiedGarbage.Proof.Modes.PPC64LE.Wide
public import VerifiedGarbage.Spec.Cfb
public import VerifiedGarbage.Spec.Ofb
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Modes.Addr
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Modes.PPC64LE.Modes
import VerifiedGarbage.Proof.Modes.Steps
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# Camellia's cores for the modes on PPC64LE

`coreSpec d`: the calls of `vg_camellia_crypt8` (`call8_wp`) are a core of the
modes (`CoreSpec`), whose key is the schedule in place, at `r3`, and the
number of rounds in `r28`; `oneOk d`: a call of `vg_camellia_crypt1` is one on
the first of its blocks.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE.Mode

open VG VG.PPC64LE VG.Impl.Camellia.PPC64LE
open VG.Impl.Modes.PPC64LE (sb)
open VG.Proof.Modes.PPC64LE (kept KeptBut ScrIn coreRegion blkRegion blkAddr CoreSpec OneOk)
open VG.Spec.Camellia (Direction)

/-- The key's arguments: the number of rounds and the schedule's words `k`,
read-only at `r3`, apart from the regions `rs`, and the rounds in `r28`. -/
def KeyArgs (s : State) (rs : List Region) (k : Nat × List (BitVec 64)) : Prop :=
  ∃ p : Addr, s.gpr .r3 = p ∧ s.gpr .r28 = BitVec.ofNat 64 k.1 ∧ (k.1 = 18 ∨ k.1 = 24) ∧
    k.2 = schedWords s.mem p k.1 ∧ (⟨p, 272⟩ : Region) ∈ s.rd ∧ p.toNat + 272 ≤ 2 ^ 64 ∧
    ∀ r ∈ rs, Region.Disjoint ⟨p, 272⟩ r

theorem keyArgs_congr {s s' : State} {rs : List Region} {k : Nat × List (BitVec 64)} (h : KeyArgs s rs k)
    (h3 : s'.gpr .r3 = s.gpr .r3) (h28 : s'.gpr .r28 = s.gpr .r28) (hrd : s'.rd = s.rd) (hf : Frame rs s.mem s'.mem) :
    KeyArgs s' rs k := by
  obtain ⟨p, hp, hr, hR, hws, hin, hfit, hdis⟩ := h
  refine ⟨p, by rw [h3, hp], by rw [h28, hr], hR, ?_, by rw [hrd]; exact hin, hfit, hdis⟩
  rw [hws]
  simp only [schedWords]
  refine List.map_congr_left fun i hi => ?_
  obtain hi := List.mem_range.mp hi
  obtain hl : 8 * i + 8 ≤ 272 := by simp only [Spec.Camellia.scheduleLength] at hi; omega_using [hR, hi]
  exact (wordAt_frame hf fun r hr => (hdis r hr).sub_left (VG.Offset.sub_base p hl)).symm

/-- The cipher of the direction `d`. -/
def dirCipher : Direction → Spec.Camellia.Subkeys → Spec.Cbc.Cipher
  | .encrypt => Spec.Camellia.cipher
  | .decrypt => Spec.Camellia.invCipher

/-- The cipher on a block in memory: its block function. -/
theorem dirCipher_bytes (d : Direction) (K : Spec.Camellia.Subkeys) (m : Mem) (p : Addr) :
    dirCipher d K (Spec.Aes.bytesAt m p 16) = (blockFn K d (Spec.Camellia.blockAt m p)).toList := by
  cases d
  · rw [dirCipher, Spec.Camellia.cipher, bytesAt_eq_blockAt, ofFn_toList]; rfl
  · rw [dirCipher, Spec.Camellia.invCipher, bytesAt_eq_blockAt, ofFn_toList]; rfl

/-- What the core keeps ready: the key's arguments, apart from its slots too. -/
def Ready (s : State) (B : Addr) (ws : List Region) (k : Nat × List (BitVec 64)) : Prop :=
  KeyArgs s (⟨B, 8 * slots⟩ :: ws) k

theorem kept_cgs : ∀ r ∈ kept, r ∉ cgs := by decide

/-- A call on the first `n` of the core's blocks. -/
theorem crypt_ok (d : Direction) {n : Nat} (hn : n ≤ 8) {c : Prog isa}
    (hc : ∀ {R : Nat} {S : Addr} {s : State}, (R = 18 ∨ R = 24) → s.gpr .r3 = S → s.gpr .r28 = BitVec.ofNat 64 R →
      KeysOk s S (R / 6) → (∀ i < n, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) 16) →
      WP isa c s (CallPost d R S n s))
    {s : State} {B : Addr} {ws : List Region} {k : Nat × List (BitVec 64)} (hB : s.gpr sb = B)
    (hS : ScrIn s B modeSlots) (hk : Ready s B ws k) :
    WP isa c s fun t => t.gpr sb = B ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Ready t B ws k ∧
      Frame [⟨B, 8 * slots⟩] s.mem t.mem ∧
      (∀ j < n, Spec.Aes.bytesAt t.mem (B + BitVec.ofNat 64 (16 * j)) 16 =
        dirCipher d (Spec.Camellia.subkeysOfWords k.1 k.2) (Spec.Aes.bytesAt s.mem (B + BitVec.ofNat 64 (16 * j)) 16)) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  obtain ⟨p, hp, h28, hR, hws, hin, -, -⟩ := id hk
  have hf := hS.fit
  have hB' : s.gpr .r5 = B := hB
  refine WP.mono (hc hR hp h28 (keysOk_of hR hin) fun i hi => ?_) fun t ⟨tg, trd, twr, tf, tb⟩ => ?_
  · rw [hB']
    exact ⟨_, hS.wr, VG.Offset.contains_base B (by simp only [modeSlots, slots]; omega) (by omega)⟩
  rw [hB'] at tf tb
  have tk : ∀ r ∈ kept, t.gpr r = s.gpr r := fun r hr => tg r (kept_cgs r hr)
  have tf' : Frame [⟨B, 8 * slots⟩] s.mem t.mem := tf.sub fun r hr => ⟨_, List.mem_cons_self, by
    rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by simp only [slots]; omega)⟩
  refine ⟨(tg _ (by decide)).trans hB, tk, keyArgs_congr hk (tk _ (by decide)) (tk _ (by decide)) trd
    (tf'.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self), tf', fun j hj => ?_, trd, twr⟩
  rw [dirCipher_bytes, bytesAt_eq_blockAt, tb j hj, hws]
  rfl

theorem blkAddr_eq (d : Direction) (B : Addr) (j : Nat) : blkAddr (core d) B j = B + BitVec.ofNat 64 (16 * j) := by
  show B + BitVec.ofNat 64 0 + BitVec.ofNat 64 (16 * j) = _
  rw [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero B]

/-- Camellia's core on eight blocks meets what the modes need. -/
def coreSpec (d : Direction) : CoreSpec (core d) where
  Key := Nat × List (BitVec 64)
  cipher k := dirCipher d (Spec.Camellia.subkeysOfWords k.1 k.2)
  KeyArgs := KeyArgs
  Ready := Ready
  cipher_len _ _ := by cases d <;> simp [dirCipher, Spec.Camellia.cipher, Spec.Camellia.invCipher, core]
  layout := ⟨by simp only [core]; decide, .inr rfl, by simp only [core]; decide, by simp only [core]; decide,
    by simp only [core]; decide⟩
  keyArgs_congr h e r _ _ f := keyArgs_congr h e.r3 (e _ (by decide) (by decide) (by decide) (by decide)) r f
  ready_frame h e r _ _ f hs _ := keyArgs_congr h e.r3 (e _ (by decide) (by decide) (by decide) (by decide)) r
    (f.sub fun r hr => let ⟨r', hr', h'⟩ := hs r hr; ⟨r', List.mem_cons_of_mem _ hr', h'⟩)
  prepare_wp {s B rs k} hB _ hm hk := by
    refine WP.of_runBlock ⟨s, rfl, ?_, hB, fun _ _ => rfl, Frame.refl _ _, rfl, rfl⟩
    obtain ⟨p, hp, h28, hR, hws, hin, hfit, hdis⟩ := hk
    refine ⟨p, hp, h28, hR, hws, hin, hfit, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hdis _ hm).sub_right (Region.sub_prefix (by simp only [core]; decide))
    · exact hdis r hr
  crypt_wp hB hS hk := WP.mono (crypt_ok d (Nat.le_refl 8) call8_wp hB hS hk)
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, fun j hj => by
      rw [blkAddr_eq]; exact h5 j hj, h6, h7⟩

/-- The call on one block enciphers the first of the core's. -/
theorem oneOk (d : Direction) : OneOk (coreSpec d) (call1 d) :=
  fun hB hS hk => WP.mono (crypt_ok d (n := 1) (by decide) call1_wp hB hS hk)
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, by rw [blkAddr_eq]; exact h5 0 (by decide), h6, h7⟩

/-- The core on one block. -/
def oneSpec (d : Direction) : CoreSpec (oneCore d) := (coreSpec d).withOne (oneOk d)

end VG.Proof.Camellia.PPC64LE.Mode

end

/-!
# Camellia's modes on PPC64LE meet their contracts

`cbcEncryptChained_verified`, `ofb_verified`, … : the modes of
`Proof/Modes/PPC64LE/` over Camellia's cores (`Mode.coreSpec` for CBC and CFB
decryption's and CTR's groups of eight, the single-block `Mode.oneSpec` for
the serial modes and, by `Mode.oneOk`, for the blocks left after the groups),
in the wrapper for the two key arguments (`wrap_wp`), with the working space
as the sixth argument (`modeContract`), meet the contracts with a scratch
buffer of 24 words (`Proof.Camellia.cbcEncChainedScratchContract`, …).
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE.Modes

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.Impl.Camellia.PPC64LE VG.Impl.Modes
open VG.Proof.Modes.PPC64LE (SeqPre ivR scrRegion S P Dp N Changes)
open VG.Proof.Camellia.PPC64LE (modePub modeContract)
open VG.Proof.Camellia.PPC64LE.Mode (coreSpec oneSpec oneOk KeyArgs dirCipher)
open VG.Proof.Camellia (schedWords)

/-! ## The wrapper -/

/-- The slot of the caller's `r28`. -/
abbrev extraA (s : State) : Addr := s.gpr .r8 + BitVec.ofNat 64 (8 * extraSlot)

/-- The state at the generic mode's entry: the caller's `r28` saved, the
number of rounds in `r28`, and the other arguments moved. -/
def entry (s : State) : State :=
  (((((({ s with mem := s.mem.writeW (extraA s) (s.gpr .r28) } : State).write .r28 (s.gpr .r4)).write .r4
    (s.gpr .r5)).write .r5 (s.gpr .r6)).write .r6 (s.gpr .r7)).write .r7 (s.gpr .r8))

theorem entry_gpr (s : State) (r : Reg) : (entry s).gpr r =
    if r = .r7 then s.gpr .r8 else if r = .r6 then s.gpr .r7 else if r = .r5 then s.gpr .r6 else
    if r = .r4 then s.gpr .r5 else if r = .r28 then s.gpr .r4 else s.gpr r := by
  simp only [entry, gpr_write]

@[simp] theorem entry_mem (s : State) : (entry s).mem = s.mem.writeW (extraA s) (s.gpr .r28) := rfl
@[simp] theorem entry_rd (s : State) : (entry s).rd = s.rd := rfl
@[simp] theorem entry_wr (s : State) : (entry s).wr = s.wr := rfl
@[simp] theorem entry_sp (s : State) : (entry s).sp = s.sp := rfl
@[simp] theorem entry_lr (s : State) : (entry s).lr = s.lr := rfl

theorem wrap_wp {p : Prog isa} {s : State} {Q : Mem → Prop}
    (hw : InRegions s.wr (extraA s) 8)
    (h : WP isa p (entry s) fun s' => abiPreserved (entry s) s' ∧ s'.gpr .r5 = s.gpr .r8 ∧
      s'.mem.readW (extraA s) 64 = s.gpr .r28 ∧ s'.wr = s.wr ∧ Q s'.mem) :
    WP isa (wrap p) s fun s' => abiPreserved s s' ∧ Q s'.mem := by
  unfold wrap
  refine WP.seq (WP.of_runBlock ⟨entry s, ?_, ?_⟩)
  · simp only [Impl.Modes.PPC64LE.mov, runBlock_cons, exec_std (by decide) hw, runStep_some, exec_or_self,
      runBlock_nil]
    simp only [entry, gpr_write]; rfl
  refine WP.seq (WP.mono h fun s₂ ⟨abi, sb, sv, wr, q⟩ => ?_)
  have hl : InRegions (s₂.rd ++ s₂.wr) (s₂.gpr Impl.Modes.PPC64LE.sb + BitVec.ofNat 64 (8 * extraSlot)) 8 := by
    show InRegions _ (s₂.gpr .r5 + _) 8
    rw [sb, wr]; obtain ⟨r, hr, hc⟩ := hw; exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine WP.of_runBlock ⟨_, by rw [runBlock_cons, exec_ld (by decide) hl, runStep_some, runBlock_nil], ?_⟩
  refine ⟨⟨fun r hr => ?_, by rw [sp_write, abi.2.1]; rfl, by rw [show (s₂.write _ _).lr = s₂.lr from rfl, abi.2.2]; rfl⟩,
    by rw [mem_write]; exact q⟩
  by_cases h28 : r = .r28
  · subst h28; rw [gpr_write_self]; show s₂.mem.readW (s₂.gpr .r5 + _) 64 = _; rw [sb]; exact sv
  · rw [gpr_write_of_ne _ _ h28, abi.1 r hr, entry_gpr]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h28

/-! ## The functions' contracts -/

/-- Camellia, and its inverse, under the subkeys of the schedule at `r3` and `r4`'s rounds. -/
abbrev ciph (s : State) : Spec.Cbc.Cipher :=
  Spec.Camellia.cipher (Spec.Camellia.subkeysAt s.mem (s.gpr .r3) (s.gpr .r4).toNat)
abbrev invCiph (s : State) : Spec.Cbc.Cipher :=
  Spec.Camellia.invCipher (Spec.Camellia.subkeysAt s.mem (s.gpr .r3) (s.gpr .r4).toNat)
/-- The chaining value. -/
abbrev ivAt (m : Mem) (s : State) : List Byte := Spec.Aes.bytesAt m (s.gpr .r5) 16
/-- The data, in blocks. -/
abbrev dataAt (m : Mem) (s : State) : List (List Byte) := Spec.Cbc.blocksAt m (s.gpr .r6) (s.gpr .r7).toNat

/-- The functions' postconditions. -/
def cbcEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cbcDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.decrypt (invCiph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)
def ofbPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Ofb.crypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Ofb.next (ciph s) (ivAt s.mem s) (s.gpr .r7).toNat
def cfbEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cfbDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.decrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)
def ctrPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Ctr.crypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Ctr.next (ivAt s.mem s) (s.gpr .r7).toNat

theorem modeSlots_eq : modeSlots = 24 := rfl
theorem slots_eq : slots = 16 := rfl
theorem extraSlot_eq : extraSlot = 22 := rfl

theorem entry_frame (s : State) : Frame [(⟨extraA s, 8⟩ : Region)] s.mem (entry s).mem :=
  (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ _)

section
variable {post : State → State → Prop} {s : State}

theorem extra_in (hs : (modeContract post).pre s) : InRegions s.wr (extraA s) 8 := by
  have h := hs
  obtain ⟨-, hwr, -⟩ := h
  exact ⟨⟨s.gpr .r8, 8 * modeSlots⟩, by rw [hwr]; simp, VG.Offset.contains_base _
    (by rw [extraSlot_eq, modeSlots_eq]; decide) (by rw [extraSlot_eq]; decide)⟩

/-- The slot `wrap` writes, apart from a region apart from the scratch buffer. -/
theorem extra_apart {R : Region} (h : R.Disjoint ⟨s.gpr .r8, 8 * modeSlots⟩) :
    ∀ r ∈ [(⟨extraA s, 8⟩ : Region)], R.Disjoint r := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr
  exact h.sub_right (VG.Offset.sub_base _ (by rw [extraSlot_eq, modeSlots_eq]; decide))

theorem iv_entry (hs : (modeContract post).pre s) : Spec.Aes.bytesAt (entry s).mem (s.gpr .r5) 16 = Spec.Aes.bytesAt s.mem (s.gpr .r5) 16 := by
  have h := hs
  obtain ⟨-, -, -, -, -, -, dVS, -⟩ := h
  exact Proof.Modes.bytesAt_frame (entry_frame s) (extra_apart dVS) (by decide)

theorem data_entry (hs : (modeContract post).pre s) : Proof.Modes.chunksAt 16 (entry s).mem (s.gpr .r6) (s.gpr .r7).toNat =
    Proof.Modes.chunksAt 16 s.mem (s.gpr .r6) (s.gpr .r7).toNat := by
  have h := hs
  obtain ⟨-, -, -, -, -, -, -, dDS, -, -, fD, -⟩ := h
  exact Proof.Modes.PPC64LE.chunksAt_frame (entry_frame s) (extra_apart dDS) (by omega_using [fD])

theorem key_entry (hs : (modeContract post).pre s) (R : Nat) (hR : R = 18 ∨ R = 24) :
    schedWords (entry s).mem (s.gpr .r3) R = schedWords s.mem (s.gpr .r3) R := by
  have h := hs
  obtain ⟨-, -, -, -, dKS, -⟩ := h
  simp only [schedWords]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hl : 8 * i + 8 ≤ 272 := by simp only [Spec.Camellia.scheduleLength] at hi; omega_using [hR, hi]
  exact Proof.Camellia.wordAt_frame (entry_frame s) fun r hr =>
    (extra_apart dKS r hr).sub_left (VG.Offset.sub_base _ hl)

theorem rounds_of (hs : (modeContract post).pre s) : ((s.gpr .r4).toNat = 18 ∨ (s.gpr .r4).toNat = 24) := hs.2.2.2.2.2.2.2.2.2.2.2.2

/-- `modeContract`'s precondition gives the modes'. -/
theorem seqPre_of (hs : (modeContract post).pre s) {M : Mode} (c : Impl.Modes.PPC64LE.Core) (hT : c.total = modeSlots)
    (hbw : c.bw = 4) (hL : Proof.Modes.PPC64LE.Layout c) (hstep : M.step = 16) : SeqPre c M (entry s) := by
  have h := hs
  obtain ⟨hrd, hwr, -, -, -, dVD, dVS, dDS, -, fV, fD, fS, -⟩ := h
  have e16 : 4 * c.bw = 16 := by rw [hbw]
  have eS : scrRegion c (S (entry s)) = ⟨s.gpr .r8, 8 * modeSlots⟩ := by
    simp [scrRegion, S, entry_gpr, hT]
  have eV : ivR (entry s) c = ⟨s.gpr .r5, 16⟩ := by simp [ivR, P, entry_gpr, hbw]
  have eD : Proof.Modes.PPC64LE.dataRegion (Dp (entry s)) M.step (N (entry s)) = ⟨s.gpr .r6, 16 * (s.gpr .r7).toNat⟩ := by
    simp [Proof.Modes.PPC64LE.dataRegion, Dp, N, entry_gpr, hstep]
  refine ⟨⟨by rw [show (8 * c.total) = 8 * modeSlots by rw [hT], show S (entry s) = s.gpr .r8 by
      simp [S, entry_gpr], entry_wr, hwr]; simp, by simpa [S, entry_gpr, hT] using fS⟩,
    by rw [eV, entry_rd, entry_wr, hwr]; simp, fun _ => by rw [eV, entry_wr, hwr]; simp,
    by rw [e16]; simpa [P, entry_gpr] using fV, by rw [eD, entry_wr, hwr]; simp,
    by rw [hstep]; simpa [Dp, N, entry_gpr] using fD, by rw [eD, eS]; exact dDS,
    by rw [eV, eS]; exact dVS, fun _ => by rw [eV, eD]; exact dVD, ⟨by omega_using [hstep], by rw [e16]; omega_using [hstep]⟩,
    hL⟩

theorem keyArgs_of (hs : (modeContract post).pre s) {M : Mode} (c : Impl.Modes.PPC64LE.Core) (hT : c.total = modeSlots)
    (hstep : M.step = 16) :
    KeyArgs (entry s) (Proof.Modes.PPC64LE.wrs0 c M (entry s))
      ((s.gpr .r4).toNat, schedWords s.mem (s.gpr .r3) (s.gpr .r4).toNat) := by
  have hR := rounds_of hs
  have h := hs
  obtain ⟨hrd, -, -, dKD, dKS, -, -, -, fK, -⟩ := h
  refine ⟨s.gpr .r3, by simp [entry_gpr], by simp [entry_gpr], hR, (key_entry hs _ hR).symm,
    by rw [entry_rd, hrd]; simp, fK, fun r hr => ?_⟩
  simp only [Proof.Modes.PPC64LE.wrs0, Proof.Modes.PPC64LE.wrs, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · simpa [Proof.Modes.PPC64LE.dataRegion, Dp, N, entry_gpr, hstep] using dKD
  · simpa [scrRegion, S, entry_gpr, hT] using dKS

/-- A mode over the core, wrapped: its results on the entry's memory. -/
theorem run_wrapped (hs : (modeContract post).pre s) {c : Impl.Modes.PPC64LE.Core}
    (hsl : c.slots = slots) (hbw : c.bw = 4) {M : Mode} (hstep : M.step = 16)
    {X : State → Prop} {p : Prog isa}
    (hres : WP isa p (entry s) fun s' => abiPreserved (entry s) s' ∧ X s')
    (hch : WP isa p (entry s) (Changes c M (entry s))) :
    WP isa (wrap p) s fun s' => abiPreserved s s' ∧ ∃ s₂ : State, s₂.mem = s'.mem ∧ X s₂ := by
  have h := hs
  obtain ⟨hrd, hwr, -, -, -, dVD, dVS, dDS, -, fV, fD, fS, -⟩ := h
  refine wrap_wp (Q := fun m => ∃ s₂ : State, s₂.mem = m ∧ X s₂) (extra_in hs) ?_
  obtain ⟨t, s', he, ⟨abi, r⟩, ch⟩ := WP.and hres hch
  refine ⟨t, s', he, abi, by simpa [S, entry_gpr, Impl.Modes.PPC64LE.sb] using ch.sb, ?_, by rw [(Exec.rdwr he).2.1]; rfl, s', rfl, r⟩
  have hfit := fS
  have ex : ∀ r ∈ [Proof.Modes.PPC64LE.coreRegion c (S (entry s)), Proof.Modes.PPC64LE.modeR c (S (entry s)),
      Proof.Modes.PPC64LE.dataRegion (Dp (entry s)) M.step (N (entry s)), ivR (entry s) c],
      Region.Disjoint ⟨extraA s, 8⟩ r := by
    intro r hr
    have eS : S (entry s) = s.gpr .r8 := by simp [S, entry_gpr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [eS]; exact VG.Offset.disjoint_base _ (by simp [extraSlot_eq, hsl, slots_eq])
        (by rw [modeSlots_eq] at hfit; rw [extraSlot_eq]; omega_using [])
    · rw [eS]; exact VG.Offset.disjoint _ (.inr (by simp [extraSlot_eq, hsl, slots_eq]))
        (by rw [modeSlots_eq] at hfit; rw [extraSlot_eq]; omega_using []) (by rw [modeSlots_eq] at hfit; simp [hsl, slots_eq])
    · have e : Proof.Modes.PPC64LE.dataRegion (Dp (entry s)) M.step (N (entry s)) = ⟨s.gpr .r6, 16 * (s.gpr .r7).toNat⟩ := by
        simp [Proof.Modes.PPC64LE.dataRegion, Dp, N, entry_gpr, hstep]
      rw [e]
      exact (extra_apart dDS _ (List.mem_singleton_self _)).symm
    · have e : ivR (entry s) c = ⟨s.gpr .r5, 16⟩ := by simp [ivR, P, entry_gpr, hbw]
      rw [e]
      exact (extra_apart dVS _ (List.mem_singleton_self _)).symm
  rw [ch.frame.readW (Region.contains_self _ _) ex (by decide), entry_mem, Mem.readW_writeW_self64]

end

/-! ## Correctness -/

attribute [local irreducible] Spec.Camellia.cipher Spec.Camellia.invCipher in
/-- The core's cipher is the contract's, without unfolding it. -/
theorem cipher_enc (m : Mem) (p : Addr) (R : Nat) :
    (coreSpec .encrypt).cipher (R, schedWords m p R) = Spec.Camellia.cipher (Spec.Camellia.subkeysAt m p R) :=
  rfl

attribute [local irreducible] Spec.Camellia.cipher Spec.Camellia.invCipher in
theorem cipher_ser (m : Mem) (p : Addr) (R : Nat) :
    (oneSpec .encrypt).cipher (R, schedWords m p R) = Spec.Camellia.cipher (Spec.Camellia.subkeysAt m p R) :=
  rfl

attribute [local irreducible] Spec.Camellia.cipher Spec.Camellia.invCipher in
theorem cipher_dec (m : Mem) (p : Addr) (R : Nat) :
    (coreSpec .decrypt).cipher (R, schedWords m p R) = Spec.Camellia.invCipher (Spec.Camellia.subkeysAt m p R) :=
  rfl

theorem entry_args (s : State) : P (entry s) = s.gpr .r5 ∧ Dp (entry s) = s.gpr .r6 ∧
    N (entry s) = (s.gpr .r7).toNat := by
  simp [P, Dp, N, entry_gpr]

theorem cbcEncryptChained_correct (s : State) (hs : (modeContract cbcEncPost).pre s) :
    ∃ t s', Exec isa cbcEncryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract cbcEncPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.cbcEncChained_wp (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.cbcEncChained 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.cbcEncChained 4) rfl)
  have hc := Proof.Modes.PPC64LE.cbcEncChained_changes (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.cbcEncChained 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.cbcEncChained 4) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl hw hc) fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_ser] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_ser] at h3
    exact h3

theorem ofb_correct (s : State) (hs : (modeContract ofbPost).pre s) :
    ∃ t s', Exec isa ofb s t s' ∧ abiPreserved s s' ∧ (modeContract ofbPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.ofb_wp (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.ofb 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.ofb 4) rfl)
  have hc := Proof.Modes.PPC64LE.ofb_changes (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.ofb 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.ofb 4) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl hw hc) fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_ser] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, eP,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs] at h3
    rw [cipher_ser] at h3
    exact h3

theorem cfbEncrypt_correct (s : State) (hs : (modeContract cfbEncPost).pre s) :
    ∃ t s', Exec isa cfbEncrypt s t s' ∧ abiPreserved s s' ∧ (modeContract cfbEncPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.cfbEnc_wp (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.cfbEnc 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.cfbEnc 4) rfl)
  have hc := Proof.Modes.PPC64LE.cfbEnc_changes (oneSpec .encrypt)
    (seqPre_of hs (oneCore .encrypt) rfl rfl (oneSpec .encrypt).layout (M := Mode.cfbEnc 4) rfl) (keyArgs_of hs (oneCore .encrypt) rfl (M := Mode.cfbEnc 4) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl hw hc) fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_ser] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (oneCore .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_ser] at h3
    exact h3

theorem cfbDecrypt_correct (s : State) (hs : (modeContract cfbDecPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (modeContract cfbDecPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.cfbDecWideWith_wp (coreSpec .encrypt) (oneOk .encrypt) (lg := 3) (by decide) (by decide) (by decide)
    (seqPre_of hs (core .encrypt) rfl rfl (coreSpec .encrypt).layout (M := Mode.cfbDecEarly 4) rfl) (keyArgs_of hs (core .encrypt) rfl (M := Mode.cfbDecEarly 4) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl (WP.mono hw fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)) (WP.mono hw fun _ h => h.2.2.2))
    fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (core .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_enc] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (core .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs] at h3
    exact h3

theorem cbcDecryptChained_correct (s : State) (hs : (modeContract cbcDecPost).pre s) :
    ∃ t s', Exec isa cbcDecryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract cbcDecPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.cbcDecWideWith_wp (coreSpec .decrypt) (oneOk .decrypt) (lg := 3) (by decide) (by decide) (by decide)
    (seqPre_of hs (core .decrypt) rfl rfl (coreSpec .decrypt).layout (M := Mode.cbcDecChained 4) rfl) (keyArgs_of hs (core .decrypt) rfl (M := Mode.cbcDecChained 4) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl (WP.mono hw fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)) (WP.mono hw fun _ h => h.2.2.2))
    fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (core .decrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_dec] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (core .decrypt).bw = 16 from rfl, iv_entry hs, data_entry hs] at h3
    exact h3

theorem ctr_correct (s : State) (hs : (modeContract ctrPost).pre s) :
    ∃ t s', Exec isa ctr s t s' ∧ abiPreserved s s' ∧ (modeContract ctrPost).post s s' := by
  have hw := Proof.Modes.PPC64LE.ctrWideWith_wp (coreSpec .encrypt) (oneOk .encrypt) (lg := 3) rfl (by decide) (by decide) (by decide)
    (seqPre_of hs (core .encrypt) rfl rfl (coreSpec .encrypt).layout (M := Mode.ctrEarly) rfl) (keyArgs_of hs (core .encrypt) rfl (M := Mode.ctrEarly) rfl)
  obtain ⟨eP, eD, eN⟩ := entry_args s
  rw [eP, eD, eN] at hw
  refine WP.mono (run_wrapped hs rfl rfl rfl (WP.mono hw fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)) (WP.mono hw fun _ h => h.2.2.2))
    fun s' ⟨abi, s₂, hm, h2, h3⟩ => ⟨abi, ?_, ?_⟩
  all_goals rw [← hm]
  · simp only [Proof.Modes.PPC64LE.iv0, Proof.Modes.PPC64LE.blocks0, eP, eD, eN,
      show 4 * (core .encrypt).bw = 16 from rfl, iv_entry hs, data_entry hs, cipher_enc] at h2
    exact h2
  · simp only [Proof.Modes.PPC64LE.iv0, eP,
      show 4 * (core .encrypt).bw = 16 from rfl, iv_entry hs] at h3
    exact h3

/-! ## The contracts -/

/-- A state satisfying the modes' precondition: the schedule at `0x1000`,
18 rounds, the IV at `0x2000`, no data at `0x3000`, and the scratch buffer at
`0x4000`. -/
def modeSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 18 | .r5 => 0x2000 | .r6 => 0x3000 | .r8 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 192⟩]

theorem modePub_iff (s₁ s₂ : State) : modePub s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 := by
  simp [modePub]

theorem cbcEncryptChained_verified :
    Verified target cbcEncryptChained (Proof.Camellia.cbcEncChainedScratchContract abi 24) := by
  refine Verified.of_correct cbcEncryptChained_correct cbcEncryptChained_constantTime ?_
  sig_implies [Proof.Camellia.cbcEncChainedScratchContract, Proof.Camellia.cbcChainedScratchSig,
    Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Proof.Camellia.cbcEncChainedPost, abi, argRegs,
    modeContract, cbcEncPost, modePub_iff, modeSlots_eq] [modeSat] using modeSat

theorem cbcDecryptChained_verified :
    Verified target cbcDecryptChained (Proof.Camellia.cbcDecChainedScratchContract abi 24) := by
  refine Verified.of_correct cbcDecryptChained_correct cbcDecryptChained_constantTime ?_
  sig_implies [Proof.Camellia.cbcDecChainedScratchContract, Proof.Camellia.cbcChainedScratchSig,
    Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Proof.Camellia.cbcDecChainedPost, abi, argRegs,
    modeContract, cbcDecPost, modePub_iff, modeSlots_eq] [modeSat] using modeSat

theorem ofb_verified : Verified target ofb (Proof.Camellia.ofbScratchContract abi 24) := by
  refine Verified.of_correct ofb_correct ofb_constantTime ?_
  sig_implies [Proof.Camellia.ofbScratchContract, Proof.Camellia.ofbScratchSig, Spec.Camellia.ofbSig,
    Spec.Camellia.ofbPre, Proof.Camellia.ofbPostSk, abi, argRegs, modeContract, ofbPost, modePub_iff,
    modeSlots_eq] [modeSat] using modeSat

theorem cfbEncrypt_verified : Verified target cfbEncrypt (Proof.Camellia.cfbEncScratchContract abi 24) := by
  refine Verified.of_correct cfbEncrypt_correct cfbEncrypt_constantTime ?_
  sig_implies [Proof.Camellia.cfbEncScratchContract, Proof.Camellia.cfbScratchSig, Spec.Camellia.cfbSig,
    Spec.Camellia.cfbPre, Proof.Camellia.cfbEncryptPostSk, abi, argRegs, modeContract, cfbEncPost, modePub_iff,
    modeSlots_eq] [modeSat] using modeSat

theorem cfbDecrypt_verified : Verified target cfbDecrypt (Proof.Camellia.cfbDecScratchContract abi 24) := by
  refine Verified.of_correct cfbDecrypt_correct cfbDecrypt_constantTime ?_
  sig_implies [Proof.Camellia.cfbDecScratchContract, Proof.Camellia.cfbScratchSig, Spec.Camellia.cfbSig,
    Spec.Camellia.cfbPre, Proof.Camellia.cfbDecryptPostSk, abi, argRegs, modeContract, cfbDecPost, modePub_iff,
    modeSlots_eq] [modeSat] using modeSat

theorem ctr_verified : Verified target ctr (Proof.Camellia.ctrScratchContract abi 24) := by
  refine Verified.of_correct ctr_correct ctr_constantTime ?_
  sig_implies [Proof.Camellia.ctrScratchContract, Proof.Camellia.ctrScratchSig, Spec.Camellia.ctrSig,
    Spec.Camellia.ctrPre, Proof.Camellia.ctrPostSk, abi, argRegs, modeContract, ctrPost, modePub_iff,
    modeSlots_eq] [modeSat] using modeSat

end VG.Proof.Camellia.PPC64LE.Modes
