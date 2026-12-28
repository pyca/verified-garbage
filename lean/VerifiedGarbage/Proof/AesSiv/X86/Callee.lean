module

public import VerifiedGarbage.Impl.AesSiv.X86
public import VerifiedGarbage.Proof.AesGcm.X86.Common
public import VerifiedGarbage.Proof.CmacAes.Stream.X86.Call
public import VerifiedGarbage.Proof.CmacAes.X86.Verified
import VerifiedGarbage.Proof.Aes.X86.AesNi.Lit
import VerifiedGarbage.Proof.Aes.X86.VariantProof
import VerifiedGarbage.Proof.AesSiv.X86.Run
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Impl.AesSiv.X86
meta import VerifiedGarbage.Proof.Aes.X86.AesNi.Lit
meta import VerifiedGarbage.Proof.Aes.X86.VariantProof
meta import VerifiedGarbage.Proof.AesGcm.X86.Common
meta import VerifiedGarbage.Proof.AesSiv.X86.Run
meta import VerifiedGarbage.Proof.CmacAes.Stream.X86.Call
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# AES-SIV on x86: calling `vg_cmac_aes_finalize` with any subkeys

Untrusted: everything here is checked by Lean. `vg_cmac_aes_finalize`'s
contract gives the CMAC of the message only when the subkeys in its `key`
are those of the key schedule's cipher. Its code needs no such thing: it
computes `CIPH_K(C ⊕ Mₙ)` from whatever subkeys `key` holds, for the chaining
value `C` at `state` and the last block `Mₙ` of §6.2 step 4
(`finalize_raw_wp`, as x86-64's AES-SIV has it). AES-SIV's contracts compute
with the subkeys its key context holds (`Spec.Siv.ctxMac`), so its calls use
this (`finr_call`), with `WP.callWith` from this correctness of the same
code.
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86

open VG VG.X86
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Proof.CmacAes.X86
open VG.Proof.CmacAes.Stream.X86 (FArgsW ScrReg rs6 hrs6 fin_nosp fin_stack entry_bytes back_bytes eq_ofNat fRd fWr)
open VG.Impl.CmacAes.X86 (finalize finPre saved)

/-- What `vg_cmac_aes_finalize`'s code computes, from any subkeys. -/
def finalizeRawX86 : Contract isa where
  pre := finalizeX86.pre
  post s s' :=
    Spec.Aes.bytesAt s'.mem ((arg s 2).setWidth 64) 16 =
      Spec.Cmac.aesWith (arg s 1).toNat (Spec.Aes.bytesAt s.mem ((arg s 0).setWidth 64) (16 * ((arg s 1).toNat + 1)))
        (Spec.Cmac.xor (mn s) (Spec.Aes.bytesAt s.mem ((arg s 2).setWidth 64) 16))
  pub := finalizeX86.pub

theorem finalize_raw_wp (v : Ctr32Impl) {s₀ : State} (h0 : finalizeX86.pre s₀) :
    WP isa (finalize v.callee) s₀ fun s' => abiPreserved s₀ s' ∧ finalizeRawX86.post s₀ s' := by
  refine WP.of_fp (Proof.CmacAes.X86.finalize_fp v) ?_
  have hp := FPre.of h0
  have hR := hp.rounds
  have hRb : 16 * (R s₀ + 1) ≤ 240 := by rcases hR with h | h | h <;> omega_using [h]
  have hsc : (arg s₀ 5).toNat + 2176 ≤ 2 ^ 32 := hp.scr_fit
  have cA := hp.cA
  unfold finalize
  refine WP.seq (WP.mono (finPre_wp hp) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (ctr_call v h₁.pre) fun s₂ h₂ => ?_)
  have hb : below (s₁.gpr .esp) 32 = stkR s₀ := by rw [h₁.esp]; exact hp.below_eq
  have f₁ : Frame [stR s₀, ⟨(S s₀).setWidth 64, 2064⟩, stkR s₀] (savedMem s₀) s₁.mem :=
    h₁.frame.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨(S s₀).setWidth 64, 2064⟩, by simp, Offset.sub_base _ (by decide)⟩
      · exact ⟨stR s₀, by simp, fun _ h => h⟩
  have f₂ : Frame [stR s₀, ⟨(S s₀).setWidth 64, 2064⟩, stkR s₀] (savedMem s₀) s₂.mem := by
    have fr := h₂.frame
    rw [hb, cA] at fr
    refine f₁.trans (fr.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨⟨(S s₀).setWidth 64, 2064⟩, by simp, Offset.sub_base _ (by decide)⟩
    · exact ⟨stR s₀, by simp, fun _ h => h⟩
    · exact ⟨⟨(S s₀).setWidth 64, 2064⟩, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨stkR s₀, by simp, fun _ h => h⟩
  have big₁ := UPre.big_of f₁
  have big₂ := UPre.big_of f₂
  have esp₂ : s₂.gpr .esp = E s₀ := by rw [h₂.saved .esp (by simp [calleeSaved]), h₁.esp]
  have rdwr₂ : s₂.rd ++ s₂.wr = [keyR s₀, lastR s₀, argsR s₀, stR s₀, scrR s₀] := by
    rw [h₂.rd, h₂.wr, h₁.rd, h₁.wr, hp.rd, hp.wr]; rfl
  have hrw₂ : s₂.rd ++ s₂.wr = s₀.rd ++ s₀.wr := by rw [h₂.rd, h₂.wr, h₁.rd, h₁.wr]
  have sl : ∀ r d, (r, d) ∈ saved → s₂.mem.readW ((S s₀).setWidth 64 + BitVec.ofNat 64 d) 32 = s₀.gpr r := by
    intro r d hrd
    have hb := saved_bound _ hrd
    rw [f₂.readW (r := ⟨(S s₀).setWidth 64 + BitVec.ofNat 64 d, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.st_scr.symm.sub_left (UPre.scr_sub (by omega))
      · exact Offset.disjoint_base _ hb.1 (by omega)
      · exact hp.b_scr.symm.sub_left (UPre.scr_sub (by omega))) (by decide), savedMem_slot s₀ hrd]
  have sch : Spec.Aes.bytesAt s₁.mem ((W s₀).setWidth 64) (16 * (R s₀ + 1)) =
      Spec.Aes.bytesAt s₀.mem ((W s₀).setWidth 64) (16 * (R s₀ + 1)) :=
    Proof.Cmac.bytesAt_frame big₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.key_st.sub_left (Region.sub_prefix (by omega_using [hR]))
      · exact hp.key_scr.sub_left (Region.sub_prefix (by omega_using [hR]))
      · exact hp.b_key.symm.sub_left (Region.sub_prefix (by omega_using [hR]))) (by omega_using [hR])
  rw [restore_eq]
  refine wp_arg (s₀ := s₀) esp₂ (by rw [hrw₂]; exact hp.arg_in (by decide)) (hp.arg_keep big₂ (by decide))
    fun s₃ u₃ => ?_
  refine Spill.restore_ofNat_ok saved saved_fits (by rw [u₃.gpr]; omega_using [hsc]) saved_ne_eax (fun p hp' => ?_)
    (fun p hp' => by rw [u₃.gpr, u₃.mem]; exact sl p.1 p.2 hp') fun s₄ r₄ => WP.block_nil ?_
  · have hb := saved_bound p hp'
    rw [u₃.gpr, u₃.rd, u₃.wr, rdwr₂]
    exact ⟨scrR s₀, by simp, Offset.contains_base _ (by omega_using [hb]) (by omega_using [hb])⟩
  intro hbp
  refine ⟨⟨r₄.abiFp (by decide) (by decide) (by rw [u₃.other _ (by decide), esp₂]) hbp, ?_⟩, ?_⟩
  · rw [r₄.mem, u₃.mem]
    have rs : (retR s₀).Disjoint (stkR s₀) := by
      have := Offset.disjoint_below_above ((E s₀).setWidth 64) (m := 32) (a := 0) (l := 4) (by decide)
      rw [add0] at this
      exact this.symm
    exact big₂.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.ret_st
      · exact hp.ret_scr
      · exact rs) (by decide)
  · show Spec.Aes.bytesAt s₄.mem ((St s₀).setWidth 64) 16 = _
    rw [r₄.mem, u₃.mem, h₂.out, sch, cA, h₁.blk]

/-- What a call of `vg_cmac_aes_finalize` leaves, from any subkeys. -/
structure FRPost (s : State) (K St P S : BitVec 32) (L R : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨St.setWidth 64, 16⟩, ⟨S.setWidth 64, 2176⟩, below (s.gpr .esp) 60] s.mem s'.mem
  out : Spec.Aes.bytesAt s'.mem (St.setWidth 64) 16 =
    Spec.Cmac.aesWith R (Spec.Aes.bytesAt s.mem (K.setWidth 64) (16 * (R + 1)))
      (Spec.Cmac.xor (Spec.Cmac.lastBlock 16 (Spec.Aes.bytesAt s.mem (K.setWidth 64 + BitVec.ofNat 64 240) 16)
          (Spec.Aes.bytesAt s.mem (K.setWidth 64 + BitVec.ofNat 64 256) 16)
          (Spec.Aes.bytesAt s.mem (P.setWidth 64) L))
        (Spec.Aes.bytesAt s.mem (St.setWidth 64) 16))

theorem finr_call (v : Ctr32Impl) {w : ScrReg} {s : State} {K St P S : BitVec 32} {L R : Nat}
    (h : FArgsW w s K St P S L R) :
    WP isa (.frame (.push (rs6 w)) (.call ("vg_cmac_aes_finalize" ++ v.suffix) (finalize v.callee)) (.pop .eax 6)) s
      (FRPost s K St P S L R) := by
  have hR := toNat_rounds h.rounds
  have hL : (BitVec.ofNat 32 L).toNat = L := eq_ofNat rfl (by have := h.len; omega_using [this])
  have hRb : 16 * (R + 1) ≤ 272 := by rcases h.rounds with h | h | h <;> omega_using [h]
  have he := h.esp
  refine WP.callWith (rs := rs6 w) (k := finalizeRawX86) (fun _ hs => finalize_raw_wp v hs) (fin_nosp v) (by simp)
    (hrs6 w) (by rw [(fin_stack v)]; simp only [List.length_cons, List.length_nil]; omega_using [he])
    ⟨h.callPre.pre, h.callPre.cov, h.callPre.covw⟩
    fun s' rd' wr' cs' f' ⟨s₂, m₂, post⟩ => ?_
  obtain ⟨a0, a1, a2, a3, a4, -⟩ := h.args
  rw [(fin_stack v)] at f'
  refine ⟨rd', wr', cs', f'.mono fun r hr => by simpa using hr, ?_⟩
  have keep : ∀ {p : Addr} {k : Nat}, (below (s.gpr .esp) 60).Disjoint ⟨p, k⟩ → k ≤ 2 ^ 64 →
      Spec.Aes.bytesAt (pushed (rs6 w) s).callEntry.mem p k = Spec.Aes.bytesAt s.mem p k :=
    fun hd hk => entry_bytes h.fit (hrs6 w) (by simp) he hd hk
  simp only [finalizeRawX86, mn, W, Dp, N, arg_withRegions, State.withRegions_mem, a0, a1, a2, a3, a4, hR, hL]
    at post
  rw [← back_bytes (rs := rs6 w) (by simp) he m₂ h.bSt (by decide)] at post
  have eK := keep (h.bK.sub_right (Region.sub_prefix hRb)) (by omega_using [hR])
  have eK1 := keep (p := K.setWidth 64 + BitVec.ofNat 64 240) (k := 16)
    (h.bK.sub_right (Offset.sub_base (K.setWidth 64) (d := 240) (n := 16) (by decide))) (by decide)
  have eK2 := keep (p := K.setWidth 64 + BitVec.ofNat 64 256) (k := 16)
    (h.bK.sub_right (Offset.sub_base (K.setWidth 64) (d := 256) (n := 16) (by decide))) (by decide)
  have eSt := keep h.bSt (by decide)
  have eP := keep h.bP (by omega_using [hL])
  rw [eK, eK1, eK2, eSt, eP] at post
  exact post

end VG.Proof.AesSiv.X86

end

/-! ### `AesSiv.X86.Env`, which this module and modules that import it used -/

section

/-!
# AES-SIV on x86: where everything is

Untrusted: everything here is checked by Lean. The key context (512 bytes
at `C`), the working space (2576 bytes at `W`) and the 60 bytes of stack
below `SP` that the calls use (`Lay`); what a state may access (`Perm`); the
registers holding `W` and the stack pointer (`Env`); and the public values
the entry keeps in `W` (`Slots`). The pieces write only the parts of `W`
but those (and the data, and the stack below `SP`), so the slots and our
caller's registers saved in `W` stay as the entry left them.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesSiv.X86

open VG VG.X86
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesGcm.X86 (w64 toNat_ofNat32 toNat_add32 w64_add covers_off in_off in_left covers_left
  covers_cons covers_nil slotv)

/-! ## Covering -/

/-! ## The regions -/

/-- The key context, `W` and the stack below `SP` used by the calls. -/
structure Lay (C W SP : BitVec 32) : Prop where
  fc : C.toNat + 512 ≤ 2 ^ 32
  fw : W.toNat + 2576 ≤ 2 ^ 32
  sp : 60 ≤ SP.toNat
  c_w : (⟨w64 C, 512⟩ : Region).Disjoint ⟨w64 W, 2576⟩
  stk_c : (below SP 60).Disjoint ⟨w64 C, 512⟩
  stk_w : (below SP 60).Disjoint ⟨w64 W, 2576⟩

/-- What a state may access. -/
structure Perm (C W : BitVec 32) (s : State) : Prop where
  c : Covers [⟨w64 C, 512⟩] (s.rd ++ s.wr)
  w : Covers [⟨w64 W, 2576⟩] s.wr

/-- The registers holding `W` and the stack pointer, and what the state may
access. -/
structure Env (C W SP : BitVec 32) (s : State) : Prop where
  esi : s.gpr .esi = W
  esp : s.gpr .esp = SP
  perm : Perm C W s

theorem Perm.of_eq {C W : BitVec 32} {s s' : State} (h : Perm C W s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    Perm C W s' := ⟨by rw [hrd, hwr]; exact h.c, by rw [hwr]; exact h.w⟩

/-- An environment, after code that keeps `esi`, `esp` and the permissions. -/
theorem Env.keep {C W SP : BitVec 32} {s s' : State} (h : Env C W SP s) (hbp : s'.gpr .esi = s.gpr .esi)
    (hsp : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : Env C W SP s' :=
  ⟨by rw [hbp, h.esi], by rw [hsp, h.esp], h.perm.of_eq hrd hwr⟩

namespace Lay

theorem cSub {C : Addr} {d n : Nat} (h : d + n ≤ 512) : Region.Sub ⟨C + BitVec.ofNat 64 d, n⟩ ⟨C, 512⟩ :=
  Offset.sub_base _ h

theorem wSub {W : Addr} {d n : Nat} (h : d + n ≤ 2576) : Region.Sub ⟨W + BitVec.ofNat 64 d, n⟩ ⟨W, 2576⟩ :=
  Offset.sub_base _ h

/-- Parts of `W` are disjoint. -/
theorem w_w {W : BitVec 32} {a n d k : Nat} (h : a + n ≤ d ∨ d + k ≤ a) (ha : a + n ≤ 2576) (hd : d + k ≤ 2576) :
    (⟨w64 W + BitVec.ofNat 64 a, n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 d, k⟩ :=
  Offset.disjoint _ h (by omega_using [ha]) (by omega_using [hd])

variable {C W SP : BitVec 32} (L : Lay C W SP)
include L

theorem c_w' {a n d k : Nat} (ha : a + n ≤ 512) (hd : d + k ≤ 2576) :
    (⟨w64 C + BitVec.ofNat 64 a, n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 d, k⟩ :=
  (L.c_w.sub_left (cSub ha)).sub_right (wSub hd)

theorem stk_w' {a n : Nat} (ha : a + n ≤ 2576) : (below SP 60).Disjoint ⟨w64 W + BitVec.ofNat 64 a, n⟩ :=
  L.stk_w.sub_right (wSub ha)

theorem stk_c' {a n : Nat} (ha : a + n ≤ 512) : (below SP 60).Disjoint ⟨w64 C + BitVec.ofNat 64 a, n⟩ :=
  L.stk_c.sub_right (cSub ha)

theorem aW {o : Nat} (ho : o < 2576) : w64 (W + BitVec.ofNat 32 o) = w64 W + BitVec.ofNat 64 o :=
  w64_add (by have := L.fw; omega_using [ho, this])

/-- `aW` for `setWidth`, as the callees' arguments state it. -/
theorem sW {o : Nat} (ho : o < 2576) : (W + BitVec.ofNat 32 o).setWidth 64 = w64 W + BitVec.ofNat 64 o :=
  L.aW ho

theorem nW {o : Nat} (ho : o < 2576) : (W + BitVec.ofNat 32 o).toNat = W.toNat + o :=
  toNat_add32 (by have := L.fw; omega_using [ho, this])

theorem aC {o : Nat} (ho : o < 512) : w64 (C + BitVec.ofNat 32 o) = w64 C + BitVec.ofNat 64 o :=
  w64_add (by have := L.fc; omega_using [ho, this])

theorem nC {o : Nat} (ho : o < 512) : (C + BitVec.ofNat 32 o).toNat = C.toNat + o :=
  toNat_add32 (by have := L.fc; omega_using [ho, this])

end Lay

namespace Perm

variable {C W : BitVec 32} {s : State} (P : Perm C W s)
include P

theorem wW {d n : Nat} (h : d + n ≤ 2576) : InRegions s.wr (w64 W + BitVec.ofNat 64 d) n :=
  in_off P.w h (by decide)

theorem wR {d n : Nat} (h : d + n ≤ 2576) : InRegions (s.rd ++ s.wr) (w64 W + BitVec.ofNat 64 d) n :=
  in_left (P.wW h)

theorem cC {d n : Nat} (h : d + n ≤ 512) : Covers [⟨w64 C + BitVec.ofNat 64 d, n⟩] (s.rd ++ s.wr) :=
  covers_off P.c h (by decide)

theorem wC {d n : Nat} (h : d + n ≤ 2576) : Covers [⟨w64 W + BitVec.ofNat 64 d, n⟩] s.wr :=
  covers_off P.w h (by decide)

end Perm

/-! ## Buffers -/

/-- A buffer of `n` bytes at `D` that the code may read, apart from `W` and
the stack below `SP`. -/
structure Buf (W SP : BitVec 32) (s : State) (D : BitVec 32) (n : Nat) : Prop where
  rd : Covers [⟨w64 D, n⟩] (s.rd ++ s.wr)
  wrap : D.toNat + n ≤ 2 ^ 32
  w : (⟨w64 D, n⟩ : Region).Disjoint ⟨w64 W, 2576⟩
  stk : (below SP 60).Disjoint ⟨w64 D, n⟩

namespace Buf

variable {W SP : BitVec 32} {s : State} {D : BitVec 32} {n : Nat} (h : Buf W SP s D n)
include h

theorem of_eq {s' : State} (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : Buf W SP s' D n :=
  { h with rd := by rw [hrd, hwr]; exact h.rd }

theorem lt : n < 2 ^ 64 := by have := h.wrap; omega_using [this]

omit h in
/-- The address of byte `k`. -/
theorem ptr {k : Nat} (hk : D.toNat + k < 2 ^ 32) : w64 (D + BitVec.ofNat 32 k) = w64 D + BitVec.ofNat 64 k :=
  w64_add hk

/-- The bytes from `k` on. -/
theorem drop {k : Nat} (hk : k ≤ n) (hw : D.toNat + k < 2 ^ 32) : Buf W SP s (D + BitVec.ofNat 32 k) (n - k) where
  rd := by rw [ptr hw]; exact covers_off h.rd (by omega_using [hk]) h.lt
  wrap := by rw [toNat_add32 hw]; have := h.wrap; omega_using [hk, this]
  w := by rw [ptr hw]; exact h.w.sub_left (Offset.sub_base _ (by omega_using [hk]))
  stk := by rw [ptr hw]; exact h.stk.sub_right (Offset.sub_base _ (by omega_using [hk]))

/-- The first `k` bytes. -/
theorem take {k : Nat} (hk : k ≤ n) : Buf W SP s D k where
  rd := fun a m ⟨r, hr, hc⟩ => by
    simp only [List.mem_singleton] at hr; subst hr
    exact h.rd a m ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc ⊢; omega_using [hk, hc]⟩
  wrap := by have := h.wrap; omega_using [hk, this]
  w := h.w.sub_left (Region.sub_prefix hk)
  stk := h.stk.sub_right (Region.sub_prefix hk)

end Buf

/-! ## The slots -/

/-- The public values the entry keeps in `W` that no piece changes: the key
context, the rounds, the data and its length. -/
structure Slots (W C : BitVec 32) (R : Nat) (D : BitVec 32) (n : Nat) (m : Mem) : Prop where
  ctx : slotv m W Impl.AesSiv.X86.ctxO = C
  rounds : slotv m W Impl.AesSiv.X86.roundsO = BitVec.ofNat 32 R
  data : slotv m W Impl.AesSiv.X86.dataO = D
  len : slotv m W Impl.AesSiv.X86.lenO = BitVec.ofNat 32 n

/-- The parts of `W` the pieces write: the blocks at `[0, 128)`, the CMAC
state and `dbl(D)` at `[144, 176)`, the descriptors' cursor and count at
`[184, 192)`, the variables of the pieces at `[200, 256)`, and from `256` on
(the working space of the functions called, and `D`). -/
abbrev wA (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 16, 112⟩
abbrev wB (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 144, 32⟩
abbrev wV (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 184, 8⟩
abbrev wS (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 200, 56⟩
abbrev wC (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 256, 2320⟩

end VG.Proof.AesSiv.X86

end

end

/-!
# AES-SIV on x86: the functions called

Untrusted: everything here is checked by Lean. The calls of
`vg_cmac_aes_update` are those of streaming AES-CMAC
(`Proof.CmacAes.Stream.X86.upd_call`), those of `vg_cmac_aes_finalize` from
any subkeys (`finr_call`), and those of `vg_aes_ctr32_to` those of AES-GCM
(`Proof.AesGcm.X86.ctr_call`), with `esi` moved to the working space around
them (`ctrCall_ok`). Their arguments are built from the environment: the key
context, a block of `W` as the state or the counter block, the data or
blocks of `W` as the data (`Src`), and the working space at `W + 256`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesSiv.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesSiv.X86
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt blocksAt ctr32 aesWith)
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Impl.AesGcm.X86 (imm)
open VG.Proof.AesGcm.X86 (w64 toNat_ofNat32 toNat_add32 w64_add covers_left covers_cons covers_nil CtrCall CtrPost
  GcmImpl gpr_setMem CT)
open VG.Proof.CmacAes.Stream.X86 (UArgsW UPost FArgsW)

theorem below_sub60 {SP : BitVec 32} {k : Nat} (hk : k ≤ 60) (hs : 60 ≤ SP.toNat) :
    Region.Sub (below SP k) (below SP 60) :=
  VG.X86.below_sub hk hs

/-- Where a state may be in `W`: below the working space of the functions
called, or above it (`D`). -/
abbrev StOk (y : Nat) : Prop := y + 16 ≤ 256 ∨ (2432 ≤ y ∧ y + 16 ≤ 2576)

theorem stOk_scr {W : BitVec 32} {y : Nat} (h : StOk y) :
    (⟨w64 W + BitVec.ofNat 64 y, 16⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 256, 2176⟩ := by
  rcases h with h | h
  · exact Lay.w_w (.inl h) (by omega_using [h]) (by decide)
  · exact Lay.w_w (.inr (by omega_using [h])) (by omega_using [h]) (by decide)

/-! ## Data for a call -/

/-- `k` bytes at `Q`, which the code may read, apart from the working space
of the functions called and the stack below `SP`. -/
structure Src (W SP : BitVec 32) (s : State) (Q : BitVec 32) (k : Nat) : Prop where
  rd : Covers [⟨w64 Q, k⟩] (s.rd ++ s.wr)
  wrap : Q.toNat + k ≤ 2 ^ 32
  qs : (⟨w64 Q, k⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 256, 2176⟩
  stk : (below SP 60).Disjoint ⟨w64 Q, k⟩

/-- Bytes of `W` below 256 as data. -/
theorem srcW {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (P : Perm C W s) {t k : Nat} (hk : t + k ≤ 256) :
    Src W SP s (W + BitVec.ofNat 32 t) k where
  rd := by rw [L.aW (o := t) (by omega_using [hk])]; exact covers_left (P.wC (by omega_using [hk]))
  wrap := by rw [L.nW (o := t) (by omega_using [hk])]; have := L.fw; omega_using [hk, this]
  qs := by rw [L.aW (o := t) (by omega_using [hk])]; exact Lay.w_w (.inl (by omega_using [hk])) (by omega_using [hk]) (by decide)
  stk := by rw [L.aW (o := t) (by omega_using [hk])]; exact L.stk_w' (by omega_using [hk])

/-- A buffer as data. -/
theorem srcBuf {W SP : BitVec 32} {s : State} {Q : BitVec 32} {k : Nat} (h : Buf W SP s Q k) : Src W SP s Q k :=
  ⟨h.rd, h.wrap, h.w.sub_right (Lay.wSub (by decide)), h.stk⟩

/-! ## `vg_cmac_aes_update` -/

/-- The arguments of `vg_cmac_aes_update`, once `esi` holds its working
space `W + 256`: `K1`'s schedule, the state at `W + y`, and `n` blocks at
`Q`. -/
theorem uargs {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (hsp : s.gpr .esp = SP) (P : Perm C W s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n)
    (esi : s.gpr .esi = W + BitVec.ofNat 32 256) :
    UArgsW .esi s C (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 256) R n where
  eax := eax
  ecx := ecx
  edx := edx
  ebx := ebx
  cnt := edi
  scr := esi
  rounds := hR
  esp := by rw [hsp]; exact L.sp
  hn := hn
  wc := by
    rw [L.sW (o := y) (by omega)]
    simpa using L.c_w' (a := 0) (n := 240) (d := y) (k := 16) (by decide) (by omega)
  ws := by rw [L.sW (o := 256) (by omega_using [])]; simpa using L.c_w' (a := 0) (n := 240) (d := 256) (k := 2176) (by decide) (by decide)
  dc := by rw [L.sW (o := y) (by omega)]; exact hqy
  ds := by rw [L.sW (o := 256) (by omega_using [])]; exact hq.qs
  cs := by rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using [])]; exact stOk_scr hy
  bW := by rw [hsp]; simpa using L.stk_c' (a := 0) (n := 240) (by decide)
  bD := by rw [hsp]; exact hq.stk
  bC := by rw [hsp, L.sW (o := y) (by omega)]; exact L.stk_w' (by omega)
  bS := by rw [hsp, L.sW (o := 256) (by omega_using [])]; exact L.stk_w' (by decide)
  fW := by have := L.fc; omega_using [this]
  fC := by rw [L.nW (o := y) (by omega)]; have := L.fw; omega
  fD := hq.wrap
  fS := by rw [L.nW (o := 256) (by omega_using [])]; have := L.fw; omega_using [this]
  reads := by
    refine covers_cons ?_ (covers_cons hq.rd covers_nil)
    simpa using P.cC (d := 0) (n := 240) (by decide)
  writes := by
    rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using [])]
    exact covers_cons (P.wC (by omega)) (covers_cons (P.wC (by decide)) covers_nil)

/-- `esi := W + 256`, which changes nothing else. -/
theorem addScr {C W SP : BitVec 32} {s s' : State} (E : Env C W SP s)
    (run : runBlock isa [.alu .add .esi (imm csOff)] s = some s') :
    s'.gpr .esi = W + BitVec.ofNat 32 256 ∧ (∀ r, r ≠ .esi → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e := run
  simp (disch := first | decide | omega) only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    imm, csOff, Option.bind_some, Option.some.injEq] at e
  subst e
  refine ⟨by cregs [E.esi], fun r hr => by cregs [gpr_setReg_of_ne _ _ (Ne.symm hr)], by cmems [], by cmems [],
    by cmems []⟩

/-- The state after `esi := W + 256`, as `vg_cmac_aes_update` takes it
(`uargs`). -/
theorem uargs_add {C W SP : BitVec 32} {s s' : State} (L : Lay C W SP) (E : Env C W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n)
    (run : runBlock isa [.alu .add .esi (imm csOff)] s = some s') :
    UArgsW .esi s' C (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 256) R n ∧ s'.gpr .esp = SP := by
  obtain ⟨si, g, m, rd, wr⟩ := addScr E run
  have hsp : s'.gpr .esp = SP := by rw [g _ (by decide), E.esp]
  refine ⟨uargs L hsp (E.perm.of_eq rd wr) hR hy ⟨?_, hq.wrap, hq.qs, hq.stk⟩ hqy hn (by rw [g _ (by decide), eax])
    (by rw [g _ (by decide), ecx]) (by rw [g _ (by decide), edx]) (by rw [g _ (by decide), ebx])
    (by rw [g _ (by decide), edi]) si, hsp⟩
  rw [rd, wr]; exact hq.rd

/-- `esi := W` after a call that kept `esi = W + 256`: the environment, the
registers the call kept and the memory it left. -/
theorem subScr {C W SP : BitVec 32} {s s₁ s₂ : State} (E : Env C W SP s)
    (g₁ : ∀ r, r ≠ .esi → s₁.gpr r = s.gpr r) (rd₁ : s₁.rd = s.rd) (wr₁ : s₁.wr = s.wr)
    (si₂ : s₂.gpr .esi = W + BitVec.ofNat 32 256) (saved : ∀ r ∈ calleeSaved, s₂.gpr r = s₁.gpr r)
    (rd₂ : s₂.rd = s₁.rd) (wr₂ : s₂.wr = s₁.wr) {Q : State → Prop}
    (k : ∀ s', s'.mem = s₂.mem → Env C W SP s' → s'.rd = s.rd → s'.wr = s.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) → Q s') :
    WP isa (.block [.alu .sub .esi (imm csOff)]) s₂ Q := by
  have hsp₂ : s₂.gpr .esp = SP := by rw [saved _ (by decide), g₁ _ (by decide), E.esp]
  refine WP.of_runBlock ⟨_, by crun [si₂], ?_⟩
  refine k _ (by cmems []) ⟨by cregs [si₂]; exact BitVec.add_sub_cancel _ _, by cregs [hsp₂],
    E.perm.of_eq (by cmems [rd₂, rd₁]) (by cmems [wr₂, wr₁])⟩ (by cmems [rd₂, rd₁]) (by cmems [wr₂, wr₁]) ?_
  intro r hr
  by_cases hs : r = .esi
  · subst hs; cregs [si₂, E.esi]; exact BitVec.add_sub_cancel _ _
  · cregs [gpr_setReg_of_ne _ _ (Ne.symm hs)]
    rw [saved _ hr, g₁ _ hs]

/-- A call of `vg_cmac_aes_update`, with its arguments (`uargs`): `esi`
moved to the working space around it. -/
theorem updCall_ok (v : Ctr32Impl) {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (E : Env C W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n) :
    WP isa (updCall v.callee v.suffix) s fun s' => Env C W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      Frame [⟨w64 W + BitVec.ofNat 64 y, 16⟩, ⟨w64 W + BitVec.ofNat 64 256, 2176⟩, below SP 60] s.mem s'.mem ∧
      bytesAt s'.mem (w64 W + BitVec.ofNat 64 y) 16 =
        Spec.Cmac.chain (Spec.Cmac.aesWith R (bytesAt s.mem (w64 C) (16 * (R + 1))))
          (bytesAt s.mem (w64 W + BitVec.ofNat 64 y) 16) (Spec.Cmac.blocksAt s.mem (w64 Q) 16 n) := by
  obtain ⟨s₁, run₁⟩ : ∃ s₁, runBlock isa [.alu .add .esi (imm csOff)] s = some s₁ := ⟨_, by crun []⟩
  obtain ⟨U, sp₁⟩ := uargs_add L E hR hy hq hqy hn eax ecx edx ebx edi run₁
  obtain ⟨si₁, g₁, m₁, rd₁, wr₁⟩ := addScr E run₁
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (Proof.CmacAes.Stream.X86.upd_call v U) fun s₂ h => ?_)
  refine subScr E g₁ rd₁ wr₁ (by rw [h.saved _ (by decide), si₁]) h.saved h.rd h.wr fun s' m' E' rd' wr' sv' =>
    ⟨E', rd', wr', sv', ?_, ?_⟩
  · have f := h.frame
    rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using []), sp₁, m₁] at f
    rw [m']; exact f
  · have o := h.out
    rw [L.sW (o := y) (by omega), m₁] at o
    rw [m']; exact o

/-- Calls of `vg_cmac_aes_update` with the same arguments are constant time. -/
theorem updCall_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14)
    {y : Nat} (hy : StOk y) {Q : BitVec 32} {n : Nat} (hn : 16 * n < 2 ^ 32) {I : State → Prop}
    (hI : ∀ s, I s → Env C W SP s ∧ Src W SP s Q (16 * n) ∧
      (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩ ∧ s.gpr .eax = C ∧
      s.gpr .ecx = BitVec.ofNat 32 R ∧ s.gpr .edx = W + BitVec.ofNat 32 y ∧ s.gpr .ebx = Q ∧
      s.gpr .edi = BitVec.ofNat 32 n) :
    CT I (updCall v.callee v.suffix) := by
  have call : ∀ s, I s → ∀ s', runBlock isa [.alu .add .esi (imm csOff)] s = some s' →
      UArgsW .esi s' C (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 256) R n ∧ s'.gpr .esp = SP := by
    intro s hs s' run
    obtain ⟨E, hq, hqy, eax, ecx, edx, ebx, edi⟩ := hI s hs
    exact uargs_add L E hR hy hq hqy hn eax ecx edx ebx edi run
  refine CT.seq (J := fun s' => ∃ s, I s ∧ runBlock isa [.alu .add .esi (imm csOff)] s = some s')
    (CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hI _ h₁).1.esi, (hI _ h₂).1.esi]) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [], s, hs, by crun []⟩) ?_
  refine CT.seq (J := fun s => s.gpr .esi = W + BitVec.ofNat 32 256)
    ((Proof.CmacAes.Stream.X86.upd_rel v (w := .esi) (E := SP) fun s₁ s₂ ⟨⟨a₁, h₁, r₁⟩, ⟨a₂, h₂, r₂⟩⟩ =>
      ⟨(call a₁ h₁ s₁ r₁).1, (call a₂ h₂ s₂ r₂).1, (call a₁ h₁ s₁ r₁).2, (call a₂ h₂ s₂ r₂).2⟩ :
        RelCT isa _ (.frame (.push [.esi, .edi, .ebx, .edx, .ecx, .eax])
          (.call ("vg_cmac_aes_update" ++ v.suffix) (Impl.CmacAes.X86.update v.callee)) (.pop .eax 6)) _).mono
      (fun _ _ h => h) fun _ _ _ => trivial)
    (fun s ⟨s₀, h₀, run⟩ => WP.mono (Proof.CmacAes.Stream.X86.upd_call v (call s₀ h₀ s run).1) fun s₁ g => by
      rw [g.saved .esi (by decide), (call s₀ h₀ s run).1.scr]) ?_
  exact CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [h₁, h₂]) (by taint_decide)

/-! ## `vg_cmac_aes_finalize` -/

/-- The arguments of `vg_cmac_aes_finalize`, once `esi` holds its working
space `W + 256`: the key context (`K1`'s schedule and its subkeys), the
state at `W + y`, and the last `l ≤ 16` bytes at `P`. -/
theorem fargs {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (hsp : s.gpr .esp = SP) (Pm : Perm C W s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {P : BitVec 32} {l : Nat} (hl : l ≤ 16)
    (hp : Src W SP s P l) (hpy : (⟨w64 P, l⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = P) (edi : s.gpr .edi = BitVec.ofNat 32 l)
    (esi : s.gpr .esi = W + BitVec.ofNat 32 256) :
    FArgsW .esi s C (W + BitVec.ofNat 32 y) P (W + BitVec.ofNat 32 256) l R where
  eax := eax
  ecx := ecx
  edx := edx
  ebx := ebx
  cnt := edi
  scr := esi
  rounds := hR
  len := hl
  esp := by rw [hsp]; exact L.sp
  kst := by
    rw [L.sW (o := y) (by omega)]
    simpa using L.c_w' (a := 0) (n := 272) (d := y) (k := 16) (by decide) (by omega)
  ks := by rw [L.sW (o := 256) (by omega_using [])]; simpa using L.c_w' (a := 0) (n := 272) (d := 256) (k := 2176) (by decide) (by decide)
  pst := by rw [L.sW (o := y) (by omega)]; exact hpy
  ps := by rw [L.sW (o := 256) (by omega_using [])]; exact hp.qs
  sts := by rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using [])]; exact stOk_scr hy
  bK := by rw [hsp]; simpa using L.stk_c' (a := 0) (n := 272) (by decide)
  bP := by rw [hsp]; exact hp.stk
  bSt := by rw [hsp, L.sW (o := y) (by omega)]; exact L.stk_w' (by omega)
  bS := by rw [hsp, L.sW (o := 256) (by omega_using [])]; exact L.stk_w' (by decide)
  fK := by have := L.fc; omega_using [this]
  fSt := by rw [L.nW (o := y) (by omega)]; have := L.fw; omega
  fP := hp.wrap
  fS := by rw [L.nW (o := 256) (by omega_using [])]; have := L.fw; omega_using [this]
  reads := by
    refine covers_cons ?_ (covers_cons hp.rd covers_nil)
    simpa using Pm.cC (d := 0) (n := 272) (by decide)
  writes := by
    rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using [])]
    exact covers_cons (Pm.wC (by omega)) (covers_cons (Pm.wC (by decide)) covers_nil)

/-- The state after `esi := W + 256`, as `vg_cmac_aes_finalize` takes it
(`fargs`). -/
theorem fargs_add {C W SP : BitVec 32} {s s' : State} (L : Lay C W SP) (E : Env C W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {P : BitVec 32} {l : Nat} (hl : l ≤ 16)
    (hp : Src W SP s P l) (hpy : (⟨w64 P, l⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = P) (edi : s.gpr .edi = BitVec.ofNat 32 l)
    (run : runBlock isa [.alu .add .esi (imm csOff)] s = some s') :
    FArgsW .esi s' C (W + BitVec.ofNat 32 y) P (W + BitVec.ofNat 32 256) l R ∧ s'.gpr .esp = SP := by
  obtain ⟨si, g, m, rd, wr⟩ := addScr E run
  have hsp : s'.gpr .esp = SP := by rw [g _ (by decide), E.esp]
  refine ⟨fargs L hsp (E.perm.of_eq rd wr) hR hy hl ⟨?_, hp.wrap, hp.qs, hp.stk⟩ hpy (by rw [g _ (by decide), eax])
    (by rw [g _ (by decide), ecx]) (by rw [g _ (by decide), edx]) (by rw [g _ (by decide), ebx])
    (by rw [g _ (by decide), edi]) si, hsp⟩
  rw [rd, wr]; exact hp.rd

/-- A call of `vg_cmac_aes_finalize`, with its arguments (`fargs`): the state
becomes `CIPH_K1(C ⊕ Mₙ)` for the last block `Mₙ` made with the context's
subkeys. -/
theorem finCall_ok (v : Ctr32Impl) {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (E : Env C W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : StOk y) {P : BitVec 32} {l : Nat} (hl : l ≤ 16)
    (hp : Src W SP s P l) (hpy : (⟨w64 P, l⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (eax : s.gpr .eax = C) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = P) (edi : s.gpr .edi = BitVec.ofNat 32 l) :
    WP isa (finCall v.callee v.suffix) s fun s' => Env C W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      Frame [⟨w64 W + BitVec.ofNat 64 y, 16⟩, ⟨w64 W + BitVec.ofNat 64 256, 2176⟩, below SP 60] s.mem s'.mem ∧
      bytesAt s'.mem (w64 W + BitVec.ofNat 64 y) 16 =
        Spec.Cmac.aesWith R (bytesAt s.mem (w64 C) (16 * (R + 1)))
          (Spec.Cmac.xor (Spec.Cmac.lastBlock 16 (bytesAt s.mem (w64 C + BitVec.ofNat 64 240) 16)
              (bytesAt s.mem (w64 C + BitVec.ofNat 64 256) 16) (bytesAt s.mem (w64 P) l))
            (bytesAt s.mem (w64 W + BitVec.ofNat 64 y) 16)) := by
  obtain ⟨s₁, run₁⟩ : ∃ s₁, runBlock isa [.alu .add .esi (imm csOff)] s = some s₁ := ⟨_, by crun []⟩
  obtain ⟨U, sp₁⟩ := fargs_add L E hR hy hl hp hpy eax ecx edx ebx edi run₁
  obtain ⟨si₁, g₁, m₁, rd₁, wr₁⟩ := addScr E run₁
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (finr_call v U) fun s₂ h => ?_)
  refine subScr E g₁ rd₁ wr₁ (by rw [h.saved _ (by decide), si₁]) h.saved h.rd h.wr fun s' m' E' rd' wr' sv' =>
    ⟨E', rd', wr', sv', ?_, ?_⟩
  · have f := h.frame
    rw [L.sW (o := y) (by omega), L.sW (o := 256) (by omega_using []), sp₁, m₁] at f
    rw [m']; exact f
  · have o := h.out
    rw [L.sW (o := y) (by omega), m₁] at o
    rw [m']; exact o

/-- Calls of `vg_cmac_aes_finalize` with the same arguments are constant time. -/
theorem finCall_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14)
    {y : Nat} (hy : StOk y) {P : BitVec 32} {l : Nat} (hl : l ≤ 16) {I : State → Prop}
    (hI : ∀ s, I s → Env C W SP s ∧ Src W SP s P l ∧
      (⟨w64 P, l⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩ ∧ s.gpr .eax = C ∧
      s.gpr .ecx = BitVec.ofNat 32 R ∧ s.gpr .edx = W + BitVec.ofNat 32 y ∧ s.gpr .ebx = P ∧
      s.gpr .edi = BitVec.ofNat 32 l) :
    CT I (finCall v.callee v.suffix) := by
  have call : ∀ s, I s → ∀ s', runBlock isa [.alu .add .esi (imm csOff)] s = some s' →
      FArgsW .esi s' C (W + BitVec.ofNat 32 y) P (W + BitVec.ofNat 32 256) l R ∧ s'.gpr .esp = SP := by
    intro s hs s' run
    obtain ⟨E, hp, hpy, eax, ecx, edx, ebx, edi⟩ := hI s hs
    exact fargs_add L E hR hy hl hp hpy eax ecx edx ebx edi run
  refine CT.seq (J := fun s' => ∃ s, I s ∧ runBlock isa [.alu .add .esi (imm csOff)] s = some s')
    (CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hI _ h₁).1.esi, (hI _ h₂).1.esi]) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [], s, hs, by crun []⟩) ?_
  refine CT.seq (J := fun s => s.gpr .esi = W + BitVec.ofNat 32 256)
    ((Proof.CmacAes.Stream.X86.fin_rel v (w := .esi) (E := SP) fun s₁ s₂ ⟨⟨a₁, h₁, r₁⟩, ⟨a₂, h₂, r₂⟩⟩ =>
      ⟨(call a₁ h₁ s₁ r₁).1, (call a₂ h₂ s₂ r₂).1, (call a₁ h₁ s₁ r₁).2, (call a₂ h₂ s₂ r₂).2⟩ :
        RelCT isa _ (.frame (.push [.esi, .edi, .ebx, .edx, .ecx, .eax])
          (.call ("vg_cmac_aes_finalize" ++ v.suffix) (Impl.CmacAes.X86.finalize v.callee)) (.pop .eax 6)) _).mono
      (fun _ _ h => h) fun _ _ _ => trivial)
    (fun s ⟨s₀, h₀, run⟩ => WP.mono (finr_call v (call s₀ h₀ s run).1) fun s₁ g => by
      rw [g.saved .esi (by decide), (call s₀ h₀ s run).1.scr]) ?_
  exact CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [h₁, h₂]) (by taint_decide)

/-! ## `vg_aes_ctr32_to`, in place -/

/-- The frame and call of `vg_aes_ctr32_to`: AES-GCM's, beside any
`vg_ghash`. -/
theorem ctrFrame_ok (v : Ctr32Impl) {s : State} {K C D S : BitVec 32} {R n : Nat} (h : CtrCall 2048 s K C D S R n) :
    WP isa (.frame (.push [.ebx, .esi, .edi, .ebx, .edx, .ecx, .eax]) (.call v.callee.name v.callee.code)
      (.pop .eax 7)) s
      (CtrPost 2048 s K C D S R n) :=
  Proof.AesGcm.X86.ctrOnly_call2048 v h

/-- `k` bytes at `D` that `vg_aes_ctr32_to` may write: apart from the key
context, the counter block at `W + c`, the working space of the functions
called and the stack below `SP`. -/
structure Dst (C W SP : BitVec 32) (s : State) (D : BitVec 32) (k c : Nat) : Prop where
  wr : Covers [⟨w64 D, k⟩] s.wr
  wrap : D.toNat + k ≤ 2 ^ 32
  dk : (⟨w64 C, 512⟩ : Region).Disjoint ⟨w64 D, k⟩
  dc : (⟨w64 D, k⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 c, 16⟩
  ds : (⟨w64 D, k⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 256, 2048⟩
  stk : (below SP 60).Disjoint ⟨w64 D, k⟩

theorem Dst.of_eq {C W SP : BitVec 32} {s s' : State} {D : BitVec 32} {k c : Nat} (h : Dst C W SP s D k c)
    (hwr : s'.wr = s.wr) : Dst C W SP s' D k c :=
  { h with wr := by rw [hwr]; exact h.wr }

/-- A block of `W` below 256 as `vg_aes_ctr32_to`'s data. -/
theorem dstW {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (P : Perm C W s) {c q : Nat} (hc : c + 16 ≤ 256)
    (hq : q + 16 ≤ 256) (hqc : q + 16 ≤ c ∨ c + 16 ≤ q) : Dst C W SP s (W + BitVec.ofNat 32 q) 16 c where
  wr := by rw [L.aW (o := q) (by omega_using [hq])]; exact P.wC (by omega_using [hq])
  wrap := by rw [L.nW (o := q) (by omega_using [hq])]; have := L.fw; omega_using [hq, this]
  dk := by rw [L.aW (o := q) (by omega_using [hq])]; exact L.c_w.sub_right (Lay.wSub (by omega_using [hq]))
  dc := by rw [L.aW (o := q) (by omega_using [hq])]; exact Lay.w_w hqc (by omega_using [hq]) (by omega_using [hc])
  ds := by rw [L.aW (o := q) (by omega_using [hq])]; exact Lay.w_w (.inl (by omega_using [hq])) (by omega_using [hq]) (by decide)
  stk := by rw [L.aW (o := q) (by omega_using [hq])]; exact L.stk_w' (by omega_using [hq])

/-- The arguments of `vg_aes_ctr32_to`: `K2`'s schedule at `C + 272`, the
counter block at `W + c`, `n` blocks at `D`, and the working space at
`W + 256` (where `esi` is moved). -/
theorem cargs {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (P : Perm C W s) (esp : s.gpr .esp = SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {c : Nat} (hc : c + 16 ≤ 256) {D : BitVec 32} {n : Nat}
    (hD : Dst C W SP s D (16 * n) c) (eax : s.gpr .eax = C + BitVec.ofNat 32 272)
    (ecx : s.gpr .ecx = BitVec.ofNat 32 R) (edx : s.gpr .edx = W + BitVec.ofNat 32 c)
    (ebx : s.gpr .ebx = D) (edi : s.gpr .edi = BitVec.ofNat 32 n)
    (esi : s.gpr .esi = W + BitVec.ofNat 32 256) :
    CtrCall 2048 s (C + BitVec.ofNat 32 272) (W + BitVec.ofNat 32 c) D (W + BitVec.ofNat 32 256) R n := by
  have hsp := L.sp
  have b32 : Region.Sub (below SP 32) (below SP 60) := below_sub60 (by decide) hsp
  refine ⟨eax, ecx, edx, ebx, edi, esi, hR, by rw [esp]; omega_using [hsp], ?_, ?_, ?_, ?_, ?_, hD.ds.sub_right ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hD.wrap, ?_, ?_, ?_⟩
  · rw [L.aC (o := 272) (by omega_using []), L.aW (o := c) (by omega_using [hc])]; exact L.c_w' (by decide) (by omega_using [hc])
  · rw [L.aC (o := 272) (by omega_using [])]; exact hD.dk.sub_left (Lay.cSub (by decide))
  · rw [L.aC (o := 272) (by omega_using []), L.aW (o := 256) (by omega_using [])]; exact L.c_w' (by decide) (by decide)
  · rw [L.aW (o := c) (by omega_using [hc])]; exact hD.dc.symm
  · rw [L.aW (o := c) (by omega_using [hc]), L.aW (o := 256) (by omega_using [])]
    exact Lay.w_w (.inl (by omega_using [hc])) (by omega_using [hc]) (by decide)
  · rw [L.aW (o := 256) (by omega_using [])]; exact fun _ h => h
  · rw [esp, L.aC (o := 272) (by omega_using [])]; exact (L.stk_c' (by decide)).sub_left b32
  · rw [esp, L.aW (o := c) (by omega_using [hc])]; exact (L.stk_w' (by omega_using [hc])).sub_left b32
  · rw [esp]; exact hD.stk.sub_left b32
  · rw [esp, L.aW (o := 256) (by omega_using [])]; exact (L.stk_w' (by decide)).sub_left b32
  · rw [L.nC (o := 272) (by omega_using [])]; have := L.fc; omega_using [this]
  · rw [L.nW (o := c) (by omega_using [hc])]; have := L.fw; omega_using [hc, this]
  · rw [L.nW (o := 256) (by omega_using [])]; have := L.fw; omega_using [this]
  · rw [L.aC (o := 272) (by omega_using [])]; exact P.cC (by decide)
  · rw [L.aW (o := c) (by omega_using [hc]), L.aW (o := 256) (by omega_using [])]
    exact covers_cons (P.wC (by omega_using [hc])) (covers_cons hD.wr (covers_cons (P.wC (by decide)) covers_nil))

/-- A call of `vg_aes_ctr32_to` on `n` blocks at `D`, from the counter block at
`W + c`, under `K2`. -/
theorem ctrCall_ok (v : Ctr32Impl) {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (E : Env C W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {c : Nat} (hc : c + 16 ≤ 256) {D : BitVec 32} {n : Nat}
    (hD : Dst C W SP s D (16 * n) c) (eax : s.gpr .eax = C + BitVec.ofNat 32 272)
    (ecx : s.gpr .ecx = BitVec.ofNat 32 R) (edx : s.gpr .edx = W + BitVec.ofNat 32 c)
    (ebx : s.gpr .ebx = D) (edi : s.gpr .edi = BitVec.ofNat 32 n) :
    WP isa (ctrCall v.callee) s fun s' => Env C W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∈ [Reg.ebx, .edi], s'.gpr r = s.gpr r) ∧
      Frame [⟨w64 W + BitVec.ofNat 64 c, 16⟩, ⟨w64 D, 16 * n⟩,
        ⟨w64 W + BitVec.ofNat 64 256, 2048⟩, below SP 60] s.mem s'.mem ∧
      blocksAt s'.mem (w64 D) n =
        ctr32 (aesWith R (bytesAt s.mem (w64 C + BitVec.ofNat 64 272) (16 * (R + 1))))
          (blockAt s.mem (w64 W + BitVec.ofNat 64 c)) (blocksAt s.mem (w64 D) n) ∧
      blockAt s'.mem (w64 W + BitVec.ofNat 64 c) =
        Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem (w64 W + BitVec.ofNat 64 c)) := by
  have hsp := L.sp
  have b32 : Region.Sub (below SP 32) (below SP 60) := below_sub60 (by decide) hsp
  -- `esi := W + 256`.
  refine WP.seq (WP.of_runBlock ⟨_, by crun [], ?_⟩)
  -- The call.
  have e256 : s.gpr .esi + BitVec.ofNat 32 256 = W + BitVec.ofNat 32 256 := by rw [E.esi]
  refine WP.seq (WP.mono (ctrFrame_ok v (cargs L (E.perm.of_eq (by cmems []) (by cmems [])) (by cregs [E.esp]) hR hc
    (hD.of_eq (by cmems [])) (by cregs [eax]) (by cregs [ecx]) (by cregs [edx]) (by cregs [ebx]) (by cregs [edi])
    (by cregs [e256]))) fun s₂ P => ?_)
  -- `esi := W`.
  have hbp₂ : s₂.gpr .esi = W + BitVec.ofNat 32 256 := by
    rw [P.saved _ (by decide)]; cregs [E.esi]
  have hsp₂ : s₂.gpr .esp = SP := by rw [P.saved _ (by decide)]; cregs [E.esp]
  refine WP.of_runBlock ⟨_, by crun [hbp₂], ?_⟩
  refine ⟨⟨by cregs [hbp₂]; exact BitVec.add_sub_cancel _ _, by cregs [hsp₂],
    E.perm.of_eq (by cmems [P.rd]) (by cmems [P.wr])⟩, by cmems [P.rd], by cmems [P.wr], ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (cregs []; rw [P.saved _ (by decide)]; cregs [])
  · have f := P.frame
    rw [L.aW (o := c) (by omega_using [hc]), L.aW (o := 256) (by omega_using [])] at f
    cmems []
    refine f.sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · refine ⟨below SP 60, by simp, ?_⟩
      simpa [gpr_setReg_of_ne, E.esp] using b32
  · have o := P.out
    rw [L.aW (o := c) (by omega_using [hc]), L.aC (o := 272) (by omega_using [])] at o
    cmems []
    exact o
  · have o := P.ctr
    rw [L.aW (o := c) (by omega_using [hc])] at o
    cmems []
    exact o

/-- Calls of `vg_aes_ctr32_to` in place with the same arguments are constant time. -/
theorem ctrCall_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14)
    {c : Nat} (hc : c + 16 ≤ 256) {D : BitVec 32} {n : Nat} {I : State → Prop}
    (hI : ∀ s, I s → Env C W SP s ∧ Dst C W SP s D (16 * n) c ∧ s.gpr .eax = C + BitVec.ofNat 32 272 ∧
      s.gpr .ecx = BitVec.ofNat 32 R ∧ s.gpr .edx = W + BitVec.ofNat 32 c ∧ s.gpr .ebx = D ∧
      s.gpr .edi = BitVec.ofNat 32 n) :
    CT I (ctrCall v.callee) := by
  -- The state after `esi := W + 256`, as `CtrCall` needs it.
  have call : ∀ s, I s → ∀ s', runBlock isa [.alu .add .esi (imm csOff)] s = some s' →
      CtrCall 2048 s' (C + BitVec.ofNat 32 272) (W + BitVec.ofNat 32 c) D (W + BitVec.ofNat 32 256) R n ∧
        s'.gpr .esp = SP := by
    intro s hs s' run
    obtain ⟨E, hD, eax, ecx, edx, ebx, edi⟩ := hI s hs
    have e := run
    simp (disch := first | decide | omega) only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      imm, csOff, Option.bind_some, Option.some.injEq] at e
    subst e
    have e256 : s.gpr .esi + BitVec.ofNat 32 256 = W + BitVec.ofNat 32 256 := by rw [E.esi]
    exact ⟨cargs L (E.perm.of_eq (by cmems []) (by cmems [])) (by cregs [E.esp]) hR hc (hD.of_eq (by cmems []))
      (by cregs [eax]) (by cregs [ecx]) (by cregs [edx]) (by cregs [ebx]) (by cregs [edi]) (by cregs [e256]),
      by cregs [E.esp]⟩
  refine CT.seq (J := fun s' => ∃ s, I s ∧ runBlock isa [.alu .add .esi (imm csOff)] s = some s')
    (CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hI _ h₁).1.esi, (hI _ h₂).1.esi]) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [], s, hs, by crun []⟩) ?_
  refine CT.seq (J := fun s => s.gpr .esi = W + BitVec.ofNat 32 256)
    ((Proof.AesGcm.X86.ctrOnly_ct2048 v (E := SP) fun s ⟨s₀, h₀, run⟩ => call s₀ h₀ s run :
      CT _ (.frame (.push [.ebx, .esi, .edi, .ebx, .edx, .ecx, .eax]) (.call v.callee.name v.callee.code)
        (.pop .eax 7))))
    (fun s ⟨s₀, h₀, run⟩ => WP.mono (ctrFrame_ok v (call s₀ h₀ s run).1) fun s₁ g => by
      rw [g.saved .esi (by decide), (call s₀ h₀ s run).1.esi]) ?_
  exact CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [h₁, h₂]) (by taint_decide)

end VG.Proof.AesSiv.X86
