module

public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.Rsa.X86_64.PrivPCT
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.SignCorrect
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Bignum.X86_64.PubVerified
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.CallSp
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Rsa.PreWords
import VerifiedGarbage.Proof.Rsa.PrivCheck
import VerifiedGarbage.Proof.Rsa.X86_64.PrivCT
import VerifiedGarbage.Proof.Rsa.X86_64.PrivCorrect
import VerifiedGarbage.Proof.Rsa.X86_64.PrivImpl
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.RecoverCT
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.VerifyCT
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
meta import VerifiedGarbage.Proof.Framework.X86_64.CallSp
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Rsa.PreWords
meta import VerifiedGarbage.Proof.Rsa.X86_64.PrivCT
meta import VerifiedGarbage.Proof.Rsa.X86_64.PrivCorrect
meta import VerifiedGarbage.Proof.Rsa.X86_64.PrivPCT
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.RecoverCT
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.SignCorrect
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.VerifyCT

/-!
# `vg_rsa_pkcs1_sign` on x86-64: constant time

As for `vg_rsa_pkcs1_recover` (`RecoverCT.lean`): each point of the code is
described, in each run, by what correctness says of it from that run's entry
state, which agrees with an anchor on the public data (`At`). The blocks are
checked by the taint analysis from the registers this fixes, the branch on
`encode`'s result is fixed by it too (whether the encoding succeeds depends
on the hash function, the length of the hash value and `k` alone), and the
call is constant time for `vg_rsa_private_checked`'s contract, whose public
data (its registers and stack arguments, `n` and `e`) it fixes. The zeros to
`out` and to `EM` take their address and length from the frame's slots:
their loads are pieces of their own, and the loops after them are checked
from the registers correctness fixes.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.X86_64.Sgn

open VG VG.X86_64 VG.Impl.RsaPkcs1Sig.X86_64 VG.Impl.RsaPkcs1Sig.X86_64.Sign
open VG.Impl.RsaPkcs1Sig.X86_64.Verify (sp lea test0)
open VG.Impl.RsaPkcs1Sig.X86_64.Recover (zeroOut)
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.RsaPkcs1Sig.X86_64
open VG.Proof.Rsa.X86_64 (CrtImpl chkContract)
open VG.Proof.RsaPkcs1Sig.X86_64.Ver (test0_ok entry_regs regs_eq)

/-! ## The taint checks -/

theorem wipeLoop_taint {Φ : State → State → Prop} (h : Pins Φ [.r10, .r11]) :
    RelCT isa (Two Φ)
      (.loop (.block [.store8 { base := .r10 } .rdx, .alu .add .r10 (.imm 1), .alu .sub .r11 (.imm 1)]) .ne)
      fun _ _ => True := two_taint [.r10, .r11] h (by taint_decide)

/-! ## Entry states and the anchor -/

/-- An entry state `s` of a run, which agrees with `a` on the public data,
and is related to it by `X` (`vg_rsa_pkcs1_sign_precomputed`'s further
public data, `SignPCT.lean`). -/
def Sib (X : State → State → Prop) (a s : State) : Prop := (PreS s ∧ sigContract.pub a s) ∧ X a s

theorem pub_refl (s : State) : sigContract.pub s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

variable {X : State → State → Prop}

theorem Sib.gpr {a s : State} (h : Sib X a s) {r : Reg} (hr : r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]) :
    s.gpr r = a.gpr r := (h.1.2.1 r hr).symm

theorem Sib.h {a s : State} (h : Sib X a s) : (stackArg s 0).setWidth 32 = (stackArg a 0).setWidth 32 :=
  h.1.2.2.1.symm

theorem Sib.arg {a s : State} (h : Sib X a s) {i : Nat} (hi : 1 ≤ i) (hi' : i < 15) : stackArg s i = stackArg a i := by
  have := (List.map_inj_left.mp h.1.2.2.2.1) (i - 1) (List.mem_range.mpr (by omega_using [hi']))
  simp only [show i - 1 + 1 = i by omega_using [hi]] at this
  exact this.symm

theorem Sib.n {a s : State} (h : Sib X a s) :
    Spec.Rsa.bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .rdx) (a.gpr .rcx).toNat :=
  h.1.2.2.2.2.1.symm

theorem Sib.e {a s : State} (h : Sib X a s) :
    Spec.Rsa.bytesAt s.mem (s.gpr .r8) (s.gpr .r9).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .r8) (a.gpr .r9).toNat :=
  h.1.2.2.2.2.2.symm

theorem Sib.fb {a s : State} (h : Sib X a s) : fb s = fb a := by
  show s.gpr .rsp - _ = a.gpr .rsp - _
  rw [h.gpr (r := .rsp) (by decide)]

def At (X J : State → State → Prop) (a t : State) : Prop := ∃ s, Sib X a s ∧ J s t

theorem pin {J : State → State → Prop} {r : Reg} (f : State → BitVec 64) (hf : ∀ s t, J s t → t.gpr r = f s)
    (hs : ∀ a s, Sib X a s → f s = f a) {a t₁ t₂ : State} (h₁ : At X J a t₁) (h₂ : At X J a t₂) :
    t₁.gpr r = t₂.gpr r := by
  obtain ⟨s₁, S₁, j₁⟩ := h₁
  obtain ⟨s₂, S₂, j₂⟩ := h₂
  rw [hf _ _ j₁, hf _ _ j₂, hs _ _ S₁, hs _ _ S₂]

theorem pinEval {J : State → State → Prop} {c : Cond} (f : State → Option Bool)
    (hf : ∀ s t, J s t → isa.eval c t = f s) (hs : ∀ a s, Sib X a s → f s = f a) :
    ∀ a t₁ t₂, At X J a t₁ → At X J a t₂ → isa.eval c t₁ = isa.eval c t₂ := by
  rintro a t₁ t₂ ⟨s₁, S₁, j₁⟩ ⟨s₂, S₂, j₂⟩
  rw [hf _ _ j₁, hf _ _ j₂, hs _ _ S₁, hs _ _ S₂]

theorem pins_rsp {J : State → State → Prop} (hJ : ∀ s t, PreS s → J s t → t.gpr .rsp = fb s) :
    Pins (At X J) [.rsp] :=
  fun _ _ _ ⟨_, S₁, j₁⟩ ⟨_, S₂, j₂⟩ r hr => by
    rw [List.mem_singleton.mp hr, hJ _ _ S₁.1.1 j₁, hJ _ _ S₂.1.1 j₂, S₁.fb, S₂.fb]

theorem at_and {J : State → State → Prop} {P : State → Prop} {a t : State} (h : At X J a t ∧ P t) :
    At X (fun s t => J s t ∧ P t) a t :=
  let ⟨⟨s, S, j⟩, p⟩ := h; ⟨s, S, j, p⟩

theorem two_and {J : State → State → Prop} {P : State → Prop} {c : Prog isa} {Q : State → State → Prop}
    (h : RelCT isa (Two (At X fun s t => J s t ∧ P t)) c Q) :
    RelCT isa (Two fun a t => At X J a t ∧ P t) c Q :=
  h.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, at_and h₁, at_and h₂⟩) fun _ _ h => h

/-! ## The points of the code -/

def JA (s t : State) : Prop := t = allocState frameBytes s

def J1 (s t : State) : Prop :=
  Env s t ∧ t.gpr .r8 = off (fb s) oEM ∧ t.gpr .rcx = s.gpr .rcx ∧
    t.gpr .rdx = ((stackArg s 0).setWidth 32).setWidth 64 ∧ t.gpr .rsi = stackArg s 1 ∧ t.gpr .r9 = stackArg s 2

/-- The encoding of the hash value, as the entry state gives it. -/
def encOut (s : State) : Option (List Byte) :=
  encodeId ((stackArg s 0).setWidth 32) (Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat)
    (s.gpr .rcx).toNat

/-- Whether the encoding succeeds depends on the hash value's length alone. -/
theorem encodeId_isSome {x : BitVec 32} {H H' : List Byte} {k : Nat} (h : H.length = H'.length) :
    (encodeId x H k).isSome = (encodeId x H' k).isSome := by
  unfold encodeId
  split
  · simp only [Spec.RsaPkcs1Sig.encode, Spec.RsaPkcs1Sig.digestInfo, List.length_append, h]
    split <;> rfl
  · rfl

theorem encOut_sib {a s : State} (S : Sib X a s) : (encOut s).isSome = (encOut a).isSome := by
  unfold encOut
  rw [S.h, S.gpr (r := .rcx) (by decide)]
  exact encodeId_isSome (by rw [bytesAt_length, bytesAt_length, S.arg (by decide) (by decide)])

def J2 (s t : State) : Prop := ∃ t₁, J1 s t₁ ∧ Keep clob t₁ t ∧ EOut t₁ t (encOut s)

def J3 (s t : State) : Prop := ∃ t₂, J2 s t₂ ∧ SameF t₂ t ∧ t.zf = some !(encOut s).isSome

theorem J3_env {s t : State} (hp : PreS s) (h : J3 s t) : Env s t := by
  obtain ⟨t₂, ⟨t₁, ⟨he₁, h8₁, -⟩, hK, hout⟩, hs, -⟩ := h
  have hk2 := hp.k2
  have he₂ : Env s t₂ := by
    cases ho : encOut s with
    | none =>
      rw [ho] at hout
      exact he₁.regs (by rw [hK.gpr (by decide)]) hout.2 hK.2.1 hK.2.2
    | some em =>
      rw [ho] at hout
      have hl : em.length = (s.gpr .rcx).toNat := encodeId_length ho
      exact Env.of he₁ hp (hK.gpr (by decide)) hK.2.1 hK.2.2 (hout.2 ▸ frame_writeBytes _ _ _)
        fun r hr => .inl ⟨oEM, (s.gpr .rcx).toNat, by rw [List.mem_singleton.mp hr, h8₁, hl],
          .inr (Nat.le_refl _), by unfold oEM frameBytes; omega_using [hk2]⟩
  exact he₂.regs (by rw [hs.1]) hs.2.1 hs.2.2.1 hs.2.2.2

theorem J3_rsp {s t : State} (h : J3 s t) : t.gpr .rsp = fb s := by
  obtain ⟨t₂, ⟨t₁, ⟨he₁, -⟩, hK, -⟩, hs, -⟩ := h
  rw [hs.1, hK.gpr (by decide), he₁.rsp]

def J6 (s t : State) : Prop :=
  t.gpr .r11 = BitVec.ofNat 64 (s.gpr .rcx).toNat ∧ t.gpr .r10 = off (fb s) oEM

/-! ## The call -/

theorem entryBytes {s t : State} (he : EnvC s t) (rd wr : List Region) {p : Addr} {len : Nat}
    (hk : (stkR s).Disjoint ⟨p, len⟩) (ho : (outR s).Disjoint ⟨p, len⟩) (hs : (scrR s).Disjoint ⟨p, len⟩)
    (hl : len ≤ 2 ^ 64) :
    Spec.Rsa.bytesAt (t.callEntry.withRegions rd wr).mem p len = Spec.Rsa.bytesAt s.mem p len := by
  rw [State.withRegions_mem]
  exact bytes_of_frame (frame_call he.mem (callEntry_frame he.rsp) fun r hr => by
    rw [List.mem_singleton.mp hr, below_kb]; exact .inl (Region.sub_prefix (by decide))) hk ho hs hl

theorem callArg_sib {a s : State} (S : Sib X a s) {i : Nat} (hi : i < 14) : callArg s i = callArg a i := by
  match i, hi with
  | 0, _ => show off (fb s) oEM = off (fb a) oEM; rw [S.fb]
  | 1, _ => exact S.gpr (by decide)
  | j + 2, hj => exact S.arg (by omega_using []) (by omega_using [hj])

/-- What `vg_rsa_private_checked`'s contract makes public, of a call that
reads `rds`. -/
theorem privView_of {a s t : State} {rds : List Region} (S : Sib X a s) (he : EnvC s t)
    (hw : ∀ i < 14, word t.mem (fb s) (8 * i) = callArg s i)
    (hdi : t.gpr .rdi = s.gpr .rdi) (hsi : t.gpr .rsi = s.gpr .rsi) (hdx : t.gpr .rdx = s.gpr .rdx)
    (hcx : t.gpr .rcx = s.gpr .rcx) (h8 : t.gpr .r8 = s.gpr .r8) (h9 : t.gpr .r9 = s.gpr .r9) :
    [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp].map (t.callEntry.withRegions rds (privWr s)).gpr =
      [a.gpr .rdi, a.gpr .rsi, a.gpr .rdx, a.gpr .rcx, a.gpr .r8, a.gpr .r9, fb a - 8] ∧
    (List.range 14).map (stackArg (t.callEntry.withRegions rds (privWr s))) =
      (List.range 14).map (callArg a) ∧
    Spec.Rsa.bytesAt (t.callEntry.withRegions rds (privWr s)).mem
      ((t.callEntry.withRegions rds (privWr s)).gpr .rdx)
      ((t.callEntry.withRegions rds (privWr s)).gpr .rcx).toNat =
      Spec.Rsa.bytesAt a.mem (a.gpr .rdx) (a.gpr .rcx).toNat ∧
    Spec.Rsa.bytesAt (t.callEntry.withRegions rds (privWr s)).mem
      ((t.callEntry.withRegions rds (privWr s)).gpr .r8)
      ((t.callEntry.withRegions rds (privWr s)).gpr .r9).toNat =
      Spec.Rsa.bytesAt a.mem (a.gpr .r8) (a.gpr .r9).toNat := by
  have hp := S.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entry_regs, hdi, hsi, hdx, hcx, h8, h9, he.rsp, S.fb, S.gpr (r := .rdi) (by decide),
      S.gpr (r := .rsi) (by decide), S.gpr (r := .rdx) (by decide), S.gpr (r := .rcx) (by decide),
      S.gpr (r := .r8) (by decide), S.gpr (r := .r9) (by decide)]
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [stackArg_entry he.rsp _ _ (by omega_using [hi]), hw i hi, callArg_sib S hi]
  · simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.rdx ≠ .rsp by decide),
      State.callEntry_gpr _ (show Reg.rcx ≠ .rsp by decide), hdx, hcx]
    rw [entryBytes he _ _ hp.dKn hp.dOn hp.dns.symm (by have := hp.wN; omega_using []), S.n]
  · simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.r8 ≠ .rsp by decide),
      State.callEntry_gpr _ (show Reg.r9 ≠ .rsp by decide), h8, h9]
    rw [entryBytes he _ _ hp.dKe hp.dOe hp.des.symm (by have := hp.wE; omega_using []), S.e]

/-! ## The pieces -/

theorem head_two : RelCT isa (Two (At X JA)) (.block (slotStores ++ encArgs)) (Two (At X J1)) :=
  two_piece [.rsp] (pins_rsp fun s t _ h => by rw [show t = _ from h]; rfl) (by taint_decide)
    fun _ t ⟨s, S, ht⟩ => by
      rw [show t = _ from ht]
      exact WP.mono (head_ok (S.1.1)) fun _ ⟨he, h8, hcx, hdx, hsi, h9, _⟩ =>
        ⟨s, S, he, h8, hcx, hdx, hsi, h9⟩

theorem encode_two : RelCT isa (Two (At X J1)) encode (Two (At X J2)) :=
  two_piece [.rsp, .r8, .rcx, .rdx, .rsi, .r9] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact pin fb (fun _ _ h => h.1.rsp) (fun _ _ S => S.fb) h₁ h₂
      · exact pin (fun s => off (fb s) oEM) (fun _ _ h => h.2.1) (fun _ _ S => by rw [S.fb]) h₁ h₂
      · exact pin (fun s => s.gpr .rcx) (fun _ _ h => h.2.2.1) (fun _ _ S => S.gpr (by decide)) h₁ h₂
      · exact pin (fun s => ((stackArg s 0).setWidth 32).setWidth 64) (fun _ _ h => h.2.2.2.1)
          (fun _ _ S => by rw [S.h]) h₁ h₂
      · exact pin (fun s => stackArg s 1) (fun _ _ h => h.2.2.2.2.1) (fun _ _ S => S.arg (by decide) (by decide))
          h₁ h₂
      · exact pin (fun s => stackArg s 2) (fun _ _ h => h.2.2.2.2.2) (fun _ _ S => S.arg (by decide) (by decide))
          h₁ h₂)
    (by taint_decide)
    fun _ t ⟨s, S, j⟩ => by
      obtain ⟨he, h8, hcx, hdx, hsi, h9⟩ := j
      have hp := S.1.1
      refine WP.mono (encode_ok (encPre hp he h8 hcx hdx hsi h9)) fun u ⟨hK, hout⟩ =>
        ⟨s, S, t, ⟨he, h8, hcx, hdx, hsi, h9⟩, hK, ?_⟩
      have hH : Spec.Rsa.bytesAt t.mem (t.gpr .rsi) (t.gpr .r9).toNat =
          Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat := by
        rw [hsi, h9]
        exact bytes_of_frame he.mem hp.dKd hp.dOd hp.dds.symm (by have := hp.wD; omega_using [])
      rw [hH] at hout
      exact hout

theorem test0_two : RelCT isa (Two (At X J2)) (.block test0) (Two (At X J3)) :=
  two_piece [] (fun _ _ _ _ _ _ h => absurd h List.not_mem_nil) (by taint_decide)
    fun _ t ⟨s, S, j⟩ => WP.mono (test0_ok t) fun u ⟨hs, hz⟩ => ⟨s, S, t, j, hs, by
      obtain ⟨t₁, -, -, hout⟩ := j
      rw [hz]
      cases h : encOut s with
      | none => rw [h] at hout; rw [hout.1]; rfl
      | some em => rw [h] at hout; rw [hout.1]; rfl⟩

def JZ (s t : State) : Prop := t.gpr .rdi = s.gpr .rdi ∧ t.gpr .rsi = s.gpr .rsi

theorem zeroSlots_ct {J : State → State → Prop} (hJ : ∀ s t, PreS s → J s t → Env s t) :
    RelCT isa (Two (At X J)) zeroSlots fun _ _ => True := by
  unfold zeroSlots
  refine RelCT.seq (two_piece [.rsp] (pins_rsp fun s t hs h => (hJ s t hs h).rsp) (by taint_decide)
    (Ψ := At X JZ) fun _ t ⟨s, S, h⟩ => WP.mono (zeroHead_ok (S.1.1) (hJ s t S.1.1 h))
      fun _ ⟨_, _, hdi, hsi⟩ => ⟨s, S, hdi, hsi⟩) (Rec.zeroOut_taint fun _ _ _ h₁ h₂ r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact pin (fun s => s.gpr .rdi) (fun _ _ h => h.1) (fun _ _ S => S.gpr (by decide)) h₁ h₂
  · exact pin (fun s => s.gpr .rsi) (fun _ _ h => h.2) (fun _ _ S => S.gpr (by decide)) h₁ h₂

def J5 (s t : State) : Prop := EnvC s t

theorem wipe_ct : RelCT isa (Two (At X J5)) wipe fun _ _ => True := by
  unfold wipe
  refine RelCT.seq (two_piece [.rsp] (pins_rsp fun _ _ _ h => h.rsp) (by taint_decide)
    (Ψ := At X J6) fun _ t ⟨s, S, he⟩ => WP.mono (wipeHead_ok (S.1.1) he)
      fun _ ⟨_, _, h11, _, h10⟩ => ⟨s, S, h11, h10⟩) (wipeLoop_taint fun _ _ _ h₁ h₂ r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact pin (fun s => off (fb s) oEM) (fun _ _ h => h.2) (fun _ _ S => by rw [S.fb]) h₁ h₂
  · exact pin (fun s => BitVec.ofNat 64 (s.gpr .rcx).toNat) (fun _ _ h => h.1)
      (fun _ _ S => by rw [S.gpr (r := .rcx) (by decide)]) h₁ h₂

/-! ## The composition -/

/-! ## The frame -/

theorem alloc_push {s s₁ : State} (h : isa.push (.subRsp frameBytes) s = some s₁) : s₁ = allocState frameBytes s := by
  simp only [isa, push] at h
  split at h
  · cases h; rfl
  · cases h

/-- A frame of `frameBytes` bytes leaks what its body does. -/
theorem relCT_alloc {body : Prog isa} {P R : State → State → Prop}
    (hb : RelCT isa (fun a b => ∃ s₁ s₂, P s₁ s₂ ∧ a = allocState frameBytes s₁ ∧ b = allocState frameBytes s₂)
      body R) :
    RelCT isa P (.frame (.subRsp frameBytes) body (.addRsp frameBytes)) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | frame p₁ b₁ q₁ =>
    cases e₂ with
    | frame p₂ b₂ q₂ =>
      obtain rfl := alloc_push p₁
      obtain rfl := alloc_push p₂
      obtain ⟨rfl, -⟩ := hb _ _ _ _ _ _ ⟨s₁, s₂, hp, rfl, rfl⟩ b₁ b₂
      exact ⟨rfl, trivial⟩

def J0 (s t : State) : Prop := t = s

/-! ## `Verified` -/

/-! ## Without secret residue

`vg_rsa_pkcs1_sign`'s registration scrubs it with `Impl.Scrub.X86_64.scrubAll`,
which clears every caller-saved register and wipes all the stack its
frames and calls use: the residue analysis (`X86_64.RTaint`) does not follow
its code, so nothing of that stack is kept. This is what that needs of the
contract. -/

end VG.Proof.RsaPkcs1Sig.X86_64.Sgn

end

/-! ### `RsaPkcs1Sig.X86_64.SignPCT`, which only this module used -/

section

/-! ### `RsaPkcs1Sig.X86_64.SignPCall`, which only this module used -/

section

/-!
# `vg_rsa_pkcs1_sign_precomputed` on x86-64: the call with `pre`

`Sign.codeP` is `Sign.code` but for its call, of
`vg_rsa_private_checked_precomputed` (`privCodeP`), which it also gives the
key's precomputed values `pre` and `pre_len` as its stack arguments 14 and 15
(`callArgsP_ok`), over the slots of `out` and `out_len`; nothing reads those
after the call (`EnvC`). From a state that `vg_rsa_pkcs1_sign_precomputed`'s
contract allows (`PreS` and `PreP`, `preSP_of`), the call meets that
function's contract (`privP_pre`), and so `codeP` writes what `code` writes
(`codeP_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.X86_64.Sgn

open VG VG.X86_64 VG.Impl.RsaPkcs1Sig.X86_64 VG.Impl.RsaPkcs1Sig.X86_64.Sign
open VG.Impl.RsaPkcs1Sig.X86_64.Verify (sp lea)
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.RsaPkcs1Sig.X86_64
open VG.Proof.Rsa.X86_64 (CrtImpl chkContract chkContractP codeP_correct codeP_spSafe)

/-! ## The private operation -/

/-- `vg_rsa_private_checked_precomputed`'s name and code, for `v`. -/
def privNameP (v : CrtImpl) : String := "vg_rsa_private_checked_precomputed" ++ v.suffix
def privCodeP (v : CrtImpl) : Prog isa :=
  Impl.Rsa.X86_64.PrivChecked.codeP v.nameP v.codeP (pdName v) v.pubOp.code

theorem privCodeP_depth (v : CrtImpl) : (privCodeP v).x86_64Depth ≤ 1224 := by
  simp only [privCodeP, Impl.Rsa.X86_64.PrivChecked.codeP, Impl.Rsa.X86_64.PrivChecked.bodyP,
    Impl.Rsa.X86_64.PrivChecked.checkP, Impl.Rsa.X86_64.PrivChecked.tail, List.cons_append, List.nil_append,
    Impl.Bignum.X86_64.seqs, Code.x86_64Depth, x86_64Depth_noSp v.nospP, X86_64.Instr.frameBytes, Impl.Rsa.X86_64.PrivChecked.frameBytes,
    Impl.Rsa.X86_64.PrivChecked.cmpLoop, Impl.Rsa.X86_64.PrivChecked.releaseLoop]
  have h := v.pubOp.x86_64Depth_le
  have h' := v.depthP
  simp only [Nat.zero_max, Nat.max_zero]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.add_le_add_right (Nat.mul_le_mul_left 8 h') 8,
    Nat.le_trans (Nat.add_le_add_right h 8) (by decide)⟩) _) (by decide)

/-! ## The precondition -/

/-- `pre`, of `pre_len` words. -/
abbrev preR (s : State) : Region := ⟨stackArg s 15, (stackArg s 16).toNat * 8⟩

/-- The stack arguments, with `pre` and `pre_len`. -/
abbrev argsP (s : State) : Region := ⟨stackArgAddr s 0, 136⟩

/-- What `vg_rsa_pkcs1_sign_precomputed`'s contract adds to `PreS`: `pre`,
the precomputed values of the key, and the stack arguments that give it. -/
structure PreP (s : State) : Prop where
  hargs : argsP s ∈ s.rd
  hpr : preR s ∈ s.rd
  dKa : (stkR s).Disjoint (argsP s)
  dOa : (outR s).Disjoint (argsP s)
  dsa : (scrR s).Disjoint (argsP s)
  dKr : (stkR s).Disjoint (preR s)
  dOr : (outR s).Disjoint (preR s)
  dsr : (scrR s).Disjoint (preR s)
  wR : (stackArg s 15).toNat + (stackArg s 16).toNat * 8 ≤ 2 ^ 64
  hpl : (stackArg s 16).toNat =
    Spec.Rsa.privatePrecomputedWords (s.gpr .rcx).toNat (stackArg s 4).toNat (stackArg s 6).toNat
  key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat)
    (Spec.Rsa.bytesAt s.mem (stackArg s 3) (stackArg s 4).toNat)
    (Spec.Rsa.bytesAt s.mem (stackArg s 5) (stackArg s 6).toNat) =
    some (Spec.Rsa.wordsAt s.mem (stackArg s 15) (stackArg s 16).toNat)

theorem preSP_of {s : State} (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi sigStack).pre s) :
    PreS s ∧ PreP s := by
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_seventeen, List.append_eq, sigStack, List.range,
    List.range.loop] at h
  sig_split h
  rename_i sp1 sp2 hrd hwr dOn dOe dOd dOp dOq dOdp dOdq dOqi dOs dOr dOa dns des dds dps dqs ddps ddqs dqis dsr
    dsa dRo dRn dRe dRd dRp dRq dRdp dRdq dRqi dRs dRr dRa dKo dKn dKe dKd dKp dKq dKdp dKdq dKqi dKs dKr dKa wO wN
    wE wD wP wQ wDp wDq wQi wS wR hk hsi L1 L2 pl1 pl2 ql1 ql2 hdpl hqil hdql hsl hpl
  obtain ⟨k1, k2⟩ := hk
  unfold Spec.Rsa.scratchWords at hsl
  have sA : Region.Sub ⟨stackArgAddr s 0, 120⟩ (argsP s) := Region.sub_prefix (by decide)
  have hrd' : ∀ r ∈ ([⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩, ⟨s.gpr .r8, (s.gpr .r9).toNat⟩,
      ⟨stackArg s 1, (stackArg s 2).toNat⟩, ⟨stackArg s 3, (stackArg s 4).toNat⟩,
      ⟨stackArg s 5, (stackArg s 6).toNat⟩, ⟨stackArg s 7, (stackArg s 8).toNat⟩,
      ⟨stackArg s 9, (stackArg s 10).toNat⟩, ⟨stackArg s 11, (stackArg s 12).toNat⟩] : List Region), r ∈ s.rd :=
    fun r hr => by rw [hrd]; exact List.mem_append_left [preR s, argsP s] hr
  refine ⟨⟨sp1, by omega_using [sp2], hrd',
    ⟨136, by decide, by decide, by rw [hrd]; simp⟩, hwr, dOn, dOe, dOd, dOp, dOq, dOdp, dOdq, dOqi, dOs,
    (dOa.symm.sub_left sA).symm, dns, des, dds, dps, dqs, ddps, ddqs, dqis, (dsa.symm.sub_left sA).symm, dRo, dRs,
    dKo, dKn, dKe, dKd, dKp, dKq, dKdp, dKdq, dKqi, dKs, (dKa.symm.sub_left sA).symm, wO, wN, wE, wD, wP, wQ, wDp,
    wDq, wQi, wS, k1, k2, hsi, L1, L2, pl1, pl2, ql1, ql2, hdpl, hqil, hdql, hsl⟩,
    ⟨by rw [hrd]; simp, by rw [hrd]; simp, dKa, dOa, dsa, dKr, dOr, dsr, wR, hpl, h⟩⟩

/-! ## The arguments of the call -/

/-- The call's stack argument `i`: `callArg`'s, then `pre` and `pre_len`. -/
def callArgP (s : State) (i : Nat) : BitVec 64 := if i < 14 then callArg s i else stackArg s (i + 1)

theorem argP_val {s t : State} (he : EnvC s t) (hq : PreP s) {j : Nat} (hj : j < 17) :
    t.mem.readW (stackArgAddr s j) 64 = stackArg s j := by
  refine he.mem.readW (r := argsP s) ?_ (fun r hr => ?_) (by decide)
  · rw [stackArgAddr_eq s j]; exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hq.dKa.symm
    · exact hq.dOa.symm
    · exact hq.dsa.symm

theorem argP_in {s t : State} (hq : PreP s) (hrd : t.rd = s.rd) {j : Nat} (hj : j < 17) :
    InRegions (t.rd ++ t.wr) (stackArgAddr s j) 8 :=
  ⟨argsP s, List.mem_append_left _ (by rw [hrd]; exact hq.hargs),
    by rw [stackArgAddr_eq s j]; exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩

/-- Stack argument `j + 3` to the frame's word `j + 2`, for `pre` and
`pre_len` (`j` 12 and 13), over the slots of `out` and `out_len`. -/
theorem copyArgP_ok {s t : State} (hp : PreS s) (hq : PreP s) (he : EnvC s t) {j : Nat} (hj : 12 ≤ j)
    (hj' : j < 14) :
    WP isa (.block (copyArg j)) t fun t' => EnvC s t' ∧
      t'.mem = t.mem.writeW (off (fb s) (8 * (j + 2))) (stackArg s (j + 3)) ∧ Keep [.rax] t t' := by
  have hs := he.scr hp
  refine WP.mono (WP.keep [.rax] (Q := fun t' =>
      t'.mem = t.mem.writeW (off (fb s) (8 * (j + 2))) (stackArg s (j + 3))) (by
    xrun [copyArg, @arg_ea s, ea_sp, he.rsp, argP_in hq he.rd (show j + 3 < 17 by omega),
      argP_val he hq (show j + 3 < 17 by omega_using [hj']), hs.st (d := 8 * (j + 2)) (by unfold frameBytes; omega_using [hj'])]) rfl)
    fun t' ⟨hm, k⟩ => ⟨EnvC.of he hp (k.gpr (by decide)) k.2.1 k.2.2 (hm ▸ (Frame.refl _ _).writeW
      (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun r hr => .inl
      ⟨8 * (j + 2), 8, List.mem_singleton.mp hr, .inl (by unfold oN; omega_using [hj']), by unfold frameBytes; omega_using [hj']⟩, hm, k⟩

/-- The arguments of `vg_rsa_private_checked_precomputed`. -/
theorem callArgsP_ok {s t : State} (hp : PreS s) (hq : PreP s) (he : Env s t) :
    WP isa (.block callArgsP) t fun t' => EnvC s t' ∧ (∀ i < 16, word t'.mem (fb s) (8 * i) = callArgP s i) ∧
      t'.gpr .rdi = s.gpr .rdi ∧ t'.gpr .rsi = s.gpr .rsi ∧ t'.gpr .rdx = s.gpr .rdx ∧
      t'.gpr .rcx = s.gpr .rcx ∧ t'.gpr .r8 = s.gpr .r8 ∧ t'.gpr .r9 = s.gpr .r9 ∧
      Frame [⟨fb s, 128⟩] t.mem t'.mem ∧ Keep [.rax, .rdi, .rsi, .rdx, .rcx, .r8, .r9] t t' := by
  unfold callArgsP
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (callArgs_ok hp he) fun t₁ ⟨he₁, hw₁, hdi, hsi, hdx, hcx, h8, h9, hf₁, k₁⟩ => ?_
  refine WP.mono (copyArgP_ok hp hq he₁.core (j := 12) (by decide) (by decide)) fun t₂ ⟨he₂, hm₂, k₂⟩ => ?_
  refine WP.mono (copyArgP_ok hp hq he₂ (j := 13) (by decide) (by decide)) fun t₃ ⟨he₃, hm₃, k₃⟩ => ?_
  have k := (k₁.trans k₂).trans k₃
  have kr : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9], t₃.gpr r = t₁.gpr r := fun r hr => by
    rw [k₃.gpr (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      k₂.gpr (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  refine ⟨he₃, fun i hi => ?_, by rw [kr _ (by simp), hdi], by rw [kr _ (by simp), hsi], by rw [kr _ (by simp), hdx],
    by rw [kr _ (by simp), hcx], by rw [kr _ (by simp), h8], by rw [kr _ (by simp), h9], ?_, k.mono (by decide)⟩
  · rw [hm₃, hm₂]
    unfold callArgP
    rcases (show i < 14 ∨ i = 14 ∨ i = 15 by omega_using [hi]) with hi' | rfl | rfl
    · rw [word_wo _ _ _ (.inr (by omega_using [hi'])) (by decide) (by omega_using [hi]), word_wo _ _ _ (.inr (by omega_using [hi'])) (by decide) (by omega_using [hi])]
      simp only [hi', ↓reduceIte]
      exact hw₁ i hi'
    · rw [word_wo _ _ _ (.inr (by decide)) (by decide) (by decide)]
      exact word_writeW_self _ _ _ _
    · exact word_writeW_self _ _ _ _
  · have hF := fb_toNat hp
    refine (hf₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by decide)⟩).trans ?_
    rw [hm₃, hm₂]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base (fb s) (d := 8 * (12 + 2)) (n := 8) (k := 128) (by decide) (by omega_using []))).writeW
      (List.mem_singleton_self _) _
      (Offset.contains_base (fb s) (d := 8 * (13 + 2)) (n := 8) (k := 128) (by decide) (by omega_using []))

/-! ## The call -/

/-- What `vg_rsa_private_checked_precomputed` reads: `privRd`, its stack
arguments 14 and 15, and `pre`. -/
def privRdP (s : State) : List Region := privRd s ++ [⟨off (fb s) 112, 16⟩, preR s]

theorem wordsP_of_frame {s : State} {m : Mem} (hq : PreP s) (hf : Frame [stkR s, outR s, scrR s] s.mem m) :
    Spec.Rsa.wordsAt m (stackArg s 15) (stackArg s 16).toNat =
      Spec.Rsa.wordsAt s.mem (stackArg s 15) (stackArg s 16).toNat := by
  have hl := hq.wR
  simp only [Spec.Rsa.wordsAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  refine hf.readW (r := preR s) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hl, hi])) (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hq.dKr.symm
  · exact hq.dOr.symm
  · exact hq.dsr.symm

/-- The call meets `vg_rsa_private_checked_precomputed`'s contract. -/
theorem privP_pre {s t : State} (hp : PreS s) (hq : PreP s) (he : EnvC s t)
    (hw : ∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i)
    (hdi : t.gpr .rdi = s.gpr .rdi) (hsi : t.gpr .rsi = s.gpr .rsi) (hdx : t.gpr .rdx = s.gpr .rdx)
    (hcx : t.gpr .rcx = s.gpr .rcx) (h8 : t.gpr .r8 = s.gpr .r8) (h9 : t.gpr .r9 = s.gpr .r9) :
    chkContractP.pre (t.callEntry.withRegions (privRdP s) (privWr s)) := by
  have hw14 : ∀ i < 14, word t.mem (fb s) (8 * i) = callArg s i := fun i hi => by
    rw [hw i (by omega_using [hi])]; simp only [callArgP, hi, ↓reduceIte]
  have hE : ∀ i, i < 16 → stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) i = callArgP s i :=
    fun i hi => (stackArg_entry he.rsp _ _ (by omega_using [hi])).trans (hw i hi)
  have hfE : Frame [stkR s, outR s, scrR s] s.mem t.callEntry.mem :=
    frame_call he.mem (callEntry_frame he.rsp) fun r hr => by
      rw [List.mem_singleton.mp hr, below_kb]; exact .inl (Region.sub_prefix (by decide))
  have ⟨hK1, hK2⟩ := kb_toNat hp
  have hF := fb_toNat hp
  have hk1 := hp.k1
  have hk2 := hp.k2
  have hfb : fb s = off (kb s) 1232 := fb_kb s
  have sA2 : Region.Sub ⟨off (fb s) 112, 16⟩ (stkR s) := by rw [hfb, off_off]; exact ksub s (by decide)
  have sK : Region.Sub ⟨off (kb s) 1224 - BitVec.ofNat 64 1224, 1224⟩ (stkR s) := by
    rw [show off (kb s) 1224 - BitVec.ofNat 64 1224 = kb s from BitVec.add_sub_cancel _ _]
    exact Region.sub_prefix (by decide)
  have hkk : off (kb s) 1224 - BitVec.ofNat 64 1224 = kb s := BitVec.add_sub_cancel _ _
  have e14 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 14 = stackArg s 15 := hE 14 (by decide)
  have e15 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 15 = stackArg s 16 := hE 15 (by decide)
  have e2 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 2 = stackArg s 3 := hE 2 (by decide)
  have e3 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 3 = stackArg s 4 := hE 3 (by decide)
  have e4 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 4 = stackArg s 5 := hE 4 (by decide)
  have e5 : stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 5 = stackArg s 6 := hE 5 (by decide)
  have a14 : stackArgAddr (t.callEntry.withRegions (privRdP s) (privWr s)) 14 = off (fb s) 112 := by
    rw [stackArgAddr_eq _ 14, stackArgAddr_entry he.rsp, off]
  have hsp : (t.callEntry.withRegions (privRdP s) (privWr s)).gpr .rsp = fb s - 8 := by
    simp only [State.withRegions_gpr, State.callEntry_rsp, he.rsp]
  have b : ∀ {p : Addr} {len : Nat}, (stkR s).Disjoint ⟨p, len⟩ → (outR s).Disjoint ⟨p, len⟩ →
      (scrR s).Disjoint ⟨p, len⟩ → len ≤ 2 ^ 64 →
      Spec.Rsa.bytesAt t.callEntry.mem p len = Spec.Rsa.bytesAt s.mem p len := fun hk ho hs hl =>
    bytes_of_frame hfE hk ho hs hl
  refine ⟨priv_pre hp he.rsp hw14 hdi hsi hdx hcx h8 h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [State.withRegions_rd, a14, e14, e15]; rfl
  · rw [hsp, fb_sub8, toNat_off (by unfold sigStack at hK1; omega_using [hK1])]; unfold sigStack at hK1; omega_using [hK1]
  · simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.rdi ≠ .rsp by decide),
      State.callEntry_gpr _ (show Reg.rsi ≠ .rsp by decide), hdi, hsi, a14]
    exact (hp.dKo.sub_left sA2).symm
  · simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.rdi ≠ .rsp by decide),
      State.callEntry_gpr _ (show Reg.rsi ≠ .rsp by decide), hdi, hsi, e14, e15]
    exact hq.dOr
  · rw [hE 12 (by decide), hE 13 (by decide), a14]
    exact (hp.dKs.sub_left sA2).symm
  · rw [hE 12 (by decide), hE 13 (by decide), e14, e15]
    exact hq.dsr
  · rw [hsp, fb_sub8, a14, show off (kb s) 1224 - BitVec.ofNat 64 Rsa.X86_64.stackBytes = kb s from
      BitVec.add_sub_cancel _ _, hfb, off_off]
    exact Offset.base_disjoint (kb s) (by decide) (by unfold sigStack at hK1; omega_using [])
  · rw [hsp, fb_sub8, e14, e15, show off (kb s) 1224 - BitVec.ofNat 64 Rsa.X86_64.stackBytes = kb s from
      BitVec.add_sub_cancel _ _]
    exact hq.dKr.sub_left (Region.sub_prefix (by decide))
  · rw [stackArgAddr_entry he.rsp, a14]
    exact Offset.base_disjoint (fb s) (by decide) (by unfold frameBytes at hF; omega_using [])
  · rw [e14, e15]; exact hq.wR
  · rw [e15, e3, e5]
    simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.rcx ≠ .rsp by decide), hcx]
    exact hq.hpl
  · simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_gpr _ (show Reg.rdx ≠ .rsp by decide),
      State.callEntry_gpr _ (show Reg.rcx ≠ .rsp by decide), hdx, hcx, e2, e3, e4, e5, e14, e15]
    rw [b hp.dKn hp.dOn hp.dns.symm (by have := hp.wN; omega_using []), b hp.dKp hp.dOp hp.dps.symm (by have := hp.wP; omega_using []),
      b hp.dKq hp.dOq hp.dqs.symm (by have := hp.wQ; omega_using []), wordsP_of_frame hq hfE]
    exact hq.key

theorem privP_covers {s t : State} (hp : PreS s) (hq : PreP s) (he : EnvC s t) :
    Covers (privRdP s ++ privWr s) (t.rd ++ t.wr) ∧ Covers (privWr s) t.wr := by
  have hk2 := hp.k2
  have hfr : (⟨fb s, frameBytes⟩ : Region) ∈ t.wr := by rw [he.wr]; exact List.mem_cons_self ..
  have hout : outR s ∈ t.wr := by rw [he.wr, hp.hwr]; simp [outR]
  have hscr : scrR s ∈ t.wr := by rw [he.wr, hp.hwr]; simp [scrR]
  have z : ∀ p : Addr, p = p + BitVec.ofNat 64 0 := fun p => (BitVec.add_zero p).symm
  have cw : Covers (privWr s) t.wr := Covers.of_sub fun r hr => by
    simp only [privWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hout, 0, z _, by simp only [outR]; omega_using []⟩
    · exact ⟨_, hscr, 0, z _, by simp only [scrR]; omega_using []⟩
  refine ⟨Covers.append_left (Covers.of_sub fun r hr => ?_) cw.right, cw⟩
  have hrd : ∀ x, x ∈ s.rd → x ∈ t.rd ++ t.wr := fun x hx => List.mem_append_left _ (by rw [he.rd]; exact hx)
  simp only [privRdP, privRd, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hrd ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, hrd ⟨s.gpr .r8, (s.gpr .r9).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, List.mem_append_right _ hfr, oEM, rfl, by dsimp only [emR]; unfold oEM frameBytes; omega_using [hk2]⟩
  · exact ⟨_, hrd ⟨stackArg s 3, (stackArg s 4).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, hrd ⟨stackArg s 5, (stackArg s 6).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, hrd ⟨stackArg s 7, (stackArg s 8).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, hrd ⟨stackArg s 9, (stackArg s 10).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, hrd ⟨stackArg s 11, (stackArg s 12).toNat⟩ (hp.hrd _ (by simp)), 0, z _, by dsimp only; omega_using []⟩
  · exact ⟨_, List.mem_append_right _ hfr, 0, z _, by dsimp only; unfold frameBytes; omega_using []⟩
  · exact ⟨_, List.mem_append_right _ hfr, 112, rfl, by dsimp only; unfold frameBytes; omega_using []⟩
  · exact ⟨_, hrd (preR s) hq.hpr, 0, z _, by dsimp only; omega_using []⟩

/-- The call of `vg_rsa_private_checked_precomputed`: as `priv_call`. -/
theorem privP_call (v : CrtImpl) {s t : State} (hp : PreS s) (hq : PreP s) (he : EnvC s t)
    (hw : ∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i)
    (hdi : t.gpr .rdi = s.gpr .rdi) (hsi : t.gpr .rsi = s.gpr .rsi) (hdx : t.gpr .rdx = s.gpr .rdx)
    (hcx : t.gpr .rcx = s.gpr .rcx) (h8 : t.gpr .r8 = s.gpr .r8) (h9 : t.gpr .r9 = s.gpr .r9) :
    WP isa (.call (privNameP v) (privCodeP v)) t (PrivPost s t) := by
  obtain ⟨hc, hcw⟩ := privP_covers hp hq he
  have hw14 : ∀ i < 14, word t.mem (fb s) (8 * i) = callArg s i := fun i hi => by
    rw [hw i (by omega_using [hi])]; simp only [callArgP, hi, ↓reduceIte]
  exact privWith_call (codeP_correct v (pdName v)) (fun _ _ h => h) (codeP_spSafe v _) (privCodeP_depth v) hp he
    hw14 hdi hdx hcx h8 h9 (privP_pre hp hq he hw hdi hsi hdx hcx h8 h9) hc hcw

/-- The arguments of `vg_rsa_private_checked_precomputed` and its call, on
`EM`. -/
theorem callStepP_ok (v : CrtImpl) {s t₃ : State} (hp : PreS s) (hq : PreP s) (he₃ : Env s t₃) {em : List Byte}
    (hEM₃ : Spec.Rsa.bytesAt t₃.mem (off (fb s) oEM) (s.gpr .rcx).toNat = em) :
    WP isa (.block callArgsP) t₃ fun u => WP isa (.call (privNameP v) (privCodeP v)) u (CallOut s t₃ em) := by
  have hk1 := hp.k1
  have hk2 := hp.k2
  have hF := fb_toNat hp
  refine WP.mono_mx (by decide) (callArgsP_ok hp hq he₃)
    fun t₄ ⟨he₄, hw₄, hdi, hsi, hdx, hcx, h8, h9, hf₄, k₄⟩ hmx₄ => ?_
  have hEM : Spec.Rsa.bytesAt t₄.mem (off (fb s) oEM) (s.gpr .rcx).toNat = em := by
    rw [← hEM₃]
    simp only [Spec.Rsa.bytesAt]
    refine List.map_congr_left fun i hi => hf₄.bytes (R := ⟨off (fb s) oEM, (s.gpr .rcx).toNat⟩)
      (fun r hr => ?_) (by dsimp only; omega_using []) (List.mem_range.mp hi)
    rw [List.mem_singleton.mp hr]
    exact (Offset.base_disjoint (fb s) (e := oEM) (n := (s.gpr .rcx).toNat) (k := 128) (by decide)
      (by unfold oEM frameBytes at *; omega_using [hk2])).symm
  refine WP.mono (privP_call v hp hq he₄ hw₄ hdi hsi hdx hcx h8 h9) fun t₅ ⟨he₅, hout₅, _, hcs₅, hmx₅⟩ =>
    ⟨he₅, by rw [hEM] at hout₅; exact hout₅, fun r hr => ?_, by rw [hmx₅, hmx₄]⟩
  have hr' : r ∉ [Reg.rax, .rdi, .rsi, .rdx, .rcx, .r8, .r9] := by
    simp [calleeSaved] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [hcs₅ r hr, k₄.gpr hr']

/-! ## The function -/

/-- `vg_rsa_pkcs1_sign_precomputed`, from a state its contract allows:
`code`'s result. -/
theorem codeP_ok (v : CrtImpl) {s : State} (hp : PreS s) (hq : PreP s) :
    WP isa (codeP (privNameP v) (privCodeP v)) s fun s' => abiPreserved s s' ∧ sigContract.post s s' :=
  codeWith_ok hp fun he₁ h8₁ hK₂ _ hlen hout =>
    afterEncWith_ok hp he₁ h8₁ hK₂ hlen hout fun _ _ he hEM => callStepP_ok v hp hq he hEM

end VG.Proof.RsaPkcs1Sig.X86_64.Sgn

end

end

/-!
# `vg_rsa_pkcs1_sign_precomputed` on x86-64: constant time

`Sign.codeP` leaks what `Sign.code` leaks, and, in its call of
`vg_rsa_private_checked_precomputed`, `pre`'s address and length and the
modulus' values in it, which its contract (`sigContractP`) makes public: the
pieces of `SignCT.lean`, with entry states that also agree on those
(`XP`), and the call's (`callP_ct`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.X86_64.Sgn

open VG VG.X86_64 VG.Impl.RsaPkcs1Sig.X86_64 VG.Impl.RsaPkcs1Sig.X86_64.Sign
open VG.Impl.RsaPkcs1Sig.X86_64.Verify (sp lea test0)
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.RsaPkcs1Sig.X86_64
open VG.Proof.Rsa.X86_64 (CrtImpl chkContract chkContractP codeP_correct codeP_spSafe)
open VG.Proof.RsaPkcs1Sig.X86_64.Ver (regs_eq)

/-- `vg_rsa_pkcs1_sign_precomputed`'s contract, with `sigContract`'s
postcondition and its public data, with `pre`, `pre_len` and the modulus'
values in `pre`. -/
def sigContractP : Contract isa where
  pre := (Spec.RsaPkcs1Sig.signPrecomputedContract abi sigStack).pre
  post := sigContract.post
  pub s₁ s₂ := sigContract.pub s₁ s₂ ∧ stackArg s₁ 15 = stackArg s₂ 15 ∧ stackArg s₁ 16 = stackArg s₂ 16 ∧
    Spec.Rsa.privatePrecomputedLeak s₁.mem (stackArg s₁ 15) (s₁.gpr .rcx).toNat =
      Spec.Rsa.privatePrecomputedLeak s₂.mem (stackArg s₂ 15) (s₂.gpr .rcx).toNat

/-- What entry states agree on with `a` besides `sigContract.pub`. -/
def XP (a s : State) : Prop :=
  PreP s ∧ stackArg s 15 = stackArg a 15 ∧ stackArg s 16 = stackArg a 16 ∧
    Spec.Rsa.privatePrecomputedLeak s.mem (stackArg s 15) (s.gpr .rcx).toNat =
      Spec.Rsa.privatePrecomputedLeak a.mem (stackArg a 15) (a.gpr .rcx).toNat

/-! ## The call -/

def J4P (s t : State) : Prop :=
  EnvC s t ∧ (∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i) ∧
    t.gpr .rdi = s.gpr .rdi ∧ t.gpr .rsi = s.gpr .rsi ∧ t.gpr .rdx = s.gpr .rdx ∧
    t.gpr .rcx = s.gpr .rcx ∧ t.gpr .r8 = s.gpr .r8 ∧ t.gpr .r9 = s.gpr .r9

theorem callArgsP_two :
    RelCT isa (Two fun a t => At XP J3 a t ∧ isa.eval .e t = some false) (.block callArgsP) (Two (At XP J4P)) :=
  two_and (two_piece [.rsp] (pins_rsp fun _ _ _ h => J3_rsp h.1) (by taint_decide)
    fun _ t ⟨s, S, j, _⟩ => WP.mono (callArgsP_ok S.1.1 S.2.1 (J3_env S.1.1 j))
      fun _ ⟨he, hw, hdi, hsi, hdx, hcx, h8, h9, _, _⟩ => ⟨s, S, he, hw, hdi, hsi, hdx, hcx, h8, h9⟩)

/-- The modulus' values in `pre`, at the call. -/
theorem leak_entry {s t : State} (hq : PreP s) (he : EnvC s t) (rd wr : List Region) :
    Spec.Rsa.privatePrecomputedLeak (t.callEntry.withRegions rd wr).mem (stackArg s 15) (s.gpr .rcx).toNat =
      Spec.Rsa.privatePrecomputedLeak s.mem (stackArg s 15) (s.gpr .rcx).toNat := by
  have hfE : Frame [stkR s, outR s, scrR s] s.mem t.callEntry.mem :=
    frame_call he.mem (callEntry_frame he.rsp) fun r hr => by
      rw [List.mem_singleton.mp hr, below_kb]; exact .inl (Region.sub_prefix (by decide))
  have hle : Spec.Rsa.precomputedWords (s.gpr .rcx).toNat ≤ (stackArg s 16).toNat := by
    rw [hq.hpl]; unfold Spec.Rsa.privatePrecomputedWords; omega_using []
  simp only [Spec.Rsa.privatePrecomputedLeak, State.withRegions_mem]
  rw [← VG.Proof.Rsa.wordsAt_take _ _ hle, ← VG.Proof.Rsa.wordsAt_take _ _ hle, wordsP_of_frame hq hfE]

theorem callP_ct (v : CrtImpl) :
    RelCT isa (Two (At XP J4P)) (.call (privNameP v) (privCodeP v)) fun _ _ => True := by
  refine RelCT.callEx (k := chkContractP) (codeP_correct v (pdName v))
    (Rsa.X86_64.codeP_constantTime v _)
    fun t₁ t₂ ⟨a, ⟨s₁, S₁, j₁⟩, ⟨s₂, S₂, j₂⟩⟩ => ?_
  obtain ⟨he₁, hw₁, hdi₁, hsi₁, hdx₁, hcx₁, h8₁, h9₁⟩ := j₁
  obtain ⟨he₂, hw₂, hdi₂, hsi₂, hdx₂, hcx₂, h8₂, h9₂⟩ := j₂
  have hw14 : ∀ {s t : State}, (∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i) →
      ∀ i < 14, word t.mem (fb s) (8 * i) = callArg s i := fun hw i hi => by
    rw [hw i (by omega_using [hi])]; simp only [callArgP, hi, ↓reduceIte]
  obtain ⟨r₁, g₁, n₁, e₁⟩ := privView_of (rds := privRdP s₁) S₁ he₁ (hw14 hw₁) hdi₁ hsi₁ hdx₁ hcx₁ h8₁ h9₁
  obtain ⟨r₂, g₂, n₂, e₂⟩ := privView_of (rds := privRdP s₂) S₂ he₂ (hw14 hw₂) hdi₂ hsi₂ hdx₂ hcx₂ h8₂ h9₂
  obtain ⟨c₁, w₁⟩ := privP_covers S₁.1.1 S₁.2.1 he₁
  obtain ⟨c₂, w₂⟩ := privP_covers S₂.1.1 S₂.2.1 he₂
  have a14 : ∀ {s t : State} (he : EnvC s t) (hw : ∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i),
      stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 14 = stackArg s 15 := fun he hw =>
    (stackArg_entry he.rsp _ _ (by decide)).trans (hw 14 (by decide))
  have a15 : ∀ {s t : State} (he : EnvC s t) (hw : ∀ i < 16, word t.mem (fb s) (8 * i) = callArgP s i),
      stackArg (t.callEntry.withRegions (privRdP s) (privWr s)) 15 = stackArg s 16 := fun he hw =>
    (stackArg_entry he.rsp _ _ (by decide)).trans (hw 15 (by decide))
  have kx : ∀ {s t : State}, t.gpr .rcx = s.gpr .rcx →
      ((t.callEntry.withRegions (privRdP s) (privWr s)).gpr .rcx) = s.gpr .rcx := fun h => by
    simp only [State.withRegions_gpr, State.callEntry_gpr _ (show Reg.rcx ≠ .rsp by decide), h]
  exact ⟨privRdP s₁, privWr s₁, privRdP s₂, privWr s₂,
    privP_pre S₁.1.1 S₁.2.1 he₁ hw₁ hdi₁ hsi₁ hdx₁ hcx₁ h8₁ h9₁,
    privP_pre S₂.1.1 S₂.2.1 he₂ hw₂ hdi₂ hsi₂ hdx₂ hcx₂ h8₂ h9₂,
    ⟨⟨regs_eq (r₁.trans r₂.symm), g₁.trans g₂.symm, n₁.trans n₂.symm, e₁.trans e₂.symm⟩,
      by rw [a14 he₁ hw₁, a14 he₂ hw₂, S₁.2.2.1, S₂.2.2.1],
      by rw [a15 he₁ hw₁, a15 he₂ hw₂, S₁.2.2.2.1, S₂.2.2.2.1],
      by rw [a14 he₁ hw₁, a14 he₂ hw₂, kx hcx₁, kx hcx₂, leak_entry S₁.2.1 he₁,
        leak_entry S₂.2.1 he₂, S₁.2.2.2.2, S₂.2.2.2.2]⟩,
    c₁, w₁, c₂, w₂, by rw [he₁.rsp, he₂.rsp, S₁.fb, S₂.fb]⟩

theorem callP_two (v : CrtImpl) :
    RelCT isa (Two (At XP J4P)) (.call (privNameP v) (privCodeP v)) (Two (At XP J5)) :=
  two_post (callP_ct v) fun _ _ ⟨s, S, he, hw, hdi, hsi, hdx, hcx, h8, h9⟩ =>
    WP.mono (privP_call v S.1.1 S.2.1 he hw hdi hsi hdx hcx h8 h9) fun _ h => ⟨s, S, h.1⟩

/-! ## The composition -/

theorem afterEncP_ct (v : CrtImpl) :
    RelCT isa (Two (At XP J2)) (afterEncWith callArgsP (privNameP v) (privCodeP v)) fun _ _ => True := by
  unfold afterEncWith
  refine RelCT.seq test0_two (two_ite ?_ (two_and (zeroSlots_ct fun _ _ hs h => J3_env hs h.1))
    (RelCT.seq callArgsP_two (RelCT.seq (callP_two v) wipe_ct)))
  refine pinEval (fun s => some !(encOut s).isSome) (fun s t h => by
    obtain ⟨_, _, _, hz⟩ := h
    simp only [eval, hz]) ?_
  intro a s S
  rw [encOut_sib S]

theorem bodyP_ct (v : CrtImpl) :
    RelCT isa (Two (At XP JA)) (bodyP (privNameP v) (privCodeP v)) fun _ _ => True :=
  RelCT.seq head_two (RelCT.seq encode_two (afterEncP_ct v))

theorem codeP_ct (v : CrtImpl) :
    RelCT isa (Two (At XP J0)) (codeP (privNameP v) (privCodeP v)) fun _ _ => True := by
  unfold codeP
  refine relCT_alloc ((bodyP_ct v).mono ?_ fun _ _ h => h)
  rintro _ _ ⟨t₁, t₂, ⟨a, ⟨s₁, S₁, j₁⟩, ⟨s₂, S₂, j₂⟩⟩, rfl, rfl⟩
  exact ⟨a, ⟨s₁, S₁, by rw [show t₁ = s₁ from j₁]; rfl⟩, ⟨s₂, S₂, by rw [show t₂ = s₂ from j₂]; rfl⟩⟩

/-- `vg_rsa_pkcs1_sign_precomputed` is constant time but for its public
data. -/
theorem codeP_constantTime (v : CrtImpl) :
    ConstantTime isa sigContractP.pre sigContractP.pub (codeP (privNameP v) (privCodeP v)) :=
  RelCT.constantTime ((codeP_ct v).mono
    (fun s₁ s₂ ⟨h₁, h₂, hpub, h15, h16, hl⟩ =>
      ⟨s₁, ⟨s₁, ⟨⟨(preSP_of h₁).1, pub_refl s₁⟩, (preSP_of h₁).2, rfl, rfl, rfl⟩, rfl⟩,
        ⟨s₂, ⟨⟨(preSP_of h₂).1, hpub⟩, (preSP_of h₂).2, h15.symm, h16.symm, hl.symm⟩, rfl⟩⟩) fun _ _ h => h)

/-! ## Correctness and the stack pointer -/

theorem codeP_correct' (v : CrtImpl) (s : State) (h : sigContractP.pre s) :
    ∃ t s', Exec isa (codeP (privNameP v) (privCodeP v)) s t s' ∧ abiPreserved s s' ∧ sigContractP.post s s' :=
  let ⟨hp, hq⟩ := preSP_of h
  let ⟨t, s', he, hq'⟩ := codeP_ok v hp hq
  ⟨t, s', he, hq'⟩

/-- It writes `rsp` only in its frame's push and pop, and its callee in its
own. -/
theorem codeP_spSafe (v : CrtImpl) :
    (codeP (privNameP v) (privCodeP v)).all (fun i => !isa.writesSp i) = true := by
  have h := Rsa.X86_64.codeP_spSafe v (pdName v)
  simp only [codeP, bodyP, afterEncWith, Code.all, privCodeP, h, Bool.true_and]
  decide +kernel

end VG.Proof.RsaPkcs1Sig.X86_64.Sgn

end

end

/-! # `vg_rsa_pkcs1_sign_precomputed` on x86-64

`Sign.codeP`, which calls `vg_rsa_private_checked_precomputed` with the
key's precomputed values `pre`, against `vg_rsa_pkcs1_sign_precomputed`'s
contract (`signPrecomputed_verified`): `sigContractP` implies it
(`signP_implies`), with a state that meets it (`satisfiablePre`), which holds
a real key (`Proof/Rsa/PreKey.lean`); and what its registration's scrub
needs of the contract (`signPrecomputed_postOut`).
-/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86_64.Sgn
open VG VG.X86_64
open VG.Proof.Rsa.X86_64 (CrtImpl)
open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)
open VG.Proof.Bignum.X86_64 (leak_eq)

/-! ## A state that meets the contract -/

/-- The stack arguments of `preState`; the key (`keyMem`) has `n` at
`0x2000`, `p` at `0x4200`, `q` at `0x4300` and `pre` at `0x4800`. -/
def preArgs : List Nat := [0, 0x4000, 1, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0x20000, 0x420, 0x4800, 24]

/-- The memory of `preState`: the stack arguments from `0x10008`, and the
key. -/
def preMem (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x10008 i && Nat.blt i 0x10090 then
    BitVec.ofNat 8 (preArgs.getD ((i - 0x10008) / 8) 0 / 256 ^ ((i - 0x10008) % 8))
  else bif keyIn i then keyMem a else 0

/-- `sigSatState` with the key and its precomputed values. -/
def preState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x3000 | .r9 => 1
    | .rsp => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := preMem
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x4000, 1⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩,
    ⟨0x4600, 32⟩, ⟨0x4800, 192⟩, ⟨0x10008, 136⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x20000, 8448⟩]

theorem preState_key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt preState.mem 0x2000 64)
    (Spec.Rsa.bytesAt preState.mem 0x4200 32) (Spec.Rsa.bytesAt preState.mem 0x4300 32) =
      some (Spec.Rsa.wordsAt preState.mem 0x4800 24) :=
  key_pre_of fun a ha => by
    have hs : (Nat.ble 0x10008 a.toNat && Nat.blt a.toNat 0x10090) = false := by
      simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      omega
    show (bif _ then _ else _) = _
    rw [hs, Bool.cond_false, ha, Bool.cond_true]

theorem pre_args : stackArg preState 0 = 0 ∧ stackArg preState 1 = 0x4000 ∧ stackArg preState 2 = 1 ∧ stackArg preState 3 = 0x4200 ∧ stackArg preState 4 = 32 ∧ stackArg preState 5 = 0x4300 ∧ stackArg preState 6 = 32 ∧ stackArg preState 7 = 0x4400 ∧ stackArg preState 8 = 32 ∧ stackArg preState 9 = 0x4500 ∧ stackArg preState 10 = 32 ∧ stackArg preState 11 = 0x4600 ∧ stackArg preState 12 = 32 ∧ stackArg preState 13 = 0x20000 ∧ stackArg preState 14 = 0x420 ∧ stackArg preState 15 = 0x4800 ∧ stackArg preState 16 = 24 := by
  decide

theorem stackArgs_seventeen (s : State) :
    List.map (stackArg s) (List.range 17) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9, stackArg s 10, stackArg s 11, stackArg s 12, stackArg s 13, stackArg s 14, stackArg s 15, stackArg s 16] := rfl

/-- With 176 bytes more of the stack, for its caller's frame and frame record. -/
theorem satisfiablePre176 : ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract abi (sigStack + 176)).pre s := by
  refine ⟨preState, ?_⟩
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_seventeen, List.append_eq, sigStack]
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := pre_args
  have ha : stackArgAddr preState 0 = 0x10008 := by decide
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ha]
  sig_and_intros
  rotate_right
  · rw [show BitVec.toNat (64 : BitVec 64) = 64 from rfl, show BitVec.toNat (32 : BitVec 64) = 32 from rfl,
      show BitVec.toNat (24 : BitVec 64) = 24 from rfl]
    exact preState_key
  all_goals first
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (simp only [Spec.Rsa.lenValid]; decide)

theorem satisfiablePre : ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract abi sigStack).pre s :=
  let ⟨s, h⟩ := satisfiablePre176
  ⟨s, Sig.contract_pre_stack (by decide) (by decide) h⟩

/-! ## The code -/

theorem signP_implies : sigContractP.Implies (Spec.RsaPkcs1Sig.signPrecomputedContract abi sigStack) where
  pre := fun _ h => h
  post := by
    sig_implies_post [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
      Spec.RsaPkcs1Sig.signSig, abi, argRegs, sigContractP, sigContract, sigStack, stackArgs_seventeen,
      List.append_eq, List.range, List.range.loop]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
      Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_seventeen, List.append_eq, sigStack, List.range,
      List.range.loop] at h
    obtain ⟨hsp, hl, hdi, hsi, hdx, hcx, h8, h9, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      a14, a15, a16⟩ := h
    obtain ⟨hne, hlk⟩ := List.append_inj hl (by
      simp only [List.length_map, List.length_append, Proof.Rsa.bytesAt_length', hcx, h9])
    obtain ⟨hn, he⟩ := leak_eq (by simp [Spec.Rsa.bytesAt, hcx]) hne
    refine ⟨⟨?_, a0, ?_, hn, he⟩, a15, a16, hlk⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩
    · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.map_append,
        a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
  sat := satisfiablePre

/-- `vg_rsa_pkcs1_sign_precomputed`, calling
`vg_rsa_private_checked_precomputed` for the implementation `v` of the CRT,
meets its contract. -/
theorem signPrecomputed_verified (v : CrtImpl) :
    Verified target (Impl.RsaPkcs1Sig.X86_64.Sign.codeP (privNameP v) (privCodeP v))
      (Spec.RsaPkcs1Sig.signPrecomputedContract abi sigStack) :=
  Verified.of_correct (k := sigContractP) (codeP_correct' v) (codeP_constantTime v) signP_implies

/-! ## Without secret residue -/

/-- The postcondition reads the memory on return only in `out`. -/
theorem signPrecomputed_postOut (stack : Nat) :
    VG.X86_64.Scrub.PostOut (Spec.RsaPkcs1Sig.signPrecomputedContract abi stack)
      (Spec.RsaPkcs1Sig.signPrecomputedSig.retBits 64) :=
  VG.X86_64.Scrub.postOut_of_local_pre (leak := some _) VG.X86_64.Scrub.ScrubAbi.plain
    fun vs m m₁ m₂ r hlen hpre hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 22) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨n, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨nLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨e, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨eLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨hash, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨digest, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨digestLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨p, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨q, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dp, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dpLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dq, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dqLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qinv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qinvLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨scratch, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨scratchLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pre, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨preLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    have hol : outLen.toNat = nLen.toNat := hpre.2.1
    have hby : Spec.Rsa.bytesAt m₂ out nLen.toNat = Spec.Rsa.bytesAt m₁ out nLen.toNat :=
      VG.Proof.Rsa.X86_64.bytesAt_agree (by simp only [Elem.size]; omega_using [hol])
        (by have := outLen.isLt; simp only [Elem.size]; omega_using []) hb.1
    replace h : Spec.Rsa.writtenOutcome m₁ out nLen.toNat r _ := h
    show Spec.Rsa.writtenOutcome m₂ out nLen.toNat r _
    revert h
    generalize Spec.RsaPkcs1Sig.signId _ _ _ _ _ _ _ _ _ = o
    cases o <;> simp only [Spec.Rsa.writtenOutcome, hby] <;> exact id

end VG.Proof.RsaPkcs1Sig.X86_64.Sgn
