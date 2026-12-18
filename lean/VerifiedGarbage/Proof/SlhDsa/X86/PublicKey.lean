module

-- separate module: the public key of a private key, which only its registration file uses

public import VerifiedGarbage.Impl.SlhDsa.X86.Fn
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86.ArgTaint
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.WotsMain
meta import VerifiedGarbage.Impl.SlhDsa.X86.Fn
meta import VerifiedGarbage.Spec.SlhDsa.Contract
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86.ArgTaint
meta import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.SlhDsa.X86.WotsMain
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): the public key of a private key

`vg_slhdsa_*_public_key(sk, pk)` (`Impl.SlhDsa.X86.Fn.publicKeyBody`) loads
its two arguments from the stack and copies the last `2n` bytes of the
private key to `pk`, `n / 2` doublewords through `eax` (`copyWords`), which
`publicKeyContract` says (`publicKey_verified`); its addresses depend only
on `esp` and the arguments, which it only reads (`argTaint`). As emitted,
with the caller-saved registers cleared, it returns without secret residue
(`publicKey128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.PublicKey

open VG VG.X86 VG.X86.Scrub VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86.Fn (publicKeyBody)

/-- The parameter sets with an implementation on x86. -/
def Sets (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- `sk`, as an address. -/
abbrev skA (s : State) : Addr := (arg s 0).setWidth 64
/-- `pk`, as an address. -/
abbrev pkA (s : State) : Addr := (arg s 1).setWidth 64

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  fit : (s.gpr .esp).toNat + 4 + 8 ≤ 2 ^ 32
  rd : s.rd = [⟨skA s, p.skLen⟩, ⟨argAddr s 0, 8⟩]
  wr : s.wr = [⟨pkA s, p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨skA s, p.skLen⟩ ⟨pkA s, p.pkLen⟩
  pk_args : Region.Disjoint ⟨pkA s, p.pkLen⟩ ⟨argAddr s 0, 8⟩
  ret_pk : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 4⟩ ⟨pkA s, p.pkLen⟩
  f_sk : (arg s 0).toNat + p.skLen ≤ 2 ^ 32
  f_pk : (arg s 1).toNat + p.pkLen ≤ 2 ^ 32

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (pkA s) p.pkLen = (bytesAt s.mem (skA s) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1

/-- Memory with the arguments `0x1000` and `0x2000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5005 then 0x10 else if a = 0x5009 then 0x20 else 0

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .esp => 0x5000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x1000, p.skLen⟩, ⟨0x5004, 8⟩]
  wr := [⟨0x2000, p.pkLen⟩]

theorem pk_implies {p : Params} (hp : Sets p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p X86.abi 0) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨a1, a2, a3, a4, a5, a7, a9, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at h
    exact h
  · rcases hp with rfl | rfl | rfl | rfl <;>
      sig_sat_check [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86.abi, X86.argSlots, X86.argVal,
        X86.argBytes, pkSat, satMem]

/-- `bytesAt` at two addresses of memories that agree there, byte for byte. -/
theorem bytesAt_eq_of {m m' : Mem} {a b : Addr} {L : Nat}
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i)) : bytesAt m a L = bytesAt m' b L := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem n2 {p : Params} (hp : Sets p) : 4 * (p.n / 2) = 2 * p.n ∧ p.n ≤ 32 := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem publicKey_wp {p : Params} (hp : Sets p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  obtain ⟨hw, hn⟩ := n2 hp
  have hsk : p.skLen = 4 * p.n := rfl
  have hpk : p.pkLen = 2 * p.n := rfl
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hdst : Region.Sub ⟨pkA σ, 4 * (p.n / 2)⟩ ⟨pkA σ, p.pkLen⟩ := Region.sub_prefix (by omega)
  have hsrc : Region.Sub ⟨skA σ + BitVec.ofNat 64 (2 * p.n), 4 * (p.n / 2)⟩ ⟨skA σ, p.skLen⟩ :=
    Offset.sub_base _ (by omega)
  have hin : ∀ i < 2, InRegions (σ.rd ++ σ.wr) (addr (σ.gpr .esp) (4 + 4 * i)) 4 := fun i hi =>
    ⟨_, List.mem_append_left _ (by rw [h.rd]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)),
      Proof.MlKem.X86.arg_contains (n := 2) hi (by have := h.fit; omega)⟩
  simp only [publicKeyBody, List.cons_append, List.nil_append]
  refine wp_ldm (B := σ.gpr .esp) (o := 4) rfl (hin 0 (by decide)) fun s₁ u₁ => ?_
  refine wp_ldm (B := σ.gpr .esp) (o := 8) (by rw [u₁.other _ (by decide)])
    (by rw [u₁.rd, u₁.wr]; exact hin 1 (by decide)) fun s₂ u₂ => ?_
  have e1 : s₂.gpr .ecx = arg σ 0 := by rw [u₂.other _ (by decide), u₁.gpr]; rfl
  have e2 : s₂.gpr .edx = arg σ 1 := by rw [u₂.gpr, u₁.mem]; rfl
  refine (Wots4.copyWords_ok (s := s₂) (t := .edx) (src := .ecx) (d₂ := 0) (d₁ := 2 * p.n) (w := p.n / 2)
    (D := pkA σ) (A := skA σ + BitVec.ofNat 64 (2 * p.n)) (by decide) (by decide) e2 e1
    (fun j hj => by rw [Nat.zero_add]; exact Proof.MlKem.X86.ea_off (by omega))
    (fun j hj => by
      rw [addr, Proof.MlKem.X86.ea_off (by omega), Offset.add_add])
    ⟨_, by rw [u₂.wr, u₁.wr, h.wr]; exact List.mem_singleton_self _,
      by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega⟩
    ⟨_, List.mem_append_left _ (by rw [u₂.rd, u₁.rd, h.rd]; exact List.mem_cons_self ..),
      Offset.contains_base _ (by omega) (by omega)⟩
    ((h.sk_pk.symm.sub_left hdst).sub_right hsrc) (by omega)).mono fun s' c => ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · have : r ≠ .eax := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h₁ : r ≠ .ecx := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h₂ : r ≠ .edx := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [c.gpr r this, u₂.other _ h₂, u₁.other _ h₁]
  · rw [c.frame.readW (r := ⟨(σ.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide),
      u₂.mem, u₁.mem]
    simp only [List.mem_singleton] at hr; subst hr
    exact h.ret_pk.sub_right hdst
  · show bytesAt s'.mem (pkA σ) p.pkLen = (bytesAt σ.mem (skA σ) p.skLen).drop (2 * p.n)
    rw [Proof.MlKem.bytesAt_drop _ _ (by rw [hsk]; omega), hsk, hpk, show 4 * p.n - 2 * p.n = 2 * p.n by omega]
    refine bytesAt_eq_of fun i hi => ?_
    have := c.bytes i (by omega)
    rw [this, u₂.mem, u₁.mem]

/-- The arguments lie apart from the one writable region. -/
theorem argsOut {p : Params} {s : State} (h : PK p s) : ArgsOut 2 s := by
  refine ⟨h.fit, fun r hr => ?_⟩
  rw [h.wr, List.mem_singleton] at hr; subst hr
  exact VG.X86.Taint.frame_disjoint h.fit h.ret_pk h.pk_args.symm

theorem publicKey_taint {p : Params} (hp : Sets p) :
    ∃ hc, (VG.X86.sseTaint.check (argTaint [] (4 + 4 * 2)) (publicKeyBody p) hc).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem publicKey_ct {p : Params} (hp : Sets p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) :=
  Taint.constantTime_of_exists (A := VG.X86.sseTaint) (argTaint [] (4 + 4 * 2))
    (fun _ _ h₁ h₂ hq => agree_argTaint (fun _ h => absurd h List.not_mem_nil) hq.1 (argsOut h₁) (argsOut h₂)
      fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        exacts [hq.2.1, hq.2.2]) (publicKey_taint hp)

theorem publicKey_verified {p : Params} (hp : Sets p) :
    Verified X86.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p X86.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp)

theorem publicKey_nosp (p : Params) : NoSp (publicKeyBody p) := fun i hi => by
  simp only [publicKeyBody, VG.instrs, Copy.copyWords_split, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hi
  rcases hi with (rfl | rfl) | ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> rfl

theorem publicKey_spSafe (p : Params) : (publicKeyBody p : Prog isa).all (fun i => !isa.writesSp i) = true :=
  writesSp_of_noSp (publicKey_nosp p)

/-- The code as emitted never writes `esp` itself. -/
theorem publicKeyFn_spSafe (p : Params) :
    (Impl.SlhDsa.X86.Fn.publicKey p).all (fun i => !isa.writesSp i) = true :=
  scrub_spSafe (publicKey_spSafe p)

/-! The parameter sets, as their registrations name them. -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86.Fn.publicKey shake_128s)
      (publicKeyShake_128sApi.contract X86.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_128sApi)
    { code := publicKeyBody shake_128s
      verified := publicKey_verified (.inl rfl)
      spSafe := publicKey_spSafe _ }

theorem publicKey128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86.Fn.publicKey shake_128f)
      (publicKeyShake_128fApi.contract X86.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_128fApi)
    { code := publicKeyBody shake_128f
      verified := publicKey_verified (.inr (.inl rfl))
      spSafe := publicKey_spSafe _ }

theorem publicKey256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86.Fn.publicKey shake_256s)
      (publicKeyShake_256sApi.contract X86.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_256sApi)
    { code := publicKeyBody shake_256s
      verified := publicKey_verified (.inr (.inr (.inl rfl)))
      spSafe := publicKey_spSafe _ }

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86.Fn.publicKey sha2_128s)
      (publicKeySha2_128sApi.contract X86.abi 0) 0 :=
  verifiedScrubbed (api := publicKeySha2_128sApi)
    { code := publicKeyBody sha2_128s
      verified := publicKey_verified (.inr (.inr (.inr rfl)))
      spSafe := publicKey_spSafe _ }

end VG.Proof.SlhDsa.X86.PublicKey
