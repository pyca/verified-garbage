module

-- separate module: the public key of a private key, which only its registration file uses

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn

/-!
# SLH-DSA on RISC-V: the public key of a private key

`vg_slhdsa_*_public_key(sk = a0, pk = a1)`
(`Impl.SlhDsa.RISCV64.Fn.publicKeyBody`) copies the private key's last `2n`
bytes, `PK.seed ‖ PK.root`, to `pk`, a byte at a time in a loop through `t0`
(`copyLoop`), as both buffers may be at any address. Its timing depends
only on the pointers, and with the caller-saved registers cleared
(`scrubAll`, no stack), it returns without secret residue
(`publicKey128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.PublicKey

open VG VG.RISCV64 VG.RISCV64.Scrub VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Impl.SlhDsa.RISCV64 (copyLoop)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64.Fn (publicKeyBody)

/-- The parameter sets registered on RISC-V. -/
abbrev Sets4 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .a0, p.skLen⟩]
  wr : s.wr = [⟨s.gpr .a1, p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨s.gpr .a0, p.skLen⟩ ⟨s.gpr .a1, p.pkLen⟩
  f_sk : (s.gpr .a0).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .a1).toNat + p.pkLen ≤ 2 ^ 64

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (s.gpr .a1) p.pkLen = (bytesAt s.mem (s.gpr .a0) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩]
  wr := [⟨0x2000, p.pkLen⟩]

theorem pk_implies {p : Params} (hp : Sets4 p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p RISCV64.abi 0) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, h0, h1⟩ := h
    exact ⟨hsp, h0, h1⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with h | h | h | h <;> subst h <;> decide
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; rcases hp with h | h | h | h <;> subst h <;> decide
    sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, RISCV64.abi, VG.RISCV64.argRegs, pkSat]
    have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
    have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
    sig_and_intros
    all_goals first
      | omega
      | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
      | rfl

theorem n4 {p : Params} (hp : Sets4 p) : p.n ≤ 32 := by
  rcases hp with h | h | h | h <;> subst h <;> decide

theorem bytesAt_add (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]

theorem publicKey_wp {p : Params} (hp : Sets4 p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  have hn := n4 hp
  have hsk : p.skLen = 4 * p.n := rfl
  have hpk : p.pkLen = 2 * p.n := rfl
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hn0 : 0 < p.n := by rcases hp with h | h | h | h <;> subst h <;> decide
  unfold publicKeyBody
  refine WP.seq (wp_addi (imm := 2 * p.n) (by omega) fun s₁ u₁ =>
    wp_addi (imm := 2 * p.n) (by omega) fun s₂ u₂ => WP.block_nil ?_)
  have hd : Region.Disjoint ⟨σ.gpr .a1, 2 * p.n⟩ ⟨σ.gpr .a0, 4 * p.n⟩ := by
    have := h.sk_pk.symm; rwa [hsk, hpk] at this
  refine copyLoop_ok (src := .a0) (dst := .a1) (e := .a7) (tmp := .t0) (by decide) (by decide) (by decide)
    (by decide) (A := σ.gpr .a0 + BitVec.ofNat 64 (2 * p.n)) (D := σ.gpr .a1) (n := 2 * p.n) (by omega)
    (by omega) (by rw [u₂.other _ (by decide), u₁.gpr]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₂.gpr, u₁.other _ (by decide)])
    ⟨_, List.mem_append_left _ (by rw [u₂.rd, u₁.rd, h.rd]; exact List.mem_singleton_self _),
      Offset.contains_base _ (by rw [hsk]; omega) (by omega)⟩
    ⟨_, by rw [u₂.wr, u₁.wr, h.wr]; exact List.mem_singleton_self _, by rw [hpk]; exact Region.contains_self _ _⟩
    (hd.sub_right (Offset.sub_base _ (by omega))) fun s' k' _ _ _ v' => ?_
  refine ⟨⟨fun r hr => ?_, by rw [k'.sp, u₂.sp, u₁.sp], ?_⟩, ?_⟩
  · rw [k'.get r (by revert hr; revert r; decide), u₂.other r (by intro hx; subst hx; revert hr; decide),
      u₁.other r (by intro hx; subst hx; revert hr; decide)]
  · rw [k'.get _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · show bytesAt s'.mem (σ.gpr .a1) p.pkLen = (bytesAt σ.mem (σ.gpr .a0) p.skLen).drop (2 * p.n)
    rw [hsk, show 4 * p.n = 2 * p.n + 2 * p.n by omega, bytesAt_add,
      List.drop_left' (by simp [bytesAt]), hpk, v', u₂.mem, u₁.mem]

theorem publicKey_ct {p : Params} (hp : Sets4 p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) := by
  have ha : ∀ s₁ s₂, (pkK p).pre s₁ → (pkK p).pre s₂ → (pkK p).pub s₁ s₂ →
      taint.Agree (Taint.ofRegs [.a0, .a1]) s₁ s₂ := by
    rintro s₁ s₂ - - ⟨hsp, h0, h1⟩
    refine ⟨hsp, fun r hr => ?_⟩
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [h0, h1]
  rcases hp with h | h | h | h <;> subst h <;>
    exact VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.a0, .a1]) ha ⟨_, by taint_decide⟩

theorem publicKey_verified {p : Params} (hp : Sets4 p) :
    Verified RISCV64.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p RISCV64.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp)

theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

theorem publicKeyOut (p : Params) (stack : Nat) :
    PostOut (publicKeyContract p RISCV64.abi stack) ((publicKeySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, pk], _ =>
      simp only [publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (Nat.le_refl _) hb.2
      revert h
      show Spec.Sha3.bytesAt m₁ pk p.pkLen = _ → Spec.Sha3.bytesAt m₂ pk p.pkLen = _
      rw [e]
      exact id

/-! The parameter sets, as their registrations name them. -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.publicKey shake_128s)
      (publicKeyShake_128sApi.contract RISCV64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128sApi)
    { code := publicKeyBody shake_128s, verified := publicKey_verified (.inl rfl) }
    (publicKeyOut _ 0) (show scrubSide (publicKeyBody shake_128s) 0 0 [] = true by lit_decide)

theorem publicKey128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.publicKey shake_128f)
      (publicKeyShake_128fApi.contract RISCV64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128fApi)
    { code := publicKeyBody shake_128f, verified := publicKey_verified (.inr (.inl rfl)) }
    (publicKeyOut _ 0) (show scrubSide (publicKeyBody shake_128f) 0 0 [] = true by lit_decide)

theorem publicKey256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.publicKey shake_256s)
      (publicKeyShake_256sApi.contract RISCV64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_256sApi)
    { code := publicKeyBody shake_256s, verified := publicKey_verified (.inr (.inr (.inl rfl))) }
    (publicKeyOut _ 0) (show scrubSide (publicKeyBody shake_256s) 0 0 [] = true by lit_decide)

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.publicKey sha2_128s)
      (publicKeySha2_128sApi.contract RISCV64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeySha2_128sApi)
    { code := publicKeyBody sha2_128s, verified := publicKey_verified (.inr (.inr (.inr rfl))) }
    (publicKeyOut _ 0) (show scrubSide (publicKeyBody sha2_128s) 0 0 [] = true by lit_decide)

end VG.Proof.SlhDsa.RISCV64.PublicKey
