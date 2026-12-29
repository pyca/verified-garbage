module

-- separate module: key generation, which only its registration files use

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.SlhDsa.Arm.TopLanes
public import VerifiedGarbage.Proof.SlhDsa.Local
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Mid
import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.SlhDsa.Lemmas
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Shake
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# SLH-DSA on ARMv7: key generation, correct

`keygen(seeds = r0, sk = r1, pk = r2, scratch = r3)`
(`Impl.SlhDsa.Arm.Shake.keyGenWith`, with the code `m`) is a block, `m`, a
block, the call of `xmssTree` and a block. The first (`proCode1`) saves the
caller's registers at `oTop`, keeps `scratch`, `sk` and `pk` in `r4`–`r6`
and copies `SK.seed`, `SK.prf` and `PK.seed` to `oKeys` (`pro1_ok`,
`KPro1`). Then `m` puts at `oMid` what the family's `thash4` needs with
`PK.seed` (`MidOk`: nothing for SHAKE, `midOk_shake`; the hash value after
`PK.seed`'s block for SHA2, `midOk_sha2`). The second block (`proCode2`)
writes `PK.seed` and the address of the top layer's tree to every lane
(`Env`) and sets up the arguments of the call (`pro2_ok`, `KPro`). The call
computes the root of the top layer's tree, with no key pair to sign with
(`call_ok`). The last block (`tailCode`) copies the root the call left at
`oMsg` to `PK.root`, the keys out, and restores the caller's registers
(`tail_ok`): `slh_keygen_internal` (Algorithm 18), as `kgK` states it
(`keyGen_wp`), for any implementation of `xmssTree` verified against its
contract. As AArch64's (`Proof/SlhDsa/AArch64/KeyGen.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.KeyGen

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout copyWords saveRegsAt restoreRegsAt movI lea mov)
open VG.Impl.SlhDsa.Arm.Shake (topSaved seedLanes treeLanes writeKeys keysIn)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes Env SkAt xmssContract famOf famOf_shake sha2Mid)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Top

/-! ## The parameter sets -/

/-- What key generation needs of a parameter set. -/
structure KSz (p : Params) : Prop where
  nv : NOk p.n
  sig : p.xmssSigLen ≤ 2432
  enc : encodable (BitVec.ofNat 32 (p.d - 1)) = true
  d : p.d - 1 < 2 ^ 31

/-- The parameter sets on ARMv7. -/
abbrev Set4 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

theorem Set4.sz {p : Params} (hp : Set4 p) : KSz p := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-! ## The contract, as the proof uses it -/

/-- `keyGenContract`'s precondition, a fact at a time. -/
structure KG (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨State.addr (s.gpr .r0), 3 * p.n⟩]
  wr : s.wr = [⟨State.addr (s.gpr .r1), p.skLen⟩, ⟨State.addr (s.gpr .r2), p.pkLen⟩,
    ⟨State.addr (s.gpr .r3), scratchLen⟩]
  d_seed_sk : Region.Disjoint ⟨State.addr (s.gpr .r0), 3 * p.n⟩ ⟨State.addr (s.gpr .r1), p.skLen⟩
  d_seed_pk : Region.Disjoint ⟨State.addr (s.gpr .r0), 3 * p.n⟩ ⟨State.addr (s.gpr .r2), p.pkLen⟩
  d_seed_scr : Region.Disjoint ⟨State.addr (s.gpr .r0), 3 * p.n⟩ ⟨State.addr (s.gpr .r3), scratchLen⟩
  d_sk_pk : Region.Disjoint ⟨State.addr (s.gpr .r1), p.skLen⟩ ⟨State.addr (s.gpr .r2), p.pkLen⟩
  d_sk_scr : Region.Disjoint ⟨State.addr (s.gpr .r1), p.skLen⟩ ⟨State.addr (s.gpr .r3), scratchLen⟩
  d_pk_scr : Region.Disjoint ⟨State.addr (s.gpr .r2), p.pkLen⟩ ⟨State.addr (s.gpr .r3), scratchLen⟩
  f_seed : (s.gpr .r0).toNat + 3 * p.n ≤ 2 ^ 32
  f_sk : (s.gpr .r1).toNat + p.skLen ≤ 2 ^ 32
  f_pk : (s.gpr .r2).toNat + p.pkLen ≤ 2 ^ 32
  f_scr : (s.gpr .r3).toNat + scratchLen ≤ 2 ^ 32

/-- The keys of `slh_keygen_internal` of the seeds at `r0`. -/
abbrev kgOut (p : Params) (s : State) : List Byte × List Byte :=
  let x := bytesAt s.mem (State.addr (s.gpr .r0)) (3 * p.n)
  keyGenInternal p (chunk x p.n 0) (chunk x p.n 1) (chunk x p.n 2)

def kgK (p : Params) : Contract isa where
  pre s := KG p s
  post s s' := (bytesAt s'.mem (State.addr (s.gpr .r1)) p.skLen, bytesAt s'.mem (State.addr (s.gpr .r2)) p.pkLen) =
    kgOut p s
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.sp = s₂.sp

/-! ## Bytes -/

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))

/-- String `z` of the `c` strings of `n` bytes at `a`. -/
theorem chunk_bytesAt (m : Mem) (a : Addr) {n z c : Nat} (hz : z < c) :
    chunk (bytesAt m a (c * n)) n z = bytesAt m (a + BitVec.ofNat 64 (n * z)) n := by
  have hl : (chunk (bytesAt m a (c * n)) n z).length = n := by
    simp only [chunk, List.length_take, List.length_drop, bytesAt, List.length_map, List.length_range]
    have : n ≤ c * n - n * z := by
      rw [Nat.mul_comm n z, ← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left n (by omega_using [hz])
    omega_using [this]
  apply List.ext_getElem (by rw [hl]; simp [bytesAt])
  intro i h₁ h₂
  have hi : i < n := by rw [hl] at h₁; exact h₁
  have hzn : n * z + i < c * n := by
    have : n * z + n ≤ c * n := by rw [Nat.mul_comm c n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left n hz
    omega_using [this, hi]
  simp only [chunk, List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytesAt_four (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (4 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n ++
      bytesAt m (a + BitVec.ofNat 64 (n * 2)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 3)) n := by
  rw [show 4 * n = n + (n + (n + n)) by omega_using [], bytesAt_add, bytesAt_add, bytesAt_add]
  simp only [ofNat_add', List.append_assoc, Nat.mul_zero, Nat.mul_one, BitVec.add_zero]
  rw [show n + n = n * 2 by omega_using [], show n * 2 + n = n * 3 by omega_using []]

theorem bytesAt_two (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (2 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n := by
  rw [show 2 * n = n + n by omega_using [], bytesAt_add]
  simp only [Nat.mul_zero, Nat.mul_one, BitVec.add_zero]

/-! ## The prologue -/

/-- The first block of `keyGen`: the saved registers, the arguments kept and
the keys. -/
abbrev proCode1 (p : Params) : List Instr :=
  saveRegsAt Layout.oTop .r3 topSaved ++ [mov .r4 .r3, mov .r5 .r1, mov .r6 .r2] ++ keysIn p 3 .r0

/-- The block after `m`: the lanes and the arguments of the call. -/
abbrev proCode2 (p : Params) : Prog isa := Impl.SlhDsa.Arm.Shake.keyArgs p

/-- The last block of `keyGen`. -/
abbrev tailCode (p : Params) : List Instr :=
  copyWords .r4 Layout.oPkRoot .r4 Layout.oMsg (p.n / 4) ++ writeKeys p ++ restoreRegsAt Layout.oTop topSaved

theorem keyGenWith_eq (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (m : Prog isa) :
    Impl.SlhDsa.Arm.Shake.keyGenWith p f m =
      .seq (.block (proCode1 p)) (.seq m (.seq (proCode2 p)
        (.seq (.call f.xmssName (Impl.SlhDsa.Arm.Shake.xmssCode p f)) (.block (tailCode p))))) := rfl

/-- After the first block, from the entry `σ` with `scratch = S` and `seeds = X`. -/
structure KPro1 (p : Params) (σ : State) (S X : BitVec 32) (s : State) : Prop where
  r4 : s.gpr .r4 = S
  r5 : s.gpr .r5 = σ.gpr .r1
  r6 : s.gpr .r6 = σ.gpr .r2
  sp : s.sp = σ.sp
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  saved : TopSaved s.mem S σ
  keys : ∀ c < 3, bytesAt s.mem (at' S (Layout.oKeys + 32 * c)) p.n = bytesAt σ.mem (at' X (p.n * c)) p.n

/-- What `m` must leave, from a state after the first block: what that
block left, and what `thash4` needs at `oMid` with `PK.seed`. -/
abbrev MPost (p : Params) (σ : State) (t : State) : Prop :=
  KPro1 p σ (σ.gpr .r3) (σ.gpr .r0) t ∧
    (famOf p).Mid (bytesAt t.mem (at' (σ.gpr .r3) Layout.oMid) 32) (bytesAt σ.mem (at' (σ.gpr .r0) (p.n * 2)) p.n)

/-- What key generation needs of the code `m` it runs once the keys are at
`oKeys` (`Shake.keyGenWith`): that it leaves `MPost`, in constant time from
`scratch`, without frames. -/
structure MidOk (p : Params) (m : Prog isa) : Prop where
  ok : ∀ σ s, KG p σ → KPro1 p σ (σ.gpr .r3) (σ.gpr .r0) s → WP isa m s (MPost p σ)
  ct : ∀ σ₁ σ₂, KG p σ₁ → KG p σ₂ → σ₁.gpr .r3 = σ₂.gpr .r3 →
    RelCT isa (fun a b => KPro1 p σ₁ (σ₁.gpr .r3) (σ₁.gpr .r0) a ∧ KPro1 p σ₂ (σ₂.gpr .r3) (σ₂.gpr .r0) b) m
      fun _ _ => True
  noFrames : m.noFrames = true
  fp : noFp m = true

/-- After the prologue, from the entry `σ` with `scratch = S` and `seeds = X`. -/
structure KPro (p : Params) (σ : State) (S X : BitVec 32) (s : State) : Prop where
  r4 : s.gpr .r4 = S
  r5 : s.gpr .r5 = σ.gpr .r1
  r6 : s.gpr .r6 = σ.gpr .r2
  r0 : s.gpr .r0 = S
  r1 : s.gpr .r1 = BitVec.ofNat 32 (2 ^ 31 - 1)
  r2 : s.gpr .r2 = S + BitVec.ofNat 32 Layout.oSigTmp
  sp : s.sp = σ.sp
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  saved : TopSaved s.mem S σ
  keys : ∀ c < 3, bytesAt s.mem (at' S (Layout.oKeys + 32 * c)) p.n = bytesAt σ.mem (at' X (p.n * c)) p.n
  env : Env p s.mem S (bytesAt σ.mem (at' X (p.n * 2)) p.n) (Proof.SlhDsa.layerTree (p.d - 1) 0)

theorem pro1_ok {p : Params} (hz : KSz p) {σ : State} (hK : KG p σ) :
    WP isa (.block (proCode1 p)) σ (KPro1 p σ (σ.gpr .r3) (σ.gpr .r0)) := by
  have hn := hz.nv
  have hn32 := hn.le
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .r3 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .r0 = X := ⟨_, rfl⟩
  rw [hS, hX]
  have fS : S.toNat + scratchLen ≤ 2 ^ 32 := hS ▸ hK.f_scr
  have fX : X.toNat + 3 * p.n ≤ 2 ^ 32 := hX ▸ hK.f_seed
  have hw : (⟨State.addr S, scratchLen⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp
  have hr : (⟨State.addr X, 3 * p.n⟩ : Region) ∈ σ.rd := by rw [hK.rd, hX]; simp
  have hdis : Region.Disjoint ⟨State.addr X, 3 * p.n⟩ ⟨State.addr S, scratchLen⟩ := by
    rw [← hX, ← hS]; exact hK.d_seed_scr
  simp only [proCode1, List.append_assoc]
  refine wp_app (saveTop_ok hS hw fS) fun s₁ ⟨g₁, k₁, sv₁, f₁⟩ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_movr fun s₂ u₂ => wp_movr fun s₃ u₃ => wp_movr fun s₄ u₄ => ?_
  have h4₄ : s₄.gpr .r4 = S := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁, hS]
  have hX₄ : s₄.gpr .r0 = X := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁, hX]
  have hm₄ : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  have k₄ : Keep σ s₄ := k₁.trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))
  have hs₄ : Scr s₄ S := ⟨h4₄, by rw [k₄.wr]; exact hw, fS⟩
  have hr₄ : InRegions (s₄.rd ++ s₄.wr) (State.addr X) (p.n * 3) :=
    ⟨_, List.mem_append_left _ (by rw [k₄.rd]; exact hr), by rw [Nat.mul_comm]; exact Region.contains_self _ _⟩
  have dK : Region.Disjoint ⟨State.addr X, p.n * 3⟩ ⟨at' S Layout.oKeys, 32 * 3⟩ := by
    rw [Nat.mul_comm]; exact hdis.sub_right (Scr.sub S (by rw [oKeys_eq]; omega_using []))
  rw [← List.append_nil (keysIn p 3 .r0)]
  refine wp_app (keysIn_ok hn (c := 3) (by decide) (src := .r0) (by decide) hs₄ hX₄ hr₄
    (by omega_using [fX]) dK) fun s₅ i₅ => WP.block_nil ?_
  -- the seeds, as on entry
  have hX₀ : ∀ c < 3, bytesAt s₄.mem (at' X (p.n * c)) p.n = bytesAt σ.mem (at' X (p.n * c)) p.n := fun c hc => by
    have h3 : p.n * c + p.n ≤ 3 * p.n := by have := mul_le_of_lt (n := p.n) hc; rw [Nat.mul_comm 3]; exact this
    have dX : Region.Disjoint ⟨at' X (p.n * c), p.n⟩ ⟨at' S Layout.oTop, 32⟩ :=
      (hdis.sub_left (Offset.sub_base _ h3)).sub_right (Scr.sub S (by rw [oTop_eq]; omega_using []))
    rw [hm₄, bytesAt_frame f₁ (disj_one dX) (by omega_using [hn32])]
  have k₅ : Keep σ s₅ := k₄.trans i₅.keep
  refine ⟨by rw [i₅.gpr _ (by decide), h4₄], ?_, ?_, k₅.sp, k₅.rd, k₅.wr, ?_, fun c hc => ?_⟩
  · rw [i₅.gpr _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁]
  · rw [i₅.gpr _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁]
  · have dTK : Region.Disjoint ⟨at' S Layout.oTop, 32⟩ ⟨at' S Layout.oKeys, 32 * 3⟩ :=
      Offset.disjoint _ (by rw [oTop_eq, oKeys_eq]; omega_using []) (by rw [oTop_eq]; omega_using [])
        (by rw [oKeys_eq]; omega_using [])
    exact sv₁.frame (by rw [← hm₄]; exact i₅.frame) (disj_one dTK)
  · rw [i₅.keys c hc, hX₀ c hc]

theorem pro2_ok {p : Params} (hz : KSz p) {σ s : State} (hK : KG p σ) (h : MPost p σ s) :
    WP isa (proCode2 p) s (KPro p σ (σ.gpr .r3) (σ.gpr .r0)) := by
  have hn := hz.nv
  have hn32 := hn.le
  obtain ⟨h₁, hmid⟩ := h
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .r3 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .r0 = X := ⟨_, rfl⟩
  rw [hS, hX] at h₁ hmid ⊢
  have fS : S.toNat + scratchLen ≤ 2 ^ 32 := hS ▸ hK.f_scr
  have hw : (⟨State.addr S, scratchLen⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp
  have hs₅ : Scr s S := ⟨h₁.r4, by rw [h₁.wr]; exact hw, fS⟩
  simp only [proCode2, Impl.SlhDsa.Arm.Shake.keyArgs]
  refine WP.seq (WP.mono (seedLanes_ok hn hs₅) fun s₆ i₆ => ?_)
  refine WP.seq (wp_mov (eval_imm hz.enc) fun s₇ u₇ => wp_mov (eval_imm (by decide)) fun s₈ u₈ => WP.block_nil ?_)
  have hs₈ : Scr s₈ S := hs₅.kp (by rw [u₈.other _ (by decide), u₇.other _ (by decide),
    i₆.gpr _ (by decide) (by decide) (by decide) (by decide)]) (i₆.keep.trans (Kp.of ((upd_keep u₇).trans (upd_keep u₈))))
  have h7 : (s₈.gpr .r7).toNat = p.d - 1 := by
    rw [u₈.other _ (by decide), u₇.gpr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hz.d])]
  have h8 : (s₈.gpr .r8).toNat = 0 := by rw [u₈.gpr]; rfl
  refine WP.seq (WP.mono (treeLanes_ok hn (layer := .r7) (hi := .r8) (lo := .r8) (by decide) (by decide) (by decide) hs₈)
    fun s₉ t₉ => ?_)
  rw [h7, h8, Nat.zero_mul, Nat.zero_add] at t₉
  refine wp_movr fun s₁₀ u₁₀ => movI_ok fun s₁₁ u₁₁ => ?_
  rw [← List.append_nil (lea .r2 .r4 Layout.oSigTmp)]
  refine lea_ok (.inl (by decide)) fun s₁₂ u₁₂ => WP.block_nil ?_
  have h4₉ : s₉.gpr .r4 = S := by
    rw [t₉.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs₈.r4]
  have h4₁₁ : s₁₁.gpr .r4 = S := by rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), h4₉]
  have hm : s₁₂.mem = s₉.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem]
  have hm₈ : s₈.mem = s₆.mem := by rw [u₈.mem, u₇.mem]
  have k₁₂ : Kp s s₁₂ := i₆.keep.trans ((Kp.of ((upd_keep u₇).trans (upd_keep u₈))).trans
    (t₉.keep.trans (Kp.of ((upd_keep u₁₀).trans ((upd_keep u₁₁).trans (upd_keep u₁₂))))))
  -- what is below the lanes is kept by the copies of `PK.seed` and the addresses
  have hlow : ∀ {o l : Nat}, o + l ≤ Layout.oA →
      bytesAt s₁₂.mem (at' S o) l = bytesAt s.mem (at' S o) l := fun {o l} h => by
    rw [hm, bytesAt_frame t₉.frame (adrsRegions_disj hn32 S h) (by rw [oA_eq] at h; omega_using [h]), hm₈,
      bytesAt_frame i₆.frame (seedRegions_disj hn32 S h) (by rw [oA_eq] at h; omega_using [h])]
  have hpk : bytesAt s.mem (at' S Layout.oPkSeed) p.n = bytesAt σ.mem (at' X (p.n * 2)) p.n := h₁.keys 2 (by decide)
  refine ⟨by rw [u₁₂.other _ (by decide), h4₁₁], ?_, ?_, by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide),
    u₁₀.gpr, h4₉], by rw [u₁₂.other _ (by decide), u₁₁.gpr], by rw [u₁₂.gpr, h4₁₁], by rw [k₁₂.sp, h₁.sp],
    by rw [k₁₂.rd, h₁.rd], by rw [k₁₂.wr, h₁.wr], ?_,
    fun c hc => by rw [hlow (by rw [oKeys_eq, oA_eq]; omega_using [hc, hn32]), h₁.keys c hc], ?_⟩
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      t₉.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), i₆.gpr _ (by decide) (by decide) (by decide) (by decide), h₁.r5]
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      t₉.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), i₆.gpr _ (by decide) (by decide) (by decide) (by decide), h₁.r6]
  · rw [hm]
    have e2 := h₁.saved.frame i₆.frame (seedRegions_disj hn32 S (by rw [oTop_eq, oA_eq]; omega_using []))
    exact e2.frame (by rw [← hm₈]; exact t₉.frame) (adrsRegions_disj hn32 S (by rw [oTop_eq, oA_eq]; omega_using []))
  · rw [hm]
    refine env_of hn (m₁ := s₆.mem) (fun k hk => ?_) ?_ (by rw [← hm₈]; exact t₉.frame) t₉.lanes
    · rw [(i₆.lanes k hk).1, (i₆.lanes k hk).2, hpk]
      exact ⟨rfl, rfl⟩
    · rw [bytesAt_frame i₆.frame (seedRegions_disj hn32 S (by simp only [Layout.oMid, oA_eq]; omega_using []))
        (by decide)]
      exact hmid

/-! ## The call of `xmssTree` -/

/-- The regions of the call: `scratch` and the signature it discards. -/
abbrev callW (p : Params) (S : BitVec 32) : List Region :=
  [⟨State.addr S, scratchLen⟩, ⟨at' S Layout.oSigTmp, p.xmssSigLen⟩]

theorem call_pre {p : Params} (hz : KSz p) {σ u : State} {S X : BitVec 32} (hK : KG p σ)
    (hS : σ.gpr .r3 = S) (hu : KPro p σ S X u) :
    (xmssContract p).pre (u.callEntry.withRegions [] (callW p S)) ∧
      Covers ([] ++ callW p S) (u.rd ++ u.wr) ∧ Covers (callW p S) u.wr := by
  have fS : S.toNat + 65536 ≤ 2 ^ 32 := hS ▸ hK.f_scr
  have hL := hz.sig
  have hl : S.toNat + Layout.oSigTmp < 2 ^ 32 := by rw [oSigTmp_eq]; omega_using [fS]
  have h0 : (u.callEntry.withRegions [] (callW p S)).gpr .r0 = S := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hu.r0]
  have h1 : (u.callEntry.withRegions [] (callW p S)).gpr .r1 = BitVec.ofNat 32 (2 ^ 31 - 1) := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hu.r1]
  have h2 : State.addr ((u.callEntry.withRegions [] (callW p S)).gpr .r2) = at' S Layout.oSigTmp := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hu.r2, addr_at' hl]
  have hcov : Covers (callW p S) u.wr := by
    rw [hu.wr, hK.wr, hS]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hm : (⟨State.addr S, scratchLen⟩ : Region) ∈ [⟨State.addr (σ.gpr .r1), p.skLen⟩,
        ⟨State.addr (σ.gpr .r2), p.pkLen⟩, ⟨State.addr S, scratchLen⟩] :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases hr with rfl | rfl
    · refine ⟨_, hm, 0, ?_, ?_⟩
      · show State.addr S = State.addr S + BitVec.ofNat 64 0
        simp only [BitVec.add_zero]
      · show 0 + scratchLen ≤ scratchLen
        rw [Nat.zero_add]
    · exact ⟨_, hm, Layout.oSigTmp, rfl, by
        show Layout.oSigTmp + p.xmssSigLen ≤ scratchLen; rw [scratchLen_eq, oSigTmp_eq]; omega_using [hL]⟩
  refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ⟨bytesAt σ.mem (at' X (p.n * 2)) p.n, Proof.SlhDsa.layerTree (p.d - 1) 0, ?_⟩, ?_⟩,
    by rw [List.nil_append]; exact Covers.right hcov, hcov⟩
  · rw [State.withRegions_wr, h0, h2]
  · rw [h0]; exact hS ▸ hK.f_scr
  · show (State.addr ((u.callEntry.withRegions [] (callW p S)).gpr .r2)).toNat + p.xmssSigLen ≤ 2 ^ 32
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hu.r2, addr_toNat, toNat_lea hl, oSigTmp_eq]
    omega_using [fS, hL]
  · rw [h2, h0]
    exact Offset.disjoint_base _ (Nat.le_refl _) (by rw [oSigTmp_eq]; omega_using [hL])
  · rw [State.withRegions_mem, State.callEntry_mem, h0]; exact hu.env
  · rw [h1, BitVec.toNat_ofNat]; omega_using []

/-- After the call, from the entry `σ`. -/
structure After (p : Params) (σ : State) (S X : BitVec 32) (w : State) : Prop where
  r4 : w.gpr .r4 = S
  r5 : w.gpr .r5 = σ.gpr .r1
  r6 : w.gpr .r6 = σ.gpr .r2
  sp : w.sp = σ.sp
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  saved : TopSaved w.mem S σ
  keys : ∀ c < 3, bytesAt w.mem (at' S (Layout.oKeys + 32 * c)) p.n = bytesAt σ.mem (at' X (p.n * c)) p.n
  root : bytesAt w.mem (at' S Layout.oMsg) p.n =
    xmssNode p (bytesAt σ.mem (at' X (p.n * 0)) p.n) 0 p.hp (bytesAt σ.mem (at' X (p.n * 2)) p.n)
      (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0))

/-- The call of `xmssTree`, for any implementation verified against its
contract: the root of the top layer's tree at `oMsg`, what is above `oTop`
and below the digits kept. -/
theorem call_ok {p : Params} (hz : KSz p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    {σ u : State} {S X : BitVec 32} (hK : KG p σ) (hS : σ.gpr .r3 = S) (hu : KPro p σ S X u) :
    WP isa (.call f.xmssName (Impl.SlhDsa.Arm.Shake.xmssCode p f)) u (After p σ S X) := by
  have hn32 := hz.nv.le
  have hL := hz.sig
  obtain ⟨hpre, hc, hw⟩ := call_pre hz hK hS hu
  refine WP.callCalls hx.1 hpre hc hw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) hxn
  have fS : S.toNat + 65536 ≤ 2 ^ 32 := hS ▸ hK.f_scr
  have hl : S.toNat + Layout.oSigTmp < 2 ^ 32 := by rw [oSigTmp_eq]; omega_using [fS]
  simp only [xmssContract, State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr] at hpost
  rw [State.callEntry_gpr u (r := .r0) (by decide), State.callEntry_gpr u (r := .r2) (by decide), hu.r0, hu.r2,
    addr_at' hl] at hpost
  obtain ⟨-, hroot, -, hF⟩ := hpost _ _ (bytesAt σ.mem (at' X (p.n * 0)) p.n) hu.env (hu.keys 0 (by decide))
  have hkd : ∀ {o l : Nat}, Layout.oTop ≤ o → o + l ≤ Layout.oDigits →
      ∀ r ∈ changes p S ++ [⟨at' S Layout.oSigTmp, p.xmssSigLen⟩], Region.Disjoint ⟨at' S o, l⟩ r :=
    fun {o l} h₁ h₂ r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact top_disj hn32 S (.inl ⟨h₁, h₂⟩) r hr
      · simp only [List.mem_singleton] at hr; subst hr
        rw [oDigits_eq] at h₂
        exact Offset.disjoint _ (by rw [oSigTmp_eq]; omega_using [h₂]) (by omega_using [h₂])
          (by rw [oSigTmp_eq]; omega_using [hL])
  have hp : ∀ r ∈ preserved, r ≠ .lr → s'.gpr r = u.gpr r := hpres
  refine ⟨by rw [hp _ (by decide) (by decide), hu.r4], by rw [hp _ (by decide) (by decide), hu.r5],
    by rw [hp _ (by decide) (by decide), hu.r6], by rw [hsp, hu.sp], by rw [hrd, hu.rd], by rw [hwr, hu.wr],
    hu.saved.frame hF (hkd (by rw [oTop_eq]) (by rw [oTop_eq, oDigits_eq]; omega_using [])), fun c hc => ?_, hroot⟩
  rw [bytesAt_frame hF (hkd (by rw [oKeys_eq, oTop_eq]; omega_using [])
    (by rw [oKeys_eq, oDigits_eq]; omega_using [hc, hn32])) (by omega_using [hn32])]
  exact hu.keys c hc

/-! ## The tail -/

/-- After the copies of the first `c` of `C` pieces of `n` bytes from
`scratch + o + 32 i` to `D`. -/
structure OutPost (n C c : Nat) (S D : BitVec 32) (o : Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → s'.gpr r = s.gpr r
  keep : Keep s s'
  bytes : ∀ i < c, bytesAt s'.mem (State.addr D + BitVec.ofNat 64 (n * i)) n = bytesAt s.mem (at' S (o + 32 * i)) n
  frame : Frame [⟨State.addr D, n * C⟩] s.mem s'.mem

/-- The `C ≤ 4` pieces of `n` bytes at `scratch + o + 32 i` to `dst + n i`. -/
theorem copyOut_ok {n : Nat} (hn : NOk n) {C : Nat} (hC : C ≤ 4) {dst : Reg} (hd : dst ≠ .r12) {s : State}
    {S D : BitVec 32} (hs : Scr s S) (hD : s.gpr dst = D) {o : Nat} (ho : o + 32 * C ≤ 4096)
    (hw : InRegions s.wr (State.addr D) (n * C)) (hfd : D.toNat + n * C ≤ 2 ^ 32)
    (hdis : Region.Disjoint ⟨State.addr D, n * C⟩ ⟨at' S o, 32 * C⟩) :
    WP isa (.block ((List.range C).flatMap fun c => copyWords dst (n * c) .r4 (o + 32 * c) (n / 4))) s
      (OutPost n C C S D o s) := by
  have hn32 := hn.le
  have h4 := hn.four
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  have hnC : n * C ≤ 128 := Nat.mul_le_mul hn32 hC
  refine wp_range_flatMap (P := fun j t => OutPost n C j S D o s t) C
    ⟨fun _ _ => rfl, Keep.refl _, fun j hj => absurd hj (Nat.not_lt_zero _), Frame.refl _ _⟩ fun j hj t ht => ?_
  have hnj := mul_le_of_lt (n := n) hj
  have ht4 : t.gpr .r4 = S := by rw [ht.gpr _ (by decide), hs.r4]
  have htD : t.gpr dst = D := by rw [ht.gpr _ hd, hD]
  have hst : Scr t S := hs.keep (ht.gpr _ (by decide)) ht.keep
  have sD : Region.Sub ⟨State.addr D + BitVec.ofNat 64 (n * j), n⟩ ⟨State.addr D, n * C⟩ := Offset.sub_base _ hnj
  have sS : Region.Sub ⟨at' S (o + 32 * j), n⟩ ⟨at' S o, 32 * C⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [hn32, hj])
  have hSt : bytesAt t.mem (at' S (o + 32 * j)) n = bytesAt s.mem (at' S (o + 32 * j)) n :=
    bytesAt_frame ht.frame (disj_one (hdis.sub_left sD |>.sub_right sS |>.symm |> fun h => by
      exact (hdis.symm.sub_left sS))) (by omega_using [hn32])
  refine WP.mono (copyWords_ok (s := t) (t := dst) (sr := .r4) (d₂ := n * j) (d₁ := o + 32 * j)
    (w := n / 4) hd (by decide) (by omega_using [h4, hn32, hj, hC, ho]) (by omega_using [h4, hnj, hnC])
    (by rw [ht4]; omega_using [h4, hn32, hj, hC, hf, ho]) (by rw [htD]; omega_using [h4, hnj, hfd])
    (by rw [ht4, h4]; exact hst.rdIn (by omega_using [hn32, hj, hC, ho]))
    (by rw [htD, h4, ht.keep.wr]; exact inRegions_off hw hnj)
    (by rw [ht4, htD, h4]; exact (hdis.sub_left sD).sub_right sS)) fun t₁ c₁ => ?_
  rw [ht4, htD, h4] at c₁
  refine ⟨fun r hr => by rw [c₁.gpr r hr hr, ht.gpr r hr], ht.keep.trans c₁.keep, fun i hi => ?_,
    ht.frame.trans (frame_in c₁.frame (List.mem_singleton_self _) sD)⟩
  by_cases e : i = j
  · subst e; rw [copy_bytesAt c₁, hSt]
  · have hi' : i < j := by omega_using [hi, e]
    have hni := mul_le_of_lt (n := n) hi'
    rw [bytesAt_frame c₁.frame (disj_one (Offset.disjoint _ (.inl hni) (by omega_using [hni, hnj, hnC])
      (by omega_using [hnj, hnC]))) (by omega_using [hn32])]
    exact ht.bytes i hi'

/-- After the tail, from the state `w` after the call. -/
structure KTail (p : Params) (σ w : State) (S SK PK : BitVec 32) (t : State) : Prop where
  sp : t.sp = w.sp
  cs : ∀ r ∈ preserved, r ≠ .r11 → t.gpr r = σ.gpr r
  sk : bytesAt t.mem (State.addr SK) (4 * p.n) = bytesAt w.mem (at' S (Layout.oKeys + 32 * 0)) p.n ++
    bytesAt w.mem (at' S (Layout.oKeys + 32 * 1)) p.n ++ bytesAt w.mem (at' S (Layout.oKeys + 32 * 2)) p.n ++
    bytesAt w.mem (at' S Layout.oMsg) p.n
  pk : bytesAt t.mem (State.addr PK) (2 * p.n) = bytesAt w.mem (at' S (Layout.oKeys + 32 * 2)) p.n ++
    bytesAt w.mem (at' S Layout.oMsg) p.n

theorem tail_ok {p : Params} (hn : NOk p.n) {σ w : State} {S SK PK : BitVec 32} (hs : Scr w S)
    (h5 : w.gpr .r5 = SK) (h6 : w.gpr .r6 = PK)
    (hsk : (⟨State.addr SK, 4 * p.n⟩ : Region) ∈ w.wr) (hpk : (⟨State.addr PK, 2 * p.n⟩ : Region) ∈ w.wr)
    (fsk : SK.toNat + 4 * p.n ≤ 2 ^ 32) (fpk : PK.toNat + 2 * p.n ≤ 2 ^ 32)
    (dsk : Region.Disjoint ⟨State.addr SK, 4 * p.n⟩ ⟨State.addr S, scratchLen⟩)
    (dpk : Region.Disjoint ⟨State.addr PK, 2 * p.n⟩ ⟨State.addr S, scratchLen⟩)
    (dskpk : Region.Disjoint ⟨State.addr SK, 4 * p.n⟩ ⟨State.addr PK, 2 * p.n⟩)
    (hsv : TopSaved w.mem S σ) :
    WP isa (.block (tailCode p)) w (KTail p σ w S SK PK) := by
  have hn32 := hn.le
  have h4 := hn.four
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  simp only [tailCode, writeKeys, List.append_assoc]
  -- the root to `PK.root`
  have dR : Region.Disjoint ⟨at' S Layout.oPkRoot, p.n⟩ ⟨at' S Layout.oMsg, p.n⟩ :=
    Offset.disjoint _ (by rw [oPkRoot_eq, oMsg_eq]; omega_using [hn32]) (by rw [oPkRoot_eq]; omega_using [hn32])
      (by rw [oMsg_eq]; omega_using [hn32])
  refine wp_app (copyWords_ok (s := w) (t := .r4) (sr := .r4) (d₂ := Layout.oPkRoot) (d₁ := Layout.oMsg)
    (w := p.n / 4) (by decide) (by decide) (by rw [oMsg_eq]; omega_using [h4, hn32])
    (by rw [oPkRoot_eq]; omega_using [h4, hn32]) (by rw [hs.r4, oMsg_eq]; omega_using [h4, hn32, hf])
    (by rw [hs.r4, oPkRoot_eq]; omega_using [h4, hn32, hf])
    (by rw [hs.r4, h4]; exact hs.rdIn (by rw [oMsg_eq]; omega_using [hn32]))
    (by rw [hs.r4, h4]; exact hs.wrIn (by rw [oPkRoot_eq]; omega_using [hn32]))
    (by rw [hs.r4, h4]; exact dR)) fun w₁ c₁ => ?_
  rw [hs.r4, h4] at c₁
  have hs₁ : Scr w₁ S := hs.keep (c₁.gpr _ (by decide) (by decide)) c₁.keep
  -- the private key
  have sub : ∀ {o l : Nat}, o + l ≤ 65536 → Region.Sub ⟨at' S o, l⟩ ⟨State.addr S, scratchLen⟩ := Scr.sub S
  refine wp_app (copyOut_ok hn (C := 4) (by decide) (dst := .r5) (by decide) hs₁ (D := SK)
    (by rw [c₁.gpr _ (by decide) (by decide), h5]) (o := Layout.oKeys) (by rw [oKeys_eq]; omega_using [])
    (by rw [c₁.keep.wr]; exact ⟨_, hsk, by rw [Nat.mul_comm]; exact Region.contains_self _ _⟩)
    (by rw [Nat.mul_comm]; exact fsk) (by rw [Nat.mul_comm]; exact dsk.sub_right (sub (by rw [oKeys_eq]; omega_using []))))
    fun w₂ o₂ => ?_
  have hs₂ : Scr w₂ S := hs₁.keep (o₂.gpr _ (by decide)) o₂.keep
  -- the public key
  refine wp_app (copyOut_ok hn (C := 2) (by decide) (dst := .r6) (by decide) hs₂ (D := PK)
    (by rw [o₂.gpr _ (by decide), c₁.gpr _ (by decide) (by decide), h6]) (o := Layout.oKeys + 64)
    (by rw [oKeys_eq]; omega_using [])
    (by rw [o₂.keep.wr, c₁.keep.wr]; exact ⟨_, hpk, by rw [Nat.mul_comm]; exact Region.contains_self _ _⟩)
    (by rw [Nat.mul_comm]; exact fpk) (by rw [Nat.mul_comm]; exact dpk.sub_right (sub (by rw [oKeys_eq]; omega_using []))))
    fun w₃ o₃ => ?_
  have hs₃ : Scr w₃ S := hs₂.keep (o₃.gpr _ (by decide)) o₃.keep
  -- the saved registers are kept
  have hT : ∀ r ∈ [(⟨at' S Layout.oPkRoot, 4 * (p.n / 4)⟩ : Region)],
      Region.Disjoint ⟨at' S Layout.oTop, 32⟩ r := by
    rw [h4]; exact disj_one (Offset.disjoint _ (by rw [oTop_eq, oPkRoot_eq]; omega_using [])
      (by rw [oTop_eq]; omega_using []) (by rw [oPkRoot_eq]; omega_using [hn32]))
  have hsv₃ : TopSaved w₃.mem S σ :=
    ((hsv.frame c₁.frame (by rw [← h4]; exact hT)).frame o₂.frame
      (disj_one (by rw [Nat.mul_comm]; exact (dsk.sub_right (sub (by rw [oTop_eq]; omega_using []))).symm))).frame
      o₃.frame (disj_one (by rw [Nat.mul_comm]; exact (dpk.sub_right (sub (by rw [oTop_eq]; omega_using []))).symm))
  refine WP.mono (restoreTop_ok hs₃ hsv₃) fun t ⟨cs, _, hm, kt⟩ => ⟨by
    rw [kt.sp, o₃.keep.sp, o₂.keep.sp, c₁.keep.sp], cs, ?_, ?_⟩
  · -- the scratch's bytes are kept by the copies out
    have hk₁ : ∀ c < 3, bytesAt w₁.mem (at' S (Layout.oKeys + 32 * c)) p.n =
        bytesAt w.mem (at' S (Layout.oKeys + 32 * c)) p.n := fun c hc =>
      bytesAt_frame c₁.frame (disj_one (Offset.disjoint _ (by rw [oKeys_eq, oPkRoot_eq]; omega_using [hc, hn32])
        (by rw [oKeys_eq]; omega_using [hc, hn32]) (by rw [oPkRoot_eq]; omega_using [hn32]))) (by omega_using [hn32])
    have hsk4 : ∀ c < 4, bytesAt t.mem (State.addr SK + BitVec.ofNat 64 (p.n * c)) p.n =
        bytesAt w₁.mem (at' S (Layout.oKeys + 32 * c)) p.n := fun c hc => by
      have hc4 : p.n * c + p.n ≤ 4 * p.n := by
        have := mul_le_of_lt (n := p.n) hc; rw [Nat.mul_comm 4]; exact this
      have dd : Region.Disjoint ⟨State.addr SK + BitVec.ofNat 64 (p.n * c), p.n⟩ ⟨State.addr PK, p.n * 2⟩ := by
        rw [Nat.mul_comm p.n 2]; exact dskpk.sub_left (Offset.sub_base _ hc4)
      rw [hm, bytesAt_frame o₃.frame (disj_one dd) (by omega_using [hn32])]
      exact o₂.bytes c hc
    rw [bytesAt_four, hsk4 0 (by decide), hsk4 1 (by decide), hsk4 2 (by decide), hsk4 3 (by decide),
      hk₁ 0 (by decide), hk₁ 1 (by decide), hk₁ 2 (by decide), show Layout.oKeys + 32 * 3 = Layout.oPkRoot from rfl,
      copy_bytesAt c₁]
  · have hpk2 : ∀ c < 2, bytesAt t.mem (State.addr PK + BitVec.ofNat 64 (p.n * c)) p.n =
        bytesAt w₁.mem (at' S (Layout.oKeys + 64 + 32 * c)) p.n := fun c hc => by
      have dd : Region.Disjoint ⟨at' S (Layout.oKeys + 64 + 32 * c), p.n⟩ ⟨State.addr SK, p.n * 4⟩ := by
        rw [Nat.mul_comm p.n 4]; exact (dsk.sub_right (sub (by rw [oKeys_eq]; omega_using [hc, hn32]))).symm
      rw [hm, o₃.bytes c hc]
      exact bytesAt_frame o₂.frame (disj_one dd) (by omega_using [hn32])
    have hk₁ : bytesAt w₁.mem (at' S (Layout.oKeys + 64 + 32 * 0)) p.n =
        bytesAt w.mem (at' S (Layout.oKeys + 32 * 2)) p.n :=
      bytesAt_frame c₁.frame (disj_one (Offset.disjoint _ (by rw [oKeys_eq, oPkRoot_eq]; omega_using [hn32])
        (by rw [oKeys_eq]; omega_using [hn32]) (by rw [oPkRoot_eq]; omega_using [hn32]))) (by omega_using [hn32])
    rw [bytesAt_two, hpk2 0 (by decide), hpk2 1 (by decide), hk₁,
      show Layout.oKeys + 64 + 32 * 1 = Layout.oPkRoot from rfl, copy_bytesAt c₁]

/-! ## The function -/

/-- The root of the top layer's tree, at the address the code sets. -/
theorem root_adrs (p : Params) (skSeed pkSeed : List Byte) :
    xmssNode p skSeed 0 p.hp pkSeed (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0)) =
      xmssNode p skSeed 0 p.hp pkSeed (setLayerAddress adrsZero (p.d - 1)) := by
  refine Proof.SlhDsa.xmssNode_congr (p := p) skSeed pkSeed ?_ ?_ ?_ p.hp 0
  · simp [treeAdrs, Proof.SlhDsa.layerTree, toByte]
  · simp [setLayerAddress, setBytes, adrsZero, toByte]
  · simp [treeAdrs, Proof.SlhDsa.layerTree, setLayerAddress, setBytes, adrsZero, Proof.SlhDsa.toByte_zero,
      Proof.SlhDsa.toByte_length]

/-- Key generation writes `r11` only if `xmssTree` or `m` does. -/
theorem keyGenWith_fp (p : Params) {f : Impl.SlhDsa.Arm.Shake.Fns} {m : Prog isa}
    (hx : noFp (Impl.SlhDsa.Arm.Shake.xmssCode p f) = true) (hm : noFp m = true) :
    noFp (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) = true := by
  code_fp

/-- `Impl.SlhDsa.Arm.Shake.keyGenWith` from `kgK`'s precondition: its
postcondition and the calling convention, for any `xmssTree` verified
against its contract and any `m` that leaves what `thash4` needs at
`oMid` (`MidOk`). -/
theorem keyGen_wp {p : Params} (hz : KSz p) {f : Impl.SlhDsa.Arm.Shake.Fns} {m : Prog isa} (hm : MidOk p m)
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true) (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode p f) = true)
    {σ : State} (hK : KG p σ) :
    WP isa (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) σ fun s' => abiPreserved σ s' ∧ (kgK p).post σ s' := by
  have hn := hz.nv
  refine WP.abi_fp (keyGenWith_fp p hxf hm.fp) ?_
  rw [keyGenWith_eq]
  refine WP.seq (WP.mono (pro1_ok hz hK) fun u₀ h₀ => WP.seq (WP.mono (hm.ok σ u₀ hK h₀) fun u₁ h₁ =>
    WP.seq (WP.mono (pro2_ok hz hK h₁) fun u hu => WP.seq (WP.mono (call_ok hz hx hxn hK rfl hu) fun w hw => ?_))))
  have hw' : (⟨State.addr (σ.gpr .r3), scratchLen⟩ : Region) ∈ w.wr := by rw [hw.wr, hK.wr]; simp
  have hs : Scr w (σ.gpr .r3) := ⟨hw.r4, hw', hK.f_scr⟩
  have hsk : (⟨State.addr (σ.gpr .r1), 4 * p.n⟩ : Region) ∈ w.wr := by rw [hw.wr, hK.wr]; simp [Params.skLen]
  have hpk : (⟨State.addr (σ.gpr .r2), 2 * p.n⟩ : Region) ∈ w.wr := by rw [hw.wr, hK.wr]; simp [Params.pkLen]
  refine WP.mono (tail_ok hn hs hw.r5 hw.r6 hsk hpk hK.f_sk hK.f_pk hK.d_sk_scr hK.d_pk_scr hK.d_sk_pk hw.saved)
    fun t ht => ⟨⟨ht.cs, by rw [ht.sp, hw.sp]⟩, ?_⟩
  show (bytesAt t.mem (State.addr (σ.gpr .r1)) (4 * p.n), bytesAt t.mem (State.addr (σ.gpr .r2)) (2 * p.n)) =
    kgOut p σ
  rw [ht.sk, ht.pk, hw.keys 0 (by decide), hw.keys 1 (by decide), hw.keys 2 (by decide), hw.root, root_adrs]
  simp only [kgOut, keyGenInternal]
  rw [chunk_bytesAt _ _ (c := 3) (by decide), chunk_bytesAt _ _ (c := 3) (by decide),
    chunk_bytesAt _ _ (c := 3) (by decide)]

/-! ## Constant time -/

/-- Code the taint analysis proves constant time from the registers `rs`,
public in both runs. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r)
    (h : ∃ hc, (taint.check (Taint.ofRegs rs) c hc).isSome = true) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-- Two runs of `c₁` then `c₂`, from the states each run's correctness
proof describes. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

section
variable {P : State → State → Prop}

theorem ct_pro1 {p : Params} (hp : Set4 p) (hr : ∀ x y, P x y → ∀ r ∈ [Reg.r0, .r1, .r2, .r3], x.gpr r = y.gpr r) :
    RelCT isa P (.block (proCode1 p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr ⟨_, by taint_decide⟩

theorem ct_pro2 {p : Params} (hp : Set4 p) (hr : ∀ x y, P x y → ∀ r ∈ [Reg.r4], x.gpr r = y.gpr r) :
    RelCT isa P (proCode2 p) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr ⟨_, by taint_decide⟩

theorem ct_tail {p : Params} (hp : Set4 p) (hr : ∀ x y, P x y → ∀ r ∈ [Reg.r4, .r5, .r6], x.gpr r = y.gpr r) :
    RelCT isa P (.block (tailCode p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr ⟨_, by taint_decide⟩

end

/-- `keyGenWith` is constant time: its timing depends only on the pointers. -/
theorem keyGen_ct {p : Params} (hp : Set4 p) {f : Impl.SlhDsa.Arm.Shake.Fns} {m : Prog isa} (hm : MidOk p m)
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true) :
    ConstantTime isa (kgK p).pre (kgK p).pub (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) := by
  have hz := hp.sz
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p0, p1, p2, p3, psp⟩ := hpub
  have hK₁ : KG p s₁ := h₁
  have hK₂ : KG p s₂ := h₂
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) fun _ _ => True := by
    rw [keyGenWith_eq]
    refine relSeq (B₁ := KPro1 p s₁ (s₁.gpr .r3) (s₁.gpr .r0)) (B₂ := KPro1 p s₂ (s₂.gpr .r3) (s₂.gpr .r0))
      (ct_pro1 hp fun x y ⟨hx, hy⟩ r hr => ?_) (fun x hx => by rw [hx]; exact pro1_ok hz hK₁)
      (fun y hy => by rw [hy]; exact pro1_ok hz hK₂) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hx, hy, p0]
      · rw [hx, hy, p1]
      · rw [hx, hy, p2]
      · rw [hx, hy, p3]
    refine relSeq (B₁ := MPost p s₁) (B₂ := MPost p s₂) (hm.ct s₁ s₂ hK₁ hK₂ p3)
      (fun x hx => hm.ok s₁ x hK₁ hx) (fun y hy => hm.ok s₂ y hK₂ hy) ?_
    refine relSeq (B₁ := KPro p s₁ (s₁.gpr .r3) (s₁.gpr .r0)) (B₂ := KPro p s₂ (s₂.gpr .r3) (s₂.gpr .r0))
      (ct_pro2 hp fun x y ⟨hx, hy⟩ r hr => ?_) (fun x hx => pro2_ok hz hK₁ hx) (fun y hy => pro2_ok hz hK₂ hy) ?_
    · simp only [List.mem_singleton] at hr; subst hr; rw [hx.1.r4, hy.1.r4, p3]
    refine relSeq (RelCT.call hx.1 hx.2.1 [] (callW p (s₁.gpr .r3)) fun x y ⟨hx', hy'⟩ => ?_)
      (fun x hx' => call_ok hz hx hxn hK₁ rfl hx') (fun y hy' => call_ok hz hx hxn hK₂ rfl hy')
      (ct_tail hp fun x y ⟨hx', hy'⟩ r hr => ?_)
    · obtain ⟨q₁, c₁, w₁⟩ := call_pre hz hK₁ rfl hx'
      rw [← p3] at hy'
      obtain ⟨q₂, c₂, w₂⟩ := call_pre hz hK₂ p3.symm hy'
      refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
      simp only [xmssContract, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp]
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), hx'.r0, hy'.r0, hx'.r2, hy'.r2, hx'.sp, hy'.sp, psp]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx'.r4, hy'.r4, p3]
      · rw [hx'.r5, hy'.r5, p1]
      · rw [hx'.r6, hy'.r6, p2]
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The contract -/

/-- A state of `keyGenContract`'s precondition. -/
def kgSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 0x10000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨State.addr 0x1000, 3 * p.n⟩]
  wr := [⟨State.addr 0x2000, p.skLen⟩, ⟨State.addr 0x3000, p.pkLen⟩, ⟨State.addr 0x10000, Spec.SlhDsa.scratchWords * 8⟩]

theorem kg_implies {p : Params} (hz : KSz p) : (kgK p).Implies (Spec.SlhDsa.keyGenContract p Arm.abi 0) := by
  have hn := hz.nv.le
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨kgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, Arm.abi, argRegs, reduceClassify, Loc.val] at h
    sig_split h
    rename_i _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, h⟩
  · sig_post [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, Arm.abi, argRegs, reduceClassify, Loc.val]
    exact h
  · sig_pub [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, Arm.abi, argRegs, reduceClassify, Loc.val] at h
    obtain ⟨hsp, -, h0, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hsp⟩
  · sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, Arm.abi, argRegs, reduceClassify, Loc.val, kgSat]
    have e1 : (BitVec.setWidth 64 (4096 : BitVec 32)).toNat = 4096 := rfl
    have e2 : (BitVec.setWidth 64 (8192 : BitVec 32)).toNat = 8192 := rfl
    have e3 : (BitVec.setWidth 64 (12288 : BitVec 32)).toNat = 12288 := rfl
    have e4 : (BitVec.setWidth 64 (65536 : BitVec 32)).toNat = 65536 := rfl
    have t1 : (4096 : BitVec 32).toNat = 4096 := rfl
    have t2 : (8192 : BitVec 32).toNat = 8192 := rfl
    have t3 : (12288 : BitVec 32).toNat = 12288 := rfl
    have t4 : (65536 : BitVec 32).toNat = 65536 := rfl
    have hs : Spec.SlhDsa.scratchWords * 8 = 65536 := rfl
    have hsk : p.skLen = 4 * p.n := rfl
    have hpk : p.pkLen = 2 * p.n := rfl
    refine ⟨by decide, rfl, rfl, Offset.disjoint_of_le ?_ ?_, Offset.disjoint_of_le ?_ ?_, Offset.disjoint_of_le ?_ ?_,
      Offset.disjoint_of_le ?_ ?_, Offset.disjoint_of_le ?_ ?_, Offset.disjoint_of_le ?_ ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try dsimp only) <;> simp only [e1, e2, e3, e4, t1, t2, t3, t4, hs, hsk, hpk] <;> omega_using [hn]

/-! ## `Verified` -/

/-- `vg_slhdsa_*_keygen` on ARMv7, over any `xmssTree` verified against its
contract (and without frames), meets `keyGenContract` in constant time. -/
theorem keyGen_verified {p : Params} (hp : Set4 p) {f : Impl.SlhDsa.Arm.Shake.Fns} {m : Prog isa} (hm : MidOk p m)
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true) (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode p f) = true) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) (Spec.SlhDsa.keyGenContract p Arm.abi 0) :=
  Verified.of_correct (k := kgK p) (fun _ h => by
    obtain ⟨t, s', e, ha, hq⟩ := keyGen_wp hp.sz hm hx hxn hxf h
    exact ⟨t, s', e, ha, hq⟩) (keyGen_ct hp hm hx hxn) (kg_implies hp.sz)

/-! ## What `thash4` needs at `oMid` -/

theorem ct_nil {P : State → State → Prop} : RelCT isa P (.block []) fun _ _ => True :=
  taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ⟨_, by taint_decide⟩

/-- SHAKE's: nothing, so nothing to run. -/
theorem midOk_shake {p : Params} (hp : p.family = .shake) : MidOk p (.block []) where
  ok _ _ _ h := WP.block_nil ⟨h, by rw [famOf_shake hp]; trivial⟩
  ct _ _ _ _ _ := ct_nil
  noFrames := rfl
  fp := rfl

/-- SHA2's: the hash value after `PK.seed`'s block (`Thash4Sha2.midInit`). -/
theorem midOk_sha2 : MidOk sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.midInit where
  ok σ s hK h := by
    have hs : Scr s (σ.gpr .r3) := ⟨h.r4, by rw [h.wr, hK.wr]; simp, hK.f_scr⟩
    refine WP.mono (Sha2Mid.midInit_ok hs) fun t ht => ⟨⟨by rw [ht.gpr _ (by decide) (by decide), h.r4],
      by rw [ht.gpr _ (by decide) (by decide), h.r5], by rw [ht.gpr _ (by decide) (by decide), h.r6],
      by rw [ht.sp, h.sp], by rw [ht.rd, h.rd], by rw [ht.wr, h.wr], h.saved.frame ht.frame ?_, fun c hc => ?_⟩, ?_⟩
    · exact disj_one (Offset.disjoint_base _ (by rw [oTop_eq]; decide) (by rw [oTop_eq]; decide))
    · rw [bytesAt_frame ht.frame (disj_one (Offset.disjoint_base _ (by rw [oKeys_eq]; show 1024 ≤ _; omega_using [])
        (by rw [oKeys_eq]; have : sha2_128s.n = 16 := rfl; omega_using [hc, this]))) (by decide)]
      exact h.keys c hc
    · show bytesAt t.mem _ 32 = sha2Mid _
      rw [ht.mid, ← h.keys 2 (by decide)]; rfl
  ct σ₁ σ₂ hK₁ hK₂ e := Sha2Mid.midInit_ct (S := σ₁.gpr .r3)
    (fun a ha => ⟨ha.r4, by rw [ha.wr, hK₁.wr]; simp, hK₁.f_scr⟩)
    (fun b hb => ⟨by rw [hb.r4, e], by rw [hb.wr, hK₂.wr, e]; simp, by rw [e]; exact hK₂.f_scr⟩)
  noFrames := Sha2Mid.midInit_noFrames
  fp := by lit_decide

/-! ## Without secret residue -/

/-- Key generation has frames or indirect calls only if `xmssTree` does. -/
theorem keyGen_flat (p : Params) {f : Impl.SlhDsa.Arm.Shake.Fns} {m : Prog isa} (hm : Rec.flat m = true)
    (hxn : Rec.flat (Impl.SlhDsa.Arm.Shake.xmssCode p f) = true) :
    Rec.flat (Impl.SlhDsa.Arm.Shake.keyGenWith p f m) = true := by
  rw [Rec.flat_eq, Bool.and_eq_true] at hm hxn ⊢
  refine ⟨?_, by have h₁ := hm.2; have h₂ := hxn.2; callee_ok⟩
  simp only [Impl.SlhDsa.Arm.Shake.keyGenWith, Impl.SlhDsa.Arm.Shake.keyArgs, Impl.SlhDsa.Arm.Shake.seedLanes,
    Impl.SlhDsa.Arm.Shake.treeLanes, Impl.SlhDsa.Arm.Shake.adrsLoop, Code.noFrames, hm.1, hxn.1, Bool.and_self]

/-! The parameter sets, as their registrations name them: key generation as
emitted (`Impl.SlhDsa.Arm.Fn.keyGen`, and `Fn.keyGenSha2` for SHA2's, the
code with the registers a callee may change cleared, `scrub 0`, in a frame with a
frame record), over any
`xmssTree` without frames verified against its contract. -/

theorem keyGen128s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f) (xmssContract shake_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f).noFrames = true)
    (hxi : VG.Arm.calleeOk (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f) = true)
    (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f) = true) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_128s f) (keyGenShake_128sApi.contract Arm.abi (0 + 8)) 0 :=
  Rec.framedFlat (api := keyGenShake_128sApi)
    { code := Impl.SlhDsa.Arm.Shake.keyGen shake_128s f, verified := keyGen_verified (.inl rfl) (midOk_shake rfl) hx hxn hxf }
    (keyGen_flat _ rfl (by rw [Rec.flat_eq, hxn, hxi]; rfl)) (Proof.SlhDsa.keyGen_local _ _)

theorem keyGen128f_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f) (xmssContract shake_128f))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f).noFrames = true)
    (hxi : VG.Arm.calleeOk (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f) = true)
    (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f) = true) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_128f f) (keyGenShake_128fApi.contract Arm.abi (0 + 8)) 0 :=
  Rec.framedFlat (api := keyGenShake_128fApi)
    { code := Impl.SlhDsa.Arm.Shake.keyGen shake_128f f, verified := keyGen_verified (.inr (.inl rfl)) (midOk_shake rfl) hx hxn hxf }
    (keyGen_flat _ rfl (by rw [Rec.flat_eq, hxn, hxi]; rfl)) (Proof.SlhDsa.keyGen_local _ _)

theorem keyGen256s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f) (xmssContract shake_256s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f).noFrames = true)
    (hxi : VG.Arm.calleeOk (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f) = true)
    (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f) = true) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_256s f) (keyGenShake_256sApi.contract Arm.abi (0 + 8)) 0 :=
  Rec.framedFlat (api := keyGenShake_256sApi)
    { code := Impl.SlhDsa.Arm.Shake.keyGen shake_256s f, verified := keyGen_verified (.inr (.inr (.inl rfl))) (midOk_shake rfl) hx hxn hxf }
    (keyGen_flat _ rfl (by rw [Rec.flat_eq, hxn, hxi]; rfl)) (Proof.SlhDsa.keyGen_local _ _)

theorem keyGenSha2_128s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f).noFrames = true)
    (hxi : VG.Arm.calleeOk (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) = true)
    (hxf : noFp (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) = true) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGenSha2 sha2_128s f) (keyGenSha2_128sApi.contract Arm.abi (0 + 8)) 0 :=
  Rec.framedFlat (api := keyGenSha2_128sApi)
    { code := Impl.SlhDsa.Arm.Sha2.keyGen sha2_128s f,
      verified := keyGen_verified (.inr (.inr (.inr rfl))) midOk_sha2 hx hxn hxf }
    (keyGen_flat _ (by decide) (by rw [Rec.flat_eq, hxn, hxi]; rfl)) (Proof.SlhDsa.keyGen_local _ _)

end VG.Proof.SlhDsa.Arm.KeyGen
