module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.TopLanes
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.XmssMain
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.Fld
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.XmssCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Impls
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.TopLanes

/-!
# SLH-DSA on RISC-V: key generation

`keygen(seeds = a0, sk = a1, pk = a2, scratch = a3)`
(`Impl.SlhDsa.RISCV64.Shake.keyGen`), as on AArch64
(`Proof/SlhDsa/AArch64/KeyGen.lean`): the prologue saves the caller's
registers at `oTop` and copies the three seeds to the keys at `oKeys`
(`pro_ok`, `K1`); `prepCall` makes `work` ready for `thash` (`Top.PrepOk`);
`PK.seed` and the top layer's tree address go to every lane, which with it
is `Env` (`mid_ok`, `K3`); the call of `xmssTree` on that tree, with no key
pair to sign with, leaves its root, `PK.root`, at `oMsg` (`call_ok`); then
the keys are copied out and the caller's registers restored (`tail_ok`):
`slh_keygen_internal` (Algorithm 18), as `kgK` states it (`keyGen_wp`), for
any `thash` verified against its contract (`KgOk`).

It is constant time (`keyGen_ct`): its blocks by the taint analysis from
the pointers, `prepCall` from `scratch` (`PrepCT`), and the call of
`xmssTree` by its contract (`RelCT.call`), whose public data are pointers
too. With no stack of its own and `thash`'s 608 bytes below the stack
pointer, it returns without secret residue once `scrubAll` clears the
caller-saved registers and those 608 bytes (`keyGen128s_scrubbed`, …, what
the registrations bind).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.KeyGen

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)

/-! ## The contract, as the proof uses it -/

/-- `keyGenContract`'s precondition, a fact at a time. -/
structure KG (p : Params) (s : State) : Prop where
  sp_al : s.sp.toNat % 16 = 0
  sp : t4Stack ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .a0, 3 * p.n⟩]
  wr : s.wr = [⟨s.gpr .a1, p.skLen⟩, ⟨s.gpr .a2, p.pkLen⟩, ⟨s.gpr .a3, 65536⟩]
  d_seed_sk : Region.Disjoint ⟨s.gpr .a0, 3 * p.n⟩ ⟨s.gpr .a1, p.skLen⟩
  d_seed_pk : Region.Disjoint ⟨s.gpr .a0, 3 * p.n⟩ ⟨s.gpr .a2, p.pkLen⟩
  d_seed_scr : Region.Disjoint ⟨s.gpr .a0, 3 * p.n⟩ ⟨s.gpr .a3, 65536⟩
  d_sk_pk : Region.Disjoint ⟨s.gpr .a1, p.skLen⟩ ⟨s.gpr .a2, p.pkLen⟩
  d_sk_scr : Region.Disjoint ⟨s.gpr .a1, p.skLen⟩ ⟨s.gpr .a3, 65536⟩
  d_pk_scr : Region.Disjoint ⟨s.gpr .a2, p.pkLen⟩ ⟨s.gpr .a3, 65536⟩
  stk_seed : (below s.sp t4Stack).Disjoint ⟨s.gpr .a0, 3 * p.n⟩
  stk_sk : (below s.sp t4Stack).Disjoint ⟨s.gpr .a1, p.skLen⟩
  stk_pk : (below s.sp t4Stack).Disjoint ⟨s.gpr .a2, p.pkLen⟩
  stk_scr : (below s.sp t4Stack).Disjoint ⟨s.gpr .a3, 65536⟩
  f_seed : (s.gpr .a0).toNat + 3 * p.n ≤ 2 ^ 64
  f_sk : (s.gpr .a1).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .a2).toNat + p.pkLen ≤ 2 ^ 64
  f_scr : (s.gpr .a3).toNat + 65536 ≤ 2 ^ 64
  al_scr : (s.gpr .a3).toNat % 8 = 0

/-- The keys of `slh_keygen_internal` of the seeds at `a0`. -/
abbrev kgOut (p : Params) (s : State) : List Byte × List Byte :=
  let x := bytesAt s.mem (s.gpr .a0) (3 * p.n)
  keyGenInternal p (chunk x p.n 0) (chunk x p.n 1) (chunk x p.n 2)

def kgK (p : Params) : Contract isa where
  pre s := KG p s
  post s s' := (bytesAt s'.mem (s.gpr .a1) p.skLen, bytesAt s'.mem (s.gpr .a2) p.pkLen) = kgOut p s
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.sp = s₂.sp

/-- A state of `keyGenContract`'s precondition. -/
def kgSat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | .a3 => 0x10000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, 3 * p.n⟩]
  wr := [⟨0x2000, p.skLen⟩, ⟨0x3000, p.pkLen⟩, ⟨0x10000, scratchWords * 8⟩]

theorem kg_implies {p : Params} (hz : Sz p) :
    (kgK p).Implies (Spec.SlhDsa.keyGenContract p RISCV64.abi 608) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨kgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, h⟩
  · sig_post [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, -, h0, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hsp⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
    sig_pre [Spec.SlhDsa.keyGenContract, Spec.SlhDsa.keyGenSig, RISCV64.abi, VG.RISCV64.argRegs, kgSat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [scratchWords, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)

/-! ## Bytes -/

/-- String `z` of the `c` strings of `n` bytes at `a`. -/
theorem chunk_bytesAt (m : Mem) (a : Addr) {n z c : Nat} (hz : z < c) :
    chunk (bytesAt m a (c * n)) n z = bytesAt m (a + BitVec.ofNat 64 (n * z)) n := by
  have hl : (chunk (bytesAt m a (c * n)) n z).length = n := by
    simp only [chunk, List.length_take, List.length_drop, bytesAt, List.length_map, List.length_range]
    have : n ≤ c * n - n * z := by
      rw [Nat.mul_comm n z, ← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left n (by omega)
    omega
  apply List.ext_getElem (by rw [hl]; simp [bytesAt])
  intro i h₁ h₂
  have hi : i < n := by rw [hl] at h₁; exact h₁
  have hzn : n * z + i < c * n := by
    have : n * z + n ≤ c * n := by rw [Nat.mul_comm c n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left n hz
    omega
  simp only [chunk, List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytesAt_succ (m : Mem) (a : Addr) (n c : Nat) :
    bytesAt m a (n * (c + 1)) = bytesAt m a (n * c) ++ bytesAt m (a + BitVec.ofNat 64 (n * c)) n := by
  rw [Nat.mul_succ, bytesAt_add]

theorem bytesAt_four (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (4 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n ++
      bytesAt m (a + BitVec.ofNat 64 (n * 2)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 3)) n := by
  have e4 : bytesAt m a (4 * n) = bytesAt m a (n * 3) ++ bytesAt m (a + BitVec.ofNat 64 (n * 3)) n := by
    rw [show 4 * n = n * (3 + 1) by omega]; exact bytesAt_succ m a n 3
  have e3 : bytesAt m a (n * 3) = bytesAt m a (n * 2) ++ bytesAt m (a + BitVec.ofNat 64 (n * 2)) n :=
    bytesAt_succ m a n 2
  have e2 : bytesAt m a (n * 2) = bytesAt m a (n * 1) ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n :=
    bytesAt_succ m a n 1
  have e1 : bytesAt m a (n * 1) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n := by
    rw [Nat.mul_zero, BitVec.add_zero, Nat.mul_one]
  rw [e4, e3, e2, e1]

theorem bytesAt_two (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (2 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n := by
  have e2 : bytesAt m a (2 * n) = bytesAt m a (n * 1) ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n := by
    rw [show 2 * n = n * (1 + 1) by omega]; exact bytesAt_succ m a n 1
  have e1 : bytesAt m a (n * 1) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n := by
    rw [Nat.mul_zero, BitVec.add_zero, Nat.mul_one]
  rw [e2, e1]

/-! ## After the prologue -/

/-- The callee-saved registers the code never writes. -/
abbrev kept : List Reg := [.s0, .s1, .s9, .s10, .s11]

/-- The callee-saved registers every step keeps. -/
abbrev topRegs : List Reg := [.s0, .s1, .s2, .s3, .s4, .s9, .s10, .s11]

/-- In the run from `σ`, with `scratch` at `S`: the pointers in `s2`–`s4`,
the caller's registers at `oTop` and the seeds at `oKeys`. -/
structure K1 (p : Params) (σ : State) (S : Addr) (u : State) : Prop where
  s2 : u.gpr .s2 = S
  s3 : u.gpr .s3 = σ.gpr .a1
  s4 : u.gpr .s4 = σ.gpr .a2
  keep : ∀ r ∈ kept, u.gpr r = σ.gpr r
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  saved : ∀ i (h : i < topSaved.length), u.mem.readW (at' S (Layout.oTop + 8 * i)) 64 = σ.gpr topSaved[i]
  keys : ∀ c < 3, bytesAt u.mem (at' S (Layout.oKeys + 32 * c)) p.n =
    bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * c)) p.n

/-- What `K1` reads of `scratch`: the saved registers and the seeds. -/
def topR (S : Addr) : Region := ⟨at' S Layout.oTop, 224⟩

theorem k1_frame {p : Params} {σ : State} {S : Addr} {u t : State} (hn : p.n ≤ 32) (h : K1 p σ S u)
    (hrd : t.rd = u.rd) (hwr : t.wr = u.wr) (hsp : t.sp = u.sp)
    (hg : ∀ r ∈ topRegs, t.gpr r = u.gpr r) {rs : List Region} (hf : Frame rs u.mem t.mem)
    (hd : ∀ r ∈ rs, Region.Disjoint (topR S) r) : K1 p σ S t := by
  have eT : Layout.oTop = 512 := rfl
  have eK : Layout.oKeys = 640 := rfl
  have hlen : topSaved.length = 8 := rfl
  refine ⟨by rw [hg _ (by decide), h.s2], by rw [hg _ (by decide), h.s3], by rw [hg _ (by decide), h.s4],
    fun r hr => by rw [hg r (by revert hr; revert r; decide), h.keep r hr], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], fun i hi => ?_, fun c hc => ?_⟩
  · rw [readW_frame hf (fun r hr => (hd r hr).sub_left
      (Offset.sub S (by rw [eT]; omega_using []) (by rw [eT]; rw [hlen] at hi; omega_using [hi])))]
    exact h.saved i hi
  · rw [bytesAt_frame hf (fun r hr => (hd r hr).sub_left
      (Offset.sub S (by rw [eT, eK]; omega_using []) (by rw [eT, eK]; omega_using [hc, hn]))) (by omega_using [hn])]
    exact h.keys c hc

section
variable {p : Params}

/-- The prologue: the caller's registers to `oTop`, the pointers to
`s2`–`s4`, the seeds to `oKeys`. -/
theorem pro_ok (hz : Sz p) {σ : State} (hK : KG p σ) :
    WP isa (.block (saveRegsAt Layout.oTop .a3 topSaved ++
      ([Thash4.mov .s2 .a3, Thash4.mov .s3 .a1, Thash4.mov .s4 .a2] : List Instr) ++
      (List.range 3).flatMap (fun c => copyWordsU .s2 (Layout.oKeys + 32 * c) .a0 (p.n * c) (p.n / 8))))
      σ (K1 p σ (σ.gpr .a3)) := by
  have hn32 := hz.n32
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .a3 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .a0 = X := ⟨_, rfl⟩
  rw [hS]
  have hw : (⟨S, 65536⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have dXS : Region.Disjoint ⟨S, 65536⟩ ⟨X, 3 * p.n⟩ := by rw [← hX, ← hS]; exact hK.d_seed_scr.symm
  have eT : Layout.oTop = 512 := rfl
  have eK : Layout.oKeys = 640 := rfl
  have hlen : topSaved.length = 8 := rfl
  rw [List.append_assoc]
  refine saveRegsAt_ok (by rw [eT, hlen]; decide) (by rw [hS]; exact al_at hal (by omega_using [hfit, eT]) (by decide))
    (by rw [hS, hlen]; exact in_scr hw (by rw [eT]; decide)) fun s₀ k₀ v₀ f₀ => ?_
  rw [hS] at v₀ f₀
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => ?_
  have o₃ : Only [.s2, .s3, .s4] s₀ s₃ := (((upd_only u₁).trans (upd_only u₂)).trans (upd_only u₃)).mono (by simp)
  have g2 : s₃.gpr .s2 = S := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, k₀.get _ (by simp), hS]
  have g3 : s₃.gpr .s3 = σ.gpr .a1 := by
    rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), k₀.get _ (by simp)]
  have g4 : s₃.gpr .s4 = σ.gpr .a2 := by
    rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), k₀.get _ (by simp)]
  have gX : s₃.gpr .a0 = X := by rw [o₃.get _ (by decide), k₀.get _ (by simp), hX]
  have hXr : (⟨X, 3 * p.n⟩ : Region) ∈ s₃.rd := by rw [o₃.rd, k₀.rd, hK.rd, hX]; simp
  rw [← List.append_nil ((List.range 3).flatMap _)]
  refine copyIn_ok hz.nv (K := 3) (by decide) g2 gX (by rw [o₃.wr, k₀.wr]; exact hw) hfit hal hXr dXS
    fun t kt ft bt => WP.block_nil ?_
  have hsrc : ∀ c < 3, bytesAt s₃.mem (X + BitVec.ofNat 64 (p.n * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    have hnc : p.n * c + p.n ≤ 3 * p.n :=
      calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
        _ ≤ p.n * 3 := Nat.mul_le_mul_left _ hc
        _ = 3 * p.n := Nat.mul_comm _ _
    rw [o₃.mem, bytesAt_frame f₀ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (dXS.symm.sub_left (Offset.sub_base X hnc)).sub_right (Offset.sub_base S (by rw [eT, hlen]; decide)))
      (by omega_using [hn32])]
  refine ⟨by rw [kt.get _ (by decide), g2], by rw [kt.get _ (by decide), g3], by rw [kt.get _ (by decide), g4],
    fun r hr => ?_, by rw [kt.sp, o₃.sp, k₀.sp], by rw [kt.rd, o₃.rd, k₀.rd], by rw [kt.wr, o₃.wr, k₀.wr],
    fun i hi => ?_, fun c hc => by rw [hX, bt c hc, hsrc c hc]⟩
  · rw [kt.get r (by revert hr; revert r; decide), o₃.get r (by revert hr; revert r; decide),
      k₀.get r (by simp)]
  · rw [readW_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [eT, eK]; rw [hlen] at hi; omega_using [hi]) (by omega_using [hfit, eT, hi, hlen])
        (by omega_using [hfit, eK])), o₃.mem]
    exact v₀ i hi

/-- The seeds' `PK.seed`, in the run from `σ`. -/
abbrev pkOf (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 2)) p.n

/-- `prepCall`: `work` ready for `PK.seed`. -/
theorem prep_ok (hz : Sz p) {f : Shake.Fns} (hprep : PrepOk p f) {σ : State} {S : Addr} (hK : KG p σ)
    (hS : σ.gpr .a3 = S) {u : State} (hu : K1 p σ S u) :
    WP isa (Shake.prepCall f) u fun t => K1 p σ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (pkOf p σ) := by
  have hn32 := hz.n32
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have eT : Layout.oTop = 512 := rfl
  have eW : Layout.oW = 2048 := rfl
  have wl : workLen = 1440 := rfl
  refine WP.mono (hprep u S hu.s2 (by rw [hu.wr, hK.wr, hS]; simp) hfit (by rw [← hS]; exact hK.al_scr))
    fun t ht => ⟨k1_frame hn32 hu ht.rd ht.wr ht.sp (fun r hr => ht.cs r (by revert hr; revert r; decide)) ht.frame
      fun r hr => ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint S (by rw [eT, eW]; decide) (by omega_using [hfit, eT]) (by rw [eW, wl]; omega_using [hfit])
  · have e : bytesAt u.mem (at' S Layout.oPkSeed) p.n = pkOf p σ := hu.keys 2 (by decide)
    rw [← e]; exact ht.ready

/-- After the lanes and the arguments of the call of `xmssTree`. -/
structure K3 (p : Params) (σ : State) (S : Addr) (u : State) : Prop where
  k1 : K1 p σ S u
  env : Env p u.mem S (pkOf p σ) (Proof.SlhDsa.layerTree (p.d - 1) 0)
  a0 : u.gpr .a0 = S
  a1 : u.gpr .a1 = BitVec.ofNat 64 (2 ^ 32 - 1)
  a2 : u.gpr .a2 = at' S Layout.oSigTmp

/-- `PK.seed` and the top layer's tree address in every lane, and the
arguments of `xmssTree`: `scratch`, no key pair, `oSigTmp`. -/
theorem mid_ok (hz : Sz p) (hd1 : 1 ≤ p.d) (hd : p.d - 1 < 2048) {σ : State} {S : Addr} (hK : KG p σ) (hS : σ.gpr .a3 = S)
    {u : State} (hu : K1 p σ S u) (hr : (famOf p).Ready u.mem (at' S Layout.oW) (pkOf p σ)) :
    WP isa (.block (Shake.seedLanes p ++ ([.li .t3 (p.d - 1), .li .t4 0] : List Instr) ++ Shake.treeLanes p .t3 .t4 ++
      ([Thash4.mov .a0 .s2] : List Instr) ++ movOnes32 .a1 ++ lea .a2 .s2 Layout.oSigTmp)) u (K3 p σ S) := by
  have hn32 := hz.n32
  have hw : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [hu.wr, hK.wr, hS]; simp
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have pk : bytesAt u.mem (at' S Layout.oPkSeed) p.n = pkOf p σ := hu.keys 2 (by decide)
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [← List.append_nil (lea .a2 .s2 Layout.oSigTmp)]
  refine seedLanes_ok hz.nv hu.s2 hw hfit hal fun s₁ k₁ f₁ v₁ => ?_
  rw [show ((p.d : Int) - 1) = ((p.d - 1 : Nat) : Int) by omega_using [hd1]]
  refine wp_li (imm := p.d - 1) hd fun s₂ u₂ => wp_li (imm := 0) (by decide) fun s₃ u₃ => ?_
  have g₃ : s₃.gpr .s2 = S := by rw [u₃.other _ (by decide), u₂.other _ (by decide), k₁.get _ (by decide), hu.s2]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ s₃.wr := by rw [u₃.wr, u₂.wr, k₁.wr]; exact hw
  refine treeLanes_ok hz.nv (layer := .t3) (tree := .t4) (by decide) (by decide) g₃ hw₃ hfit hal
    fun s₄ k₄ f₄ v₄ => ?_
  refine wp_mv fun s₅ u₅ => movOnes32_ok fun s₆ o₆ e₆ => lea_ok (.inr (by decide)) (by decide)
    fun s₇ o₇ e₇ => WP.block_nil ?_
  have L3 : (s₃.gpr .t3).toNat = p.d - 1 := by
    rw [u₃.other _ (by decide), u₂.gpr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hd])]
  have L4 : (s₃.gpr .t4).toNat = 0 := by rw [u₃.gpr]; rfl
  rw [L3, L4] at v₄
  have m₃ : s₃.mem = s₁.mem := by rw [u₃.mem, u₂.mem]
  have m₇ : s₇.mem = s₄.mem := by rw [o₇.mem, o₆.mem, u₅.mem]
  have K : Keep ([.t6, .t2] ++ [.t3] ++ [.t4] ++ [.t0, .t1, .t2] ++ [.a0] ++ [.a1] ++ [.a2]) u s₇ :=
    (((((k₁.trans (upd_only u₂).keep).trans (upd_only u₃).keep).trans k₄).trans (upd_only u₅).keep).trans
      o₆.keep).trans o₇.keep
  have F : Frame (seedRegions p.n S ++ adrsRegions p.n S) u.mem s₇.mem := by
    rw [m₇]
    refine Frame.trans (f₁.mono fun r h => List.mem_append_left _ h) ?_
    rw [← m₃]; exact f₄.mono fun r h => List.mem_append_right _ h
  have hseed : ∀ j < 4, ∀ k < 4, ∀ b < 2,
      (Layout.laneA j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneA j) ∧
      (Layout.laneB j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneB j) := by
    intro j hj k hk b hb
    simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega
  refine ⟨k1_frame hn32 hu K.rd K.wr K.sp (fun r hr => K.get r (by revert hr; revert r; decide)) F ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact seedRegions_disj hn32 hfit (by decide) (fun k hk => by
        simp only [laneA_eq, laneB_eq, Layout.oTop]; omega) r hr
    · exact adrsRegions_disj hn32 hfit (by decide) (fun k hk b hb => by
        simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oTop]; split <;> omega) r hr
  · refine env_of (fun j hj => ?_) (fun j hj b hb => by rw [m₇]; exact v₄ j hj b hb) ?_
    · have dj : ∀ {o : Nat}, (o = Layout.laneA j ∨ o = Layout.laneB j) →
          bytesAt s₇.mem (at' S o) p.n = bytesAt s₁.mem (at' S o) p.n := fun {o} ho => by
        rw [m₇, bytesAt_frame f₄ (adrsRegions_disj hn32 hfit (by rcases ho with rfl | rfl <;>
            simp only [laneA_eq, laneB_eq] <;> omega_using [hj, hn32])
          (fun k hk b hb => by rcases ho with rfl | rfl
                               · exact (hseed j hj k hk b hb).1
                               · exact (hseed j hj k hk b hb).2)) (by omega_using [hn32]), m₃]
      rw [dj (.inl rfl), dj (.inr rfl), (v₁ j hj).1, (v₁ j hj).2, pk]
      exact ⟨rfl, rfl⟩
    · refine ready_frame' hr F fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact seedRegions_disj hn32 hfit (by decide) (fun k hk => by
          simp only [laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; omega) r hr
      · exact adrsRegions_disj hn32 hfit (by decide) (fun k hk b hb => by
          simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; split <;> omega) r hr
  · rw [o₇.get _ (by decide), o₆.get _ (by decide), u₅.gpr, k₄.get _ (by decide), g₃]
  · rw [o₇.get _ (by decide), e₆]
  · rw [e₇, o₆.get _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide), g₃]

/-! ## The call of `xmssTree` -/

theorem sigLen_le (hz : Sz p) (hh9 : p.hp ≤ 9) : p.xmssSigLen ≤ 2432 := by
  rcases hz.nv with e | e | e <;> simp only [Params.xmssSigLen, hz.len, e] <;> omega_using [hh9]

/-- What the internal functions change misses `topR`. -/
theorem changes_disj (hz : Sz p) (S : Addr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) :
    ∀ r ∈ changes p S, Region.Disjoint (topR S) r := by
  have hn := hz.n32
  have eT : Layout.oTop = 512 := rfl
  have hT : (512 : Nat) + 224 ≤ 2 ^ 64 := by decide
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h) <;> subst h <;> rw [topR, eT]
  · exact Offset.disjoint S (by simp only [Layout.oW]; omega) hT (by simp only [Layout.oW, workUsed]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oVars, Layout.frameLen]; omega) hT
      (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega) hT
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
  · exact Offset.disjoint S (by simp only [Layout.laneB, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega) hT
      (by simp only [Layout.laneB, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oDigits]; omega) hT (by simp only [Layout.oDigits]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega) hT
      (by simp only [Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB, Layout.nodeSlots]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oRoots, Layout.oN, Layout.oB, Layout.oW, Layout.workLen,
      Layout.strideB, Layout.nodeSlots]; omega) hT
      (by simp only [Layout.oRoots, Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB,
        Layout.nodeSlots]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oMsg]; omega) hT (by simp only [Layout.oMsg]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oFidx]; omega) hT (by simp only [Layout.oFidx]; omega)

/-- After the call: the root of the top layer's tree, `PK.root`, at `oMsg`. -/
structure K4 (p : Params) (σ : State) (S : Addr) (u : State) : Prop where
  k1 : K1 p σ S u
  root : bytesAt u.mem (at' S Layout.oMsg) p.n =
    xmssNode p (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) 0 p.hp (pkOf p σ)
      (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0))

/-- The regions of the call: `scratch` and the signature it discards. -/
abbrev callW (p : Params) (S : Addr) : List Region := [⟨S, scratchLen⟩, ⟨at' S Layout.oSigTmp, p.xmssSigLen⟩]

/-- `xmssTree`'s precondition at the call, with its regions. -/
theorem call_pre (hz : Sz p) (hh9 : p.hp ≤ 9) {σ : State} {S : Addr} (hK : KG p σ) (hS : σ.gpr .a3 = S) {u : State}
    (hu : K3 p σ S u) :
    (xmssContract p).pre (u.callEntry.withRegions [] (callW p S)) ∧
      Covers ([] ++ callW p S) (u.rd ++ u.wr) ∧ Covers (callW p S) u.wr := by
  have hL := sigLen_le hz hh9
  have eS : Layout.oSigTmp = 29984 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hwr : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [hu.k1.wr, hK.wr, hS]; simp
  have hst : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := by rw [← hS]; exact hK.stk_scr
  have hsig : InRegions u.wr (at' S Layout.oSigTmp) p.xmssSigLen := in_scr hwr (by rw [eS]; omega_using [hL])
  have cov : Covers (callW p S) u.wr :=
    Covers.pair (Covers.one ⟨_, hwr, Region.contains_self _ _⟩) (Covers.one hsig)
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (callW p S)).gpr r = u.gpr r := fun r h => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  refine ⟨?_, by rw [List.nil_append]; exact Covers.right cov, cov⟩
  simp only [xmssContract]
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a1, hu.a2]
  have esp : (u.callEntry.withRegions [] (callW p S)).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hu.k1.sp]
  exact ⟨⟨rfl, rfl, hfit, by rw [← hS]; exact hK.al_scr, by rw [esp]; exact hK.sp_al,
    by show (at' S Layout.oSigTmp).toNat + p.xmssSigLen ≤ 2 ^ 64
       rw [toNat_at (by omega_using [hfit, eS])]; omega_using [hfit, eS, hL],
    Offset.disjoint_base S (Nat.le_refl _) (by omega_using [hfit, eS, hL]),
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, by rw [esp]; exact hK.sp,
    by rw [esp]; exact hst, by rw [esp]; exact hst.sub_right (Offset.sub_base S (by omega_using [eS, hL])),
    fun _ h => absurd h List.not_mem_nil⟩, ⟨_, _, hu.env⟩, by decide⟩

/-- The call of `xmssTree` on the top layer's tree. -/
theorem call_ok (hz : Sz p) (hh : 2 ≤ p.hp) (hh9 : p.hp ≤ 9) {f : Shake.Fns}
    (hV : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth f.t4 ≤ t4Stack)
    {σ : State} {S : Addr} (hK : KG p σ) (hS : σ.gpr .a3 = S) {u : State} (hu : K3 p σ S u) :
    WP isa (.call f.xmssName (Shake.xmssCode p f)) u (K4 p σ S) := by
  have hn32 := hz.n32
  have hL := sigLen_le hz hh9
  have eS : Layout.oSigTmp = 29984 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hst : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := by rw [← hS]; exact hK.stk_scr
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (callW p S)).gpr r = u.gpr r := fun r h => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  obtain ⟨hpre, hc, hw⟩ := call_pre hz hh9 hK hS hu
  show WP isa (.call f.xmssName (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp f.t4name f.wotsName f.levelsName f.t4)) u _
  refine WP.callAny (k := xmssContract p) (XmssTree.xmss_correct hz hV hd f.t4name f.wotsName f.levelsName hh hh9)
    hpre hc hw ?_ (by rw [XmssTree.xmss_sdepth]; unfold t4Stack at hd; omega_using [hd])
  · intro s' hrd hwr' hsp _ hpres hpost
    simp only [xmssContract] at hpost
    rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a2] at hpost
    simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp] at hpost
    obtain ⟨-, hroot, -, hF⟩ := hpost _ _ _ hu.env rfl
    refine ⟨k1_frame hn32 hu.k1 hrd hwr' hsp (fun r hr => hpres r (by revert hr; revert r; decide)) hF ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact changes_disj hz S hfit r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have eT : Layout.oTop = 512 := rfl
          rw [topR]
          exact Offset.disjoint S (.inl (by rw [eT, eS]; decide)) (by rw [eT]; decide)
            (by omega_using [hfit, eS, hL])
        · rw [hu.k1.sp]
          exact (hst.sub_right (Offset.sub_base S (by simp only [Layout.oTop]; omega_using []))).symm
    · rw [hroot]
      have e : bytesAt u.mem (at' S Layout.oSkSeed) p.n = bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n :=
        hu.k1.keys 0 (by decide)
      rw [e]

/-! ## The keys out, and the caller's registers back -/

/-- `K` strings of `n` bytes, 32 apart from `S + o`, copied to `D`, at any
address, `n` apart. -/
theorem copyOut_ok (hz : Sz p) {d : Reg} (hd : d ∉ tmpU) {K o : Nat} (hKo : o + 32 * K ≤ 2048)
    {s : State} {S D : Addr} (hS : s.gpr .s2 = S) (hD : s.gpr d = D) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) (ho : o % 8 = 0)
    (hDw : (⟨D, K * p.n⟩ : Region) ∈ s.wr) (hDf : D.toNat + K * p.n ≤ 2 ^ 64)
    (hdis : Region.Disjoint ⟨D, K * p.n⟩ ⟨S, 65536⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Keep tmpU s s' → Frame [⟨D, K * p.n⟩] s.mem s'.mem →
      (∀ c < K, bytesAt s'.mem (D + BitVec.ofNat 64 (p.n * c)) p.n = bytesAt s.mem (at' S (o + 32 * c)) p.n) →
      WP isa (.block is) s' Q) :
    WP isa (.block ((List.range K).flatMap (fun c => copyWordsUD d (p.n * c) .s2 (o + 32 * c) (p.n / 8)) ++ is))
      s Q := by
  have hn32 := hz.n32
  have e8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun c t => Keep tmpU s t ∧ Frame [⟨D, K * p.n⟩] s.mem t.mem ∧
      ∀ c' < c, bytesAt t.mem (D + BitVec.ofNat 64 (p.n * c')) p.n = bytesAt s.mem (at' S (o + 32 * c')) p.n)
    K ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩ fun c hc t ⟨kt, ft, bt⟩ => ?_)
    fun t ⟨kt, ft, bt⟩ => k t kt ft bt
  show WP isa (.block (copyWordsUD d (p.n * c) .s2 (o + 32 * c) (p.n / 8))) t _
  rw [← List.append_nil (copyWordsUD _ _ _ _ _)]
  have gS : t.gpr .s2 = S := by rw [kt.get _ (by decide), hS]
  have gD : t.gpr d = D := by rw [kt.get _ hd, hD]
  have hnc : p.n * c + p.n ≤ K * p.n :=
    calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
      _ ≤ p.n * K := Nat.mul_le_mul_left _ hc
      _ = K * p.n := Nat.mul_comm _ _
  have hKn : K * p.n ≤ 64 * 32 := Nat.mul_le_mul (by omega_using [hKo]) hn32
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [kt.wr]; exact hw
  have hsrc : ∀ {c' : Nat}, c' < K → bytesAt t.mem (at' S (o + 32 * c')) p.n = bytesAt s.mem (at' S (o + 32 * c')) p.n :=
    fun hc' => bytesAt_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hdis.symm.sub_left (Offset.sub_base S (by omega_using [hc', hKo, hn32])))
      (by omega_using [hn32])
  refine copyWordsUD_ok (t := d) (sr := .s2) hd (by decide) (by omega_using [hc, hKo, hn32, e8])
    (by omega_using [hnc, hn32, e8, hKn])
    (by rw [gS]; exact al_at hal (by omega_using [hfit, hKo, hc]) (by omega_using [ho]))
    (by rw [gS, gD]; exact ⟨in_scr' hwt (by omega_using [hc, hKo, hn32, e8]),
      ⟨_, by rw [kt.wr]; exact hDw, Offset.contains_base D (by omega_using [hnc, e8]) (by omega_using [hnc, hKn])⟩,
      (hdis.sub_left (Offset.sub_base D (by omega_using [hnc, e8]))).sub_right
        (Offset.sub_base S (by omega_using [hc, hKo, hn32, e8])), by omega_using [hn32, e8]⟩)
    fun t' k' f' v' => WP.block_nil ⟨(kt.trans k').mono (by simp), ft.trans ?_, fun c' hc' => ?_⟩
  · rw [gD, e8] at f'
    exact f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base D hnc⟩
  · rw [gD, gS, e8] at v'
    rw [gD, e8] at f'
    by_cases e : c' = c
    · subst e; rw [v', hsrc hc]
    · have hc'' : c' < c := by omega_using [hc', e]
      have hnc'' : p.n * c' + p.n ≤ p.n * c :=
        calc p.n * c' + p.n = p.n * (c' + 1) := (Nat.mul_succ _ _).symm
          _ ≤ p.n * c := Nat.mul_le_mul_left _ hc''
      rw [bytesAt_frame f' (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint D (.inl hnc'') (by omega_using [hnc'', hnc, hDf]) (by omega_using [hnc, hDf]))
        (by omega_using [hn32])]
      exact bt c' hc''

/-- The root of the top layer's tree, at the address the code sets. -/
theorem root_adrs (p : Params) (skSeed pkSeed : List Byte) :
    xmssNode p skSeed 0 p.hp pkSeed (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0)) =
      xmssNode p skSeed 0 p.hp pkSeed (setLayerAddress adrsZero (p.d - 1)) := by
  refine Proof.SlhDsa.xmssNode_congr (p := p) skSeed pkSeed ?_ ?_ ?_ p.hp 0
  · simp [treeAdrs, Proof.SlhDsa.layerTree, toByte]
  · simp [setLayerAddress, setBytes, adrsZero, toByte]
  · simp [treeAdrs, Proof.SlhDsa.layerTree, setLayerAddress, setBytes, adrsZero, Proof.SlhDsa.toByte_zero,
      Proof.SlhDsa.toByte_length]

theorem topSaved_nodup : topSaved.Nodup := by decide

/-- `PK.root` to `oPkRoot`, the keys out to `sk` and `pk`, the caller's
registers back: `slh_keygen_internal`'s keys, and the calling convention. -/
theorem tail_ok (hz : Sz p) {σ : State} {S : Addr} (hK : KG p σ) (hS : σ.gpr .a3 = S) {u : State}
    (hu : K4 p σ S u) :
    WP isa (.block (copyWords .s2 Layout.oPkRoot .s2 Layout.oMsg (p.n / 8) ++ Shake.writeKeys p ++
      restoreRegsAt Layout.oTop topSaved)) u fun t => abiPreserved σ t ∧ (kgK p).post σ t := by
  have hn32 := hz.n32
  have e8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have hw : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [hu.k1.wr, hK.wr, hS]; simp
  have eR : Layout.oPkRoot = 736 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have eK : Layout.oKeys = 640 := rfl
  have eT : Layout.oTop = 512 := rfl
  have hlen : topSaved.length = 8 := rfl
  have dSK : Region.Disjoint ⟨σ.gpr .a1, 4 * p.n⟩ ⟨S, 65536⟩ := by rw [← hS]; exact hK.d_sk_scr
  have dPK : Region.Disjoint ⟨σ.gpr .a2, 2 * p.n⟩ ⟨S, 65536⟩ := by rw [← hS]; exact hK.d_pk_scr
  rw [List.append_assoc]
  refine copyWords_ok (t := .s2) (sr := .s2) (by decide) (by decide) (by rw [eM]; omega_using [hn32, e8])
    (by rw [eR]; omega_using [hn32, e8]) (by rw [hu.k1.s2]; exact al_at hal (by omega_using [hfit, eM]) (by decide))
    (by rw [hu.k1.s2]; exact al_at hal (by omega_using [hfit, eR]) (by decide))
    (by rw [hu.k1.s2]; exact ⟨in_scr' hw (by rw [eM]; omega_using [hn32, e8]), in_scr hw (by rw [eR]; omega_using [hn32, e8]),
      Offset.disjoint S (.inl (by rw [eR, eM]; omega_using [hn32, e8])) (by omega_using [hfit, eR, hn32, e8])
        (by omega_using [hfit, eM, hn32, e8]), by omega_using [hn32, e8]⟩) fun s₁ k₁ f₁ v₁ => ?_
  rw [hu.k1.s2, e8] at f₁ v₁
  unfold Shake.writeKeys
  rw [List.append_assoc]
  have g₁ : ∀ r, r ≠ .t6 → s₁.gpr r = u.gpr r := fun r h => k₁.get r (by simpa using h)
  refine copyOut_ok hz (d := .s3) (K := 4) (o := Layout.oKeys) (by decide) (by rw [eK]; decide)
    (by rw [g₁ _ (by decide), hu.k1.s2]) (by rw [g₁ _ (by decide), hu.k1.s3])
    (by rw [k₁.wr]; exact hw) hfit hal (by decide) (by rw [k₁.wr, hu.k1.wr, hK.wr]; simp [Params.skLen])
    (by have := hK.f_sk; simp only [Params.skLen] at this; exact this) dSK fun s₂ k₂ f₂ v₂ => ?_
  refine copyOut_ok hz (d := .s4) (K := 2) (o := Layout.oKeys + 64) (by decide) (by rw [eK]; decide)
    (by rw [k₂.get _ (by decide), g₁ _ (by decide), hu.k1.s2]) (by rw [k₂.get _ (by decide), g₁ _ (by decide), hu.k1.s4])
    (by rw [k₂.wr, k₁.wr]; exact hw) hfit hal (by decide) (by rw [k₂.wr, k₁.wr, hu.k1.wr, hK.wr]; simp [Params.pkLen])
    (by have := hK.f_pk; simp only [Params.pkLen] at this; exact this) dPK fun s₃ k₃ f₃ v₃ => ?_
  have g₃ : ∀ r, r ∉ [Reg.t6] ++ tmpU ++ tmpU → s₃.gpr r = u.gpr r := fun r h => ((k₁.trans k₂).trans k₃).get r h
  have scr₃ : ∀ {o l : Nat}, o + l ≤ 65536 → l ≤ 2 ^ 64 → (o + l ≤ Layout.oPkRoot ∨ Layout.oPkRoot + p.n ≤ o) →
      bytesAt s₃.mem (at' S o) l = bytesAt u.mem (at' S o) l := fun {o l} h hl h' => by
    rw [bytesAt_frame f₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dPK.symm.sub_left (Offset.sub_base S h))
        hl,
      bytesAt_frame f₂ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact (dSK.symm.sub_left (Offset.sub_base S h)))
        hl,
      bytesAt_frame f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S h' (by omega_using [h, hfit]) (by omega_using [hfit, eR, hn32])) hl]
  have rd₃ : ∀ {o : Nat}, o + 8 ≤ Layout.oPkRoot →
      s₃.mem.readW (at' S o) 64 = u.mem.readW (at' S o) 64 := fun {o} h => by
    rw [readW_frame f₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact dPK.symm.sub_left (Offset.sub_base S (by omega_using [h, eR]))),
      readW_frame f₂ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact dSK.symm.sub_left (Offset.sub_base S (by omega_using [h, eR]))),
      readW_frame f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (.inl h) (by omega_using [h, hfit, eR]) (by omega_using [hfit, eR, hn32]))]
  have gS₃ : s₃.gpr .s2 = S := by rw [g₃ _ (by decide), hu.k1.s2]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ s₃.wr := by rw [k₃.wr, k₂.wr, k₁.wr]; exact hw
  rw [← List.append_nil (restoreRegsAt _ _)]
  refine restoreRegsAt_ok topSaved_nodup (by rw [eT, hlen]; decide)
    (by rw [gS₃]; exact al_at hal (by omega_using [hfit, eT]) (by decide))
    (by rw [gS₃, hlen]; exact in_scr' hw₃ (by rw [eT]; decide)) fun t o v => WP.block_nil ?_
  rw [gS₃] at v
  have hsv : ∀ i (h : i < topSaved.length), t.gpr topSaved[i] = σ.gpr topSaved[i] := fun i h => by
    rw [v i h, rd₃ (by rw [eT, eR]; rw [hlen] at h; omega_using [h]), hu.k1.saved i h]
  refine ⟨⟨fun r hr => ?_, by rw [o.sp, k₃.sp, k₂.sp, k₁.sp, hu.k1.sp], ?_⟩, ?_⟩
  · by_cases hr' : r ∈ topSaved
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'; exact hsv i hi
    · have hk : r ∈ kept := by revert hr hr'; revert r; decide
      rw [o.get r hr', g₃ r (by revert hk; revert r; decide), hu.k1.keep r hk]
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show Reg.ra ∈ topSaved by decide)
    rw [← e]; exact hsv i hi
  · show (bytesAt t.mem (σ.gpr .a1) p.skLen, bytesAt t.mem (σ.gpr .a2) p.pkLen) = kgOut p σ
    have s1k : ∀ c < 3, bytesAt s₁.mem (at' S (Layout.oKeys + 32 * c)) p.n =
        bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
      rw [bytesAt_frame f₁ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint S (.inl (by rw [eK, eR]; omega_using [hc, hn32])) (by omega_using [hfit, eK, hc, hn32])
            (by omega_using [hfit, eR, hn32])) (by omega_using [hn32])]
      exact hu.k1.keys c hc
    have s1r : bytesAt s₁.mem (at' S (Layout.oKeys + 32 * 3)) p.n = xmssNode p
        (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) 0 p.hp (pkOf p σ)
        (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0)) := v₁.trans hu.root
    have s2s : ∀ {o : Nat}, o + p.n ≤ 65536 → bytesAt s₂.mem (at' S o) p.n = bytesAt s₁.mem (at' S o) p.n :=
      fun h => bytesAt_frame f₂ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dSK.symm.sub_left (Offset.sub_base S h))
        (by omega_using [hn32])
    have sk_i : ∀ c < 4, bytesAt t.mem (σ.gpr .a1 + BitVec.ofNat 64 (p.n * c)) p.n =
        bytesAt s₁.mem (at' S (Layout.oKeys + 32 * c)) p.n := fun c hc => by
      have hnc : p.n * c + p.n ≤ 4 * p.n :=
        calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
          _ ≤ p.n * 4 := Nat.mul_le_mul_left _ hc
          _ = 4 * p.n := Nat.mul_comm _ _
      rw [o.mem, bytesAt_frame f₃ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact hK.d_sk_pk.sub_left (Offset.sub_base _ (by simp only [Params.skLen]; exact hnc)))
          (by omega_using [hn32]), v₂ c hc]
    have pk_i : ∀ c < 2, bytesAt t.mem (σ.gpr .a2 + BitVec.ofNat 64 (p.n * c)) p.n =
        bytesAt s₁.mem (at' S (Layout.oKeys + 64 + 32 * c)) p.n := fun c hc => by
      rw [o.mem, v₃ c hc, s2s (by rw [eK]; omega_using [hc, hn32])]
    have p0 : bytesAt s₁.mem (at' S (Layout.oKeys + 64 + 32 * 0)) p.n =
        bytesAt s₁.mem (at' S (Layout.oKeys + 32 * 2)) p.n := rfl
    have p1 : bytesAt s₁.mem (at' S (Layout.oKeys + 64 + 32 * 1)) p.n =
        bytesAt s₁.mem (at' S (Layout.oKeys + 32 * 3)) p.n := rfl
    rw [show p.skLen = 4 * p.n from rfl, show p.pkLen = 2 * p.n from rfl, bytesAt_four, bytesAt_two,
      sk_i 0 (by decide), sk_i 1 (by decide), sk_i 2 (by decide), sk_i 3 (by decide), pk_i 0 (by decide),
      pk_i 1 (by decide), p0, p1, s1k 0 (by decide), s1k 1 (by decide), s1k 2 (by decide), s1r]
    simp only [kgOut, keyGenInternal]
    rw [chunk_bytesAt _ _ (c := 3) (by decide), chunk_bytesAt _ _ (c := 3) (by decide),
      chunk_bytesAt _ _ (c := 3) (by decide), root_adrs]

/-! ## The function -/

/-- What key generation needs of its parameter set and functions: the
sizes, the heights of the trees and the number of layers, `thash` verified
with the stack it takes, and `prepCall`. -/
structure KgOk (p : Params) (f : Shake.Fns) : Prop where
  sz : Sz p
  hp2 : 2 ≤ p.hp
  hp9 : p.hp ≤ 9
  d1 : 1 ≤ p.d
  d : p.d - 1 < 2048
  t4 : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)
  t4d : sdepth f.t4 ≤ t4Stack
  prep : PrepOk p f

/-- `Impl.SlhDsa.RISCV64.Shake.keyGen` from `kgK`'s precondition: its
postcondition and the calling convention. -/
theorem keyGen_wp {f : Shake.Fns} (h : KgOk p f) {σ : State} (hK : KG p σ) :
    WP isa (Shake.keyGen p f) σ fun s' => abiPreserved σ s' ∧ (kgK p).post σ s' := by
  unfold Shake.keyGen
  refine WP.seq (WP.mono (pro_ok h.sz hK) fun u₁ h₁ => ?_)
  refine WP.seq (WP.mono (prep_ok h.sz h.prep hK rfl h₁) fun u₂ ⟨h₂, r₂⟩ => ?_)
  refine WP.seq (WP.mono (mid_ok h.sz h.d1 h.d hK rfl h₂ r₂) fun u₃ h₃ => ?_)
  refine WP.seq (WP.mono (call_ok h.sz h.hp2 h.hp9 h.t4 h.t4d hK rfl h₃) fun u₄ h₄ => ?_)
  exact tail_ok h.sz hK rfl h₄

/-! ## Constant time -/

/-- The parameter sets registered on RISC-V. -/
abbrev Sets4 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

section
variable {P : State → State → Prop}

theorem ct_pro (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3], x.gpr r = y.gpr r) :
    RelCT isa P (.block (saveRegsAt Layout.oTop .a3 topSaved ++
      ([Thash4.mov .s2 .a3, Thash4.mov .s3 .a1, Thash4.mov .s4 .a2] : List Instr) ++
      (List.range 3).flatMap (fun c => copyWordsU .s2 (Layout.oKeys + 32 * c) .a0 (p.n * c) (p.n / 8))))
      fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_mid (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Shake.seedLanes p ++ ([.li .t3 (p.d - 1), .li .t4 0] : List Instr) ++ Shake.treeLanes p .t3 .t4 ++
      ([Thash4.mov .a0 .s2] : List Instr) ++ movOnes32 .a1 ++ lea .a2 .s2 Layout.oSigTmp)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_tail (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (copyWords .s2 Layout.oPkRoot .s2 Layout.oMsg (p.n / 8) ++ Shake.writeKeys p ++
      restoreRegsAt Layout.oTop topSaved)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

end

/-- `keyGen` is constant time: its timing depends only on the pointers. -/
theorem keyGen_ct (hp : Sets4 p) {f : Shake.Fns} (h : KgOk p f) (hpct : PrepCT f) :
    ConstantTime isa (kgK p).pre (kgK p).pub (Shake.keyGen p f) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p0, p1, p2, p3, psp⟩ := hpub
  have hK₁ : KG p s₁ := h₁
  have hK₂ : KG p s₂ := h₂
  obtain ⟨S, hS₁⟩ : ∃ S, s₁.gpr .a3 = S := ⟨_, rfl⟩
  have hS₂ : s₂.gpr .a3 = S := by rw [← p3, hS₁]
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Shake.keyGen p f) fun _ _ => True := by
    unfold Shake.keyGen
    refine relSeq (B₁ := K1 p s₁ S) (B₂ := K1 p s₂ S)
      (ct_pro hp fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, psp], fun r hr => ?_⟩)
      (fun x hx => by rw [hx, ← hS₁]; exact pro_ok h.sz hK₁)
      (fun y hy => by rw [hy, ← hS₂]; exact pro_ok h.sz hK₂) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hx, hy, p0]
      · rw [hx, hy, p1]
      · rw [hx, hy, p2]
      · rw [hx, hy, p3]
    refine relSeq (B₁ := fun t => K1 p s₁ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (pkOf p s₁))
      (B₂ := fun t => K1 p s₂ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (pkOf p s₂))
      (hpct fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, psp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx.s2, hy.s2]⟩)
      (fun x hx => prep_ok h.sz h.prep hK₁ hS₁ hx) (fun y hy => prep_ok h.sz h.prep hK₂ hS₂ hy) ?_
    refine relSeq (B₁ := K3 p s₁ S) (B₂ := K3 p s₂ S)
      (ct_mid hp fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.sp, hy.1.sp, psp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx.1.s2, hy.1.s2]⟩)
      (fun x hx => mid_ok h.sz h.d1 h.d hK₁ hS₁ hx.1 hx.2) (fun y hy => mid_ok h.sz h.d1 h.d hK₂ hS₂ hy.1 hy.2) ?_
    refine relSeq (B₁ := K4 p s₁ S) (B₂ := K4 p s₂ S)
      (RelCT.call (XmssTree.xmss_correct h.sz h.t4 h.t4d f.t4name f.wotsName f.levelsName h.hp2 h.hp9)
        (XmssTree.xmss_ct h.sz h.t4 h.t4d f.t4name f.wotsName f.levelsName h.hp2 h.hp9) [] (callW p S)
        fun x y ⟨hx, hy⟩ => ?_)
      (fun x hx => call_ok h.sz h.hp2 h.hp9 h.t4 h.t4d hK₁ hS₁ hx)
      (fun y hy => call_ok h.sz h.hp2 h.hp9 h.t4 h.t4d hK₂ hS₂ hy)
      (ct_tail hp fun x y ⟨hx, hy⟩ => ⟨by rw [hx.k1.sp, hy.k1.sp, psp], fun r hr => ?_⟩)
    · obtain ⟨q₁, c₁, w₁⟩ := call_pre h.sz h.hp9 hK₁ hS₁ hx
      obtain ⟨q₂, c₂, w₂⟩ := call_pre h.sz h.hp9 hK₂ hS₂ hy
      refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
      simp only [xmssContract, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp]
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), hx.a0, hy.a0, hx.a2, hy.a2, hx.k1.sp, hy.k1.sp, psp]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx.k1.s2, hy.k1.s2]
      · rw [hx.k1.s3, hy.k1.s3, p1]
      · rw [hx.k1.s4, hy.k1.s4, p2]
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- `vg_slhdsa_*_keygen` for `p`, with functions `f` that `KgOk` and
`PrepCT` hold of, meets `keyGenContract` in constant time. -/
theorem keyGen_verified (hp : Sets4 p) {f : Shake.Fns} (h : KgOk p f) (hpct : PrepCT f) :
    Verified RISCV64.target (Shake.keyGen p f) (Spec.SlhDsa.keyGenContract p RISCV64.abi 608) :=
  Verified.of_correct (k := kgK p) (fun _ hs => by
    obtain ⟨t, s', e, ha, hq⟩ := keyGen_wp h hs
    exact ⟨t, s', e, ha, hq⟩) (keyGen_ct hp h hpct) (kg_implies h.sz)

end

/-! ## The registered parameter sets -/

theorem kgOk_shake (p : Params) (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) (set : String) :
    KgOk p (Fn.shakeFns p set) := by
  have hf : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, prepOk_shake hf set⟩
  · rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, .inl rfl⟩
  · rcases hp with rfl | rfl | rfl <;> decide
  · rcases hp with rfl | rfl | rfl <;> decide
  · rcases hp with rfl | rfl | rfl <;> decide
  · rcases hp with rfl | rfl | rfl <;> decide
  · show Verified RISCV64.target (Thash4.thash 4 p.n) (thash4Contract (famOf p) 4 p.n)
    rw [famOf_shake hf]; exact thash_verified 4 p.n (.inr rfl) hn
  · show sdepth (Thash4.thash 4 p.n) ≤ t4Stack
    exact Nat.le_of_eq (thash_sdepth 4 p.n (.inr rfl) hn)

theorem kgOk_sha2 (set : String) : KgOk sha2_128s (Fn.sha2Fns sha2_128s set) :=
  ⟨⟨by decide, by decide, by decide, .inr rfl⟩, by decide, by decide, by decide, by decide,
    thashSha2_verified 4 (.inr rfl),
    by show sdepth (Thash4Sha2.thash 4) ≤ t4Stack; rw [thashSha2_sdepth 4 (.inr rfl)]; decide,
    prepOk_sha2 set⟩

/-! ## Without secret residue -/

theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) : bytesAt m₂ q n = bytesAt m₁ q n := by
  simp only [bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

open VG.RISCV64.Scrub in
theorem keyGenOut (p : Params) (stack : Nat) :
    PostOut (keyGenContract p RISCV64.abi stack) ((keyGenSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seeds, sk, pk, scr], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      revert h
      show (bytesAt m₁ sk p.skLen, bytesAt m₁ pk p.pkLen) = _ → (bytesAt m₂ sk p.skLen, bytesAt m₂ pk p.pkLen) = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact id

/-! The parameter sets, as their registrations name them. -/

open VG.RISCV64.Scrub in
theorem keyGen128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.keyGen shake_128s (Fn.shakeFns shake_128s "128s"))
      (keyGenShake_128sApi.contract RISCV64.abi 608) 0 :=
  verifiedScrubbedAll (api := keyGenShake_128sApi)
    { code := Shake.keyGen shake_128s (Fn.shakeFns shake_128s "128s")
      contract := keyGenShake_128sApi.contract RISCV64.abi 608
      verified := keyGen_verified (.inl rfl) (kgOk_shake _ (.inl rfl) _) (prepCT_shake _ _) }
    (keyGenOut _ 608) (show scrubSide (Shake.keyGen shake_128s (Fn.shakeFns shake_128s "128s")) 608 0 [] = true by
      lit_decide)

open VG.RISCV64.Scrub in
theorem keyGen128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.keyGen shake_128f (Fn.shakeFns shake_128f "128f"))
      (keyGenShake_128fApi.contract RISCV64.abi 608) 0 :=
  verifiedScrubbedAll (api := keyGenShake_128fApi)
    { code := Shake.keyGen shake_128f (Fn.shakeFns shake_128f "128f")
      contract := keyGenShake_128fApi.contract RISCV64.abi 608
      verified := keyGen_verified (.inr (.inl rfl)) (kgOk_shake _ (.inr (.inl rfl)) _) (prepCT_shake _ _) }
    (keyGenOut _ 608) (show scrubSide (Shake.keyGen shake_128f (Fn.shakeFns shake_128f "128f")) 608 0 [] = true by
      lit_decide)

open VG.RISCV64.Scrub in
theorem keyGen256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.keyGen shake_256s (Fn.shakeFns shake_256s "256s"))
      (keyGenShake_256sApi.contract RISCV64.abi 608) 0 :=
  verifiedScrubbedAll (api := keyGenShake_256sApi)
    { code := Shake.keyGen shake_256s (Fn.shakeFns shake_256s "256s")
      contract := keyGenShake_256sApi.contract RISCV64.abi 608
      verified := keyGen_verified (.inr (.inr (.inl rfl))) (kgOk_shake _ (.inr (.inr rfl)) _) (prepCT_shake _ _) }
    (keyGenOut _ 608) (show scrubSide (Shake.keyGen shake_256s (Fn.shakeFns shake_256s "256s")) 608 0 [] = true by
      lit_decide)

open VG.RISCV64.Scrub in
theorem keyGenSha2_128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.keyGenSha2 sha2_128s (Fn.sha2Fns sha2_128s "128s"))
      (keyGenSha2_128sApi.contract RISCV64.abi 608) 0 :=
  verifiedScrubbedAll (api := keyGenSha2_128sApi)
    { code := Shake.keyGen sha2_128s (Fn.sha2Fns sha2_128s "128s")
      contract := keyGenSha2_128sApi.contract RISCV64.abi 608
      verified := keyGen_verified (.inr (.inr (.inr rfl))) (kgOk_sha2 _) (prepCT_sha2 _) }
    (keyGenOut _ 608) (show scrubSide (Shake.keyGen sha2_128s (Fn.sha2Fns sha2_128s "128s")) 608 0 [] = true by
      lit_decide)

end VG.Proof.SlhDsa.RISCV64.KeyGen
