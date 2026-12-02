module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyCT
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyCT
meta import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
meta import VerifiedGarbage.Impl.AesGcm.X86_64
meta import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
import VerifiedGarbage.Proof.Framework.X86_64.CallSp
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Fn
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Callee
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Impl.Aes.X86_64.Alloc
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
meta import VerifiedGarbage.Proof.Framework.X86_64.CallSp
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Env
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.Cmac.Stream
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Callee
meta import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Impl.Aes.X86_64.Alloc

/-! ### `AesGcm.X86_64.Gather.SplitCT`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.Gather.SplitCall`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.Gather.SplitCallee`, which this module and modules that import it used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: `vg_aes_gcm_seal_split` called

Untrusted: everything here is checked by Lean. `vg_aes_gcm_seal_gather`
copies the slices after the first of a short text to the output and
encrypts the text by a call of `vg_aes_gcm_seal_split` (or of its instance
for the key context of `vg_aes_gcm_init_precomputed`) from the first slice
where it is and the rest at the output, an artifact with its working space
in a frame of its own; so what the proof needs of it is its shared contract
(`Spec/Gcm/OutOfPlace.lean`), in the terms of this target, as
`SealCallee.lean` does for `vg_aes_gcm_seal` (`splitK`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64
open VG.Impl.AesGcm.X86_64 (Fn)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args ret rounds)

/-! ## `vg_aes_gcm_seal_split(ctx = rdi, rounds = rsi, nonce = rdx, nonce_len = rcx, aad = r8,
aad_len = r9, src = [rsp + 8], src_len = [rsp + 16], dst = [rsp + 24], len = [rsp + 32],
tag = [rsp + 40])` -/

/-- What a call of `vg_aes_gcm_seal_split` needs, for a key context of kind
`M`: the layout of its shared contract with 2672 bytes of stack. -/
def splitPreK (M : CtxMode) (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .rdi, M.len⟩
  let nonce : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
  let aad : Region := ⟨s.gpr .r8, (s.gpr .r9).toNat⟩
  let src : Region := ⟨arg s 0, (arg s 1).toNat⟩
  let data : Region := ⟨arg s 2, (arg s 3).toNat⟩
  let tag : Region := ⟨arg s 4, 16⟩
  let stk : Region := below (s.gpr .rsp) 2672
  s.rd = [ctx, nonce, aad, src, args s 5] ∧ s.wr = [data, tag] ∧
    ctx.Disjoint data ∧ ctx.Disjoint tag ∧ nonce.Disjoint data ∧ nonce.Disjoint tag ∧
    aad.Disjoint data ∧ aad.Disjoint tag ∧ src.Disjoint data ∧ src.Disjoint tag ∧ data.Disjoint tag ∧
    data.Disjoint (args s 5) ∧ tag.Disjoint (args s 5) ∧
    (ret s).Disjoint ctx ∧ (ret s).Disjoint nonce ∧ (ret s).Disjoint aad ∧ (ret s).Disjoint src ∧
    (ret s).Disjoint data ∧ (ret s).Disjoint tag ∧ (ret s).Disjoint (args s 5) ∧
    stk.Disjoint ctx ∧ stk.Disjoint nonce ∧ stk.Disjoint aad ∧ stk.Disjoint src ∧ stk.Disjoint data ∧
    stk.Disjoint tag ∧ stk.Disjoint (args s 5) ∧
    (s.gpr .rdi).toNat + M.len ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + (s.gpr .rcx).toNat ≤ 2 ^ 64 ∧
    (s.gpr .r8).toNat + (s.gpr .r9).toNat ≤ 2 ^ 64 ∧ (arg s 0).toNat + (arg s 1).toNat ≤ 2 ^ 64 ∧
    (arg s 2).toNat + (arg s 3).toNat ≤ 2 ^ 64 ∧ (arg s 4).toNat + 16 ≤ 2 ^ 64 ∧
    2672 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 48 ≤ 2 ^ 64 ∧ rounds s ∧
    (arg s 1).toNat ≤ (arg s 3).toNat ∧ M.ok s.mem (s.gpr .rdi)

def splitPubK (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧
    arg s₁ 3 = arg s₂ 3 ∧ arg s₁ 4 = arg s₂ 4 ∧ s₁.mxcsr = s₂.mxcsr

def splitK (M : CtxMode) : Contract isa where
  pre := splitPreK M
  post := (Proof.AesGcm.sealSplitX86_64M M).post
  pub := splitPubK

/-! ## The function called -/

abbrev SplitFn (M : CtxMode) := CallFn (splitK M) 2672

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-! ### `AesGcm.X86_64.Gather.SplitPath`, which this module and modules that import it used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: a short copy, to `vg_aes_gcm_seal_split`

Untrusted: everything here is checked by Lean. What each block of the path
of a text whose slices after the first are fewer than `t` bytes does, from
the arguments kept in `work`: the test (`splitTest_wp`), the nonce and the
first slice kept, and the gathering's registers for the slices after it
(`splitEntry_ok`, `splitFirst_ok`, `splitKeep_ok`), what the gathering
needs (`splitGatherPre`) and leaves (`split_after`), and the arguments of
`vg_aes_gcm_seal_split` (`splitArgs_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (GatherPre GKeeps gatherRegs frame_of)
open VG.Spec.Aes (bytesAt)
open VG.WriteBytes
open VG.Spec.Gcm (gathered gatheredLen)

/-! ## The slices after the first -/

section
variable (s : State)

/-- The slices skipped: the first, if any. -/
abbrev k0 : Nat := if Cnt s = 0 then 0 else 1
/-- The first slice's length (0 if there is none) and address (the descriptors' if none). -/
abbrev fl : Nat := gl s (k0 s)
abbrev fb : Addr := if Cnt s = 0 then Src s else sb s 0

theorem k0_le : k0 s ≤ Cnt s := by unfold k0; split <;> omega_arith

theorem fl_eq : fl s = if Cnt s = 0 then 0 else sl s 0 := by
  unfold fl k0; split
  · exact gl_zero
  · rw [gl_succ, gl_zero, Nat.zero_add]

end

/-! ## The test -/

section
variable {M : CtxMode} {s : State} (hp : SG M s)
include hp

theorem fl_le : fl s ≤ L s := gl_le hp (k0_le s)

end

/-! ## The nonce and the first slice kept -/

/-- `CBase`, with the first slice's address and length kept in the
streaming state's slots after the nonce. -/
structure PBase (s : State) (st : State) : Prop extends CBase s st where
  first : st.mem.readW (St s + BitVec.ofNat 64 16) 64 = fb s
  firstLen : st.mem.readW (St s + BitVec.ofNat 64 24) 64 = BitVec.ofNat 64 (fl s)

section
variable {M : CtxMode} {s : State} (hp : SG M s)
include hp

/-- `PBase`, with the slices after the first gathered in the output after it. -/
structure SPBase (s : State) (st : State) : Prop extends PBase s st where
  out : bytesAt st.mem (Dst s + BitVec.ofNat 64 (fl s)) (L s - fl s) =
    gathered 64 s.mem (Src s + BitVec.ofNat 64 (16 * k0 s)) (Cnt s - k0 s)

end

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the call of `vg_aes_gcm_seal_split`

Untrusted: everything here is checked by Lean. The call of
`vg_aes_gcm_seal_split` on the first slice where it is and the slices after
it gathered in the output after it, with `src`, `src_len`, `dst`, `len` and
`tag` pushed for it and `ctx` and `rounds` loaded from `work` above them
(`splitCall_ok`): what it needs, from the layout of the entry state `s`
(`splitPre_of`), and that what it leaves is what `vg_aes_gcm_seal_gather`
must (`Done`); and the whole path of such a text (`copySplit_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gathered)
open VG.Proof.AesGcm.X86_64.StreamTo (covers_cons' covers_nil' sub_add_ofNat stackArg_entry)

/-- `SPBase` through code that changes no memory, `rsp` or callee-saved register. -/
theorem SPBase.regs {s st st' : State} (h : SPBase s st) (hm : st'.mem = st.mem)
    (hcs : ∀ r ∈ calleeSaved, st'.gpr r = st.gpr r) (hrd : st'.rd = st.rd) (hwr : st'.wr = st.wr)
    (hmx : st'.mxcsr = st.mxcsr) : SPBase s st' :=
  ⟨⟨⟨h.toBase.regs hm hcs hrd hwr hmx, hm ▸ h.nonce, hm ▸ h.nonceLen⟩, hm ▸ h.first, hm ▸ h.firstLen⟩, hm ▸ h.out⟩

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: constant time of a short copy to `vg_aes_gcm_seal_split`

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments and descriptors test the same number of bytes after
the first slice, whose length is in a descriptor (`splitTest_rel`), and so
take the same path; a short one copies the slices after the first and calls
`vg_aes_gcm_seal_split` with the same public arguments in both
(`copySplit_rel`), from states the correctness proof describes, related as
`CopyCT.lean` relates them (`Eq2`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT)
open VG.Proof.AesGcm.X86_64 (rel_block_split)

section
variable {s₀ s₀' : State} (pb : Pub s₀ s₀')
include pb

theorem Pub.eK0 : k0 s₀' = k0 s₀ := by simp only [k0, pb.cnt]

theorem Pub.eFl : fl s₀' = fl s₀ := by
  unfold fl
  rw [pb.eK0]; exact pb.gl (k0_le s₀)

end

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-! ### `AesGcm.X86_64.Gather.Front`, which only this module used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the test of a TLS record's text

Untrusted: everything here is checked by Lean. What `frontTest long`
computes from the public arguments of the entry state (`frontGo`), in one
run (`frontTest_wp`) and in two runs with the same public arguments
(`frontTest_rel`, which take the same path: `Pub.eFront`), leaving the
entry state but for `rax`, `r10`, `r11` and the flags (`Same`). The test
only chooses between paths that are correct for any text, so `frontGo` is
what the code computes, not a statement of it; what the path it chooses
needs follows from it (`front_facts`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT)
open VG.Proof.AesGcm.X86_64 (rel_block_split)

/-- A `cmov`'s state, with the write folded into the register's value. -/
theorem ite_setReg (c : Prop) [Decidable c] (s : State) (r : Reg) (v : BitVec 64) :
    (if c then s.setReg r v else s) = s.setReg r (if c then v else s.gpr r) := by
  by_cases h : c <;> simp [h, setReg_self]

/-! ## What the test computes -/

/-- `r11` after `frontArgs`, from the nonce's length `n`, the additional
data's `al` and the slices' `c`. -/
def fA (n al c : BitVec 64) : BitVec 64 :=
  if (!decide ((c - 1#64).toNat < (2#64).toNat)) = true then c - 1#64
  else if (!decide (al.toNat < (17#64).toNat)) = true then al else n - 12#64

/-- `r11` after `frontSlice long`, from `r11` before it (`acc`), the
first slice's length `a` and the text's `len`. -/
def fB (long : Bool) (acc a len : BitVec 64) : BitVec 64 :=
  let x := a >>> 4 <<< 4 + 16#64
  let b₁ := acc ||| if (!decide (x.toNat < len.toNat)) = true then acc else x
  b₁ ||| if (!decide (a.toNat < (256#64).toNat)) = true then b₁
    else (if long = true then len ||| BitVec.signExtend 64 (BitVec.ofNat 32 256) else len) >>> 8

/-- `r11` after the tests of `frontCore`. -/
def fR11 (long : Bool) (s : State) : BitVec 64 :=
  if (stackArg s 1 - 1#64).toNat < (2#64).toNat then
    fB long (fA (s.gpr .rcx) (AL s) (stackArg s 1)) (BitVec.ofNat 64 (fl s)) (stackArg s 3)
  else fA (s.gpr .rcx) (AL s) (stackArg s 1)

/-- Whether `frontTest long` takes the path of a TLS record's text. -/
def frontGo (long : Bool) (s : State) : Bool :=
  if long = true ∧ (stackArg s 3).toNat < (256#64).toNat then false
  else (fR11 long s &&& fR11 long s) == 0

theorem Pub.eFront {s₀ s₀' : State} (pb : Pub s₀ s₀') (long : Bool) :
    frontGo long s₀' = frontGo long s₀ := by
  simp only [frontGo, fR11, AL, pb.rcx, pb.r9, pb.a 1 (by decide), pb.a 3 (by decide), pb.eFl]

/-! ## In one run -/

/-- `Same` through code that writes only `rax`, `r10`, `r11` and the flags. -/
theorem Same.step {s st st' : State} (hs : Same s st)
    (g : ∀ r, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → st'.gpr r = st.gpr r) (hm : st'.mem = st.mem)
    (hrd : st'.rd = st.rd) (hwr : st'.wr = st.wr) (hmx : st'.mxcsr = st.mxcsr := by rfl) : Same s st' :=
  ⟨fun r a b c => (g r a b c).trans (hs.gpr r a b c), hm.trans hs.mem, hrd.trans hs.rd, hwr.trans hs.wr,
    hmx.trans hs.mx⟩

/-- The guard reads the stack arguments and the length of the first descriptor. -/
structure FrontRead (s : State) : Prop where
  arg : ∀ i < 6, InRegions (s.rd ++ s.wr) (SP s + BitVec.ofNat 64 (8 * (i + 1))) 8
  sizeR : Cnt s ≠ 0 → InRegions (s.rd ++ s.wr) (Src s + BitVec.ofNat 64 8) 8
  size : Cnt s ≠ 0 → s.mem.readW (Src s + BitVec.ofNat 64 8) 64 = BitVec.ofNat 64 (fl s)
  le : fl s ≤ L s

theorem SG.frontRead {M : CtxMode} {s : State} (hp : SG M s) : FrontRead s := by
  refine ⟨fun _ h => a_in hp h, fun hc => ?_, fun hc => ?_, fl_le hp⟩
  · rw [hp.rd]
    exact ⟨dsR s, by simp, Offset.contains_base _ (by omega_arith) (by have := hp.w_ds; omega_arith)⟩
  · simp only [fl_eq, hc, ↓reduceIte]
    simp [sl, ofNat_toNat]

section
variable {s : State} (hp : FrontRead s)
include hp

omit hp in
theorem same_rsp {st : State} (hs : Same s st) : st.gpr .rsp = s.gpr .rsp := hs.gpr _ (by decide) (by decide) (by decide)

/-- Stack argument `i`, from a state `Same` as the entry. -/
theorem same_a {st : State} (hs : Same s st) {i : Nat} (hi : i < 6) :
    InRegions (st.rd ++ st.wr) (st.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1))) 8 ∧
      st.mem.readW (st.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1))) 64 = stackArg s i := by
  rw [hs.rd, hs.wr, hs.mem, same_rsp hs]; exact ⟨hp.arg _ hi, rfl⟩

/-- The text's length: `CF` if it is shorter than 256 bytes. -/
theorem fLen_ok {st : State} (hs : Same s st) :
    WP isa (.block (frontLen 256)) st fun st' => Same s st' ∧
      st'.cf = some (decide ((stackArg s 3).toNat < (256#64).toNat)) ∧
      st'.zf = some (stackArg s 3 - 256#64 == 0) := by
  obtain ⟨a₃, e₃⟩ := same_a hp hs (i := 3) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by simp only [frontLen]; xrun [a₃, e₃], ?_, ?_, ?_⟩
  · exact hs.step (fun r a _ _ => by simp [gpr_setReg, gpr_arithFlags, a]) (by simp [mem_arithFlags, mem_setReg])
      (by simp [rd_arithFlags, rd_setReg]) (by simp [wr_arithFlags, wr_setReg])
  · simp only [cf_arithFlags]
  · simp only [zf_arithFlags]

/-- The nonce's and the additional data's lengths and the slices. -/
theorem fArgs_ok {st : State} (hs : Same s st) :
    WP isa (.block frontArgs) st fun st' => Same s st' ∧
      st'.cf = some (decide ((stackArg s 1 - 1#64).toNat < (2#64).toNat)) ∧
      st'.gpr .r11 = fA (s.gpr .rcx) (AL s) (stackArg s 1) := by
  obtain ⟨a₁, e₁⟩ := same_a hp hs (i := 1) (by decide)
  have gcx : st.gpr .rcx = s.gpr .rcx := hs.gpr _ (by decide) (by decide) (by decide)
  have g9 : st.gpr .r9 = s.gpr .r9 := hs.gpr _ (by decide) (by decide) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by simp only [frontArgs]; xrun [a₁, e₁, gcx, g9, execCmov, eval, Option.map_some, ite_setReg], ?_, ?_, ?_⟩
  · exact hs.step (fun r a _ c => by simp [gpr_setReg, gpr_arithFlags, a, c])
      (by simp [mem_arithFlags, mem_setReg]) (by simp [rd_arithFlags, rd_setReg]) (by simp [wr_arithFlags, wr_setReg])
  · simp only [cf_arithFlags, cf_setReg]
  · simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ↓reduceIte, ite_true]; rfl

/-- The first slice's length, with one or two slices. -/
theorem fSlice_ok (long : Bool) (hc : Cnt s ≠ 0) {st : State} (hs : Same s st) :
    WP isa (.block (frontSlice long)) st fun st' => Same s st' ∧
      st'.gpr .r11 = fB long (st.gpr .r11) (BitVec.ofNat 64 (fl s)) (stackArg s 3) := by
  obtain ⟨a₀, e₀⟩ := same_a hp hs (i := 0) (by decide)
  obtain ⟨a₃, e₃⟩ := same_a hp hs (i := 3) (by decide)
  have d₈ : InRegions (st.rd ++ st.wr) (Src s + BitVec.ofNat 64 8) 8 := by
    rw [hs.rd, hs.wr]; exact hp.sizeR hc
  have v₈ : st.mem.readW (Src s + BitVec.ofNat 64 8) 64 = BitVec.ofNat 64 (fl s) := by
    rw [hs.mem]; exact hp.size hc
  cases long <;>
  · apply WP.of_runBlock
    refine ⟨_, by
      simp only [frontSlice, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      xrun [a₀, e₀, a₃, e₃, d₈, v₈, execCmov, eval, Option.map_some, ite_setReg], ?_, ?_⟩
    · exact hs.step (fun r a b c => by simp [gpr_setReg, gpr_arithFlags, gpr_setFlags, a, b, c])
        (by simp [mem_arithFlags, mem_setReg, mem_setFlags]) (by simp [rd_arithFlags, rd_setReg, rd_setFlags])
        (by simp [wr_arithFlags, wr_setReg, wr_setFlags])
    · simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, reduceCtorEq, ↓reduceIte, ite_true]; rfl

omit hp in
/-- `ZF` if `r11` is 0. -/
theorem fZero_ok {st : State} (hs : Same s st) :
    WP isa (.block [.alu .test .r11 (.reg .r11)]) st fun st' => Same s st' ∧
      st'.zf = some ((st.gpr .r11 &&& st.gpr .r11) == 0) := by
  apply WP.of_runBlock
  refine ⟨_, by xrun [], ?_, ?_⟩
  · exact hs.step (fun r _ _ _ => by simp [gpr_setFlags, gpr_arithFlags]) (by simp [mem_arithFlags, mem_setFlags])
      (by simp [rd_arithFlags, rd_setFlags]) (by simp [wr_arithFlags, wr_setFlags])
  · simp [zf_arithFlags]

omit hp in
/-- With one or two slices, there is a first. -/
theorem cnt_ne_of {s : State} (h : (stackArg s 1 - 1#64).toNat < (2#64).toNat) : Cnt s ≠ 0 := by
  intro hc
  have : stackArg s 1 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hc)
  rw [this] at h; simp at h

/-- The nonce's and the additional data's lengths and the slices, then the
first slice if there are one or two: `r11`. -/
theorem fMid_wp (long : Bool) {st : State} (hs : Same s st) (hc : st.cf = some (decide ((stackArg s 1 - 1#64).toNat < (2#64).toNat)))
    (h11 : st.gpr .r11 = fA (s.gpr .rcx) (AL s) (stackArg s 1)) :
    WP isa (.ite .ae (.block []) (.block (frontSlice long))) st fun t => Same s t ∧
      t.gpr .r11 = fR11 long s := by
  refine WP.ite (!decide ((stackArg s 1 - 1#64).toNat < (2#64).toNat)) (by simp only [eval, hc, Option.map_some])
    (fun e => WP.block_nil ⟨hs, ?_⟩) (fun e => ?_)
  · have hc : ¬(stackArg s 1 - 1#64).toNat < (2#64).toNat := by simpa using e
    rw [h11]; simp only [fR11, hc, ↓reduceIte]
  · have hc : (stackArg s 1 - 1#64).toNat < (2#64).toNat := by simpa using e
    refine WP.mono (fSlice_ok hp long (cnt_ne_of hc) hs) fun t ⟨S, r11⟩ => ⟨S, ?_⟩
    rw [r11, h11]; simp only [fR11, hc, ↓reduceIte]

/-- The tests of `frontCore`, from a state `Same` as the entry. -/
theorem frontCore_wp (long : Bool) {st : State} (hs : Same s st) :
    WP isa (frontCore long) st fun st' => Same s st' ∧
      st'.zf = some ((fR11 long s &&& fR11 long s) == 0) := by
  unfold frontCore
  exact WP.seq (WP.mono (fArgs_ok hp hs) fun s₂ ⟨S₂, cf₂, r11₂⟩ =>
    WP.seq (WP.mono (fMid_wp hp long S₂ cf₂ r11₂)
      fun s₃ ⟨S₃, r11₃⟩ => WP.mono (fZero_ok S₃) fun s₄ ⟨S₄, zf₄⟩ => ⟨S₄, by rw [zf₄, r11₃]⟩))

/-- The test of a TLS record's text, from the entry. -/
theorem frontTest_wp (long : Bool) :
    WP isa (frontTest long) s fun st' => Same s st' ∧ st'.zf = some (frontGo long s) := by
  cases long
  · simp only [frontTest, Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (frontCore_wp hp false (Same.refl s)) fun st ⟨S, zf⟩ => ⟨S, by simpa [frontGo] using zf⟩
  simp only [frontTest, ↓reduceIte]
  refine WP.seq (WP.mono (fLen_ok hp (Same.refl s)) fun s₁ ⟨S₁, cf₁, zf₁⟩ => ?_)
  refine WP.ite (decide ((stackArg s 3).toNat < (256#64).toNat))
    (by simp only [eval, cf₁]) (fun e => WP.block_nil ⟨S₁, ?_⟩) (fun e => ?_)
  · have hl : (stackArg s 3).toNat < (256#64).toNat := by simpa using e
    rw [zf₁]
    simp only [frontGo, hl, and_self, ↓reduceIte, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
    generalize (256#64 : BitVec 64) = y at hl ⊢
    intro h0
    bv_omega
  have hl : ¬(stackArg s 3).toNat < (256#64).toNat := by simpa using e
  exact WP.mono (frontCore_wp hp true S₁) fun st ⟨S, zf⟩ => ⟨S, by rw [zf]; simp only [frontGo, hl, and_false, ↓reduceIte]⟩

/-- What the path of a TLS record's text needs: a 12-byte nonce, one or two
slices, and at most 16 bytes of text after the first. -/
theorem front_limits {long : Bool} (h : frontGo long s = true) :
    s.gpr .rcx = 12#64 ∧ (Cnt s = 1 ∨ Cnt s = 2) ∧ (AL s).toNat ≤ 16 ∧ L s - 16 * (fl s / 16) ≤ 16 := by
  have hfl := hp.le
  have hL : L s < 2 ^ 64 := (stackArg s 3).isLt
  have z : ∀ x : BitVec 64, ((x &&& x) == 0) = true → x = 0#64 := fun x hx => by simpa using hx
  unfold frontGo at h
  split at h
  · exact absurd h (by decide)
  have h0 := z _ h
  unfold fR11 at h0
  split at h0
  · next hc =>
    have hc0 := cnt_ne_of hc
    unfold fB at h0
    simp only [BitVec.or_eq_zero_iff] at h0
    obtain ⟨⟨hA, hx⟩, -⟩ := h0
    unfold fA at hA
    simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA
    split at hA
    · next ha => simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt] at ha
                 rw [hA] at ha; simp at ha
    rename_i ha
    have hAL : (AL s).toNat ≤ 16 := by simp at ha; omega_arith
    have hn : s.gpr .rcx = 12#64 := by bv_omega
    have hcnt : Cnt s = 1 ∨ Cnt s = 2 := by
      have : (stackArg s 1).toNat ≠ 0 := hc0
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega_arith)] at hc
      simp at hc
      show (stackArg s 1).toNat = 1 ∨ (stackArg s 1).toNat = 2
      omega_arith
    refine ⟨hn, hcnt, hAL, ?_⟩
    rw [round16 (by omega_arith)] at hx
    have hx16 : (BitVec.ofNat 64 (16 * (fl s / 16)) + 16#64).toNat = (16 * (fl s / 16) + 16) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * (fl s / 16)) (by omega_arith)]; rfl
    have hL3 : (stackArg s 3).toNat = L s := rfl
    split at hx
    · next hn' =>
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt, hx16, hL3] at hn'
      by_cases hw : 16 * (fl s / 16) + 16 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hw] at hn'; omega_arith
      · omega_arith
    · have := congrArg BitVec.toNat hx
      rw [hx16] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega_arith
  · next hc =>
    unfold fA at h0
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte] at h0
    rw [h0] at hc; simp at hc

end

end VG.Proof.AesGcm.X86_64.Gather

end

end


/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: a TLS record's text from the entry

Untrusted: everything here is checked by Lean. The path `frontFast` of a
text `frontTest` passes (a 12-byte nonce, one or two slices, at most 16
bytes after the first: `front_facts`), from a state `Same` as the entry:
`ctx` and `rounds` kept in `work` (`fastEntry_ok`), the second slice, if
any, copied to the output after the first, one byte at a time
(`fastCopy_wp`), and the call of `vg_aes_gcm_seal_split` from the first
slice where it is (`frontFast_wp`), by the proofs of `copySplit`'s
(`splitCall_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gathered)
open VG.Proof.AesGcm.X86_64 (length_bytesAt bytesAt_frame sub_beq imm_eq)
open VG.Proof.AesGcm.X86_64.Short (CopyPre)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (ofNat_beq_zero)

/-- The fast path's state between its blocks: the stack, the callee-saved
registers, the regions and the arguments of `vg_aes_gcm_seal_split` in
registers as on entry, the memory as on entry but where the code writes, and
`ctx` and `rounds` in `work`. -/
structure FBase (s st : State) : Prop where
  rsp : st.gpr .rsp = SP s
  saved : ∀ r ∈ calleeSaved, st.gpr r = s.gpr r
  rd : st.rd = s.rd
  wr : st.wr = s.wr
  frame : Frame (wR s ++ [tR s]) s.mem st.mem
  ctx : st.mem.readW (W s + BitVec.ofNat 64 0) 64 = K s
  rounds : st.mem.readW (W s + BitVec.ofNat 64 8) 64 = s.gpr .rsi
  rdx : st.gpr .rdx = Nn s
  r8 : st.gpr .r8 = Ad s
  r9 : st.gpr .r9 = AL s
  mx : st.mxcsr = s.mxcsr

/-- `FBase` through code that changes no memory and writes none of its
registers. -/
theorem FBase.regs {s st st' : State} (h : FBase s st) (hm : st'.mem = st.mem)
    (g : ∀ r, r ∈ calleeSaved ∨ r = .rdx ∨ r = .r8 ∨ r = .r9 → st'.gpr r = st.gpr r) (hrd : st'.rd = st.rd)
    (hwr : st'.wr = st.wr) (hmx : st'.mxcsr = st.mxcsr := by rfl) : FBase s st' :=
  ⟨by rw [g _ (Or.inl (by decide)), h.rsp], fun r hr => by rw [g r (Or.inl hr), h.saved r hr], hrd.trans h.rd,
    hwr.trans h.wr, hm ▸ h.frame, hm ▸ h.ctx, hm ▸ h.rounds, by rw [g _ (by simp), h.rdx],
    by rw [g _ (by simp), h.r8], by rw [g _ (by simp), h.r9], hmx.trans h.mx⟩

section
variable {M : CtxMode} {s : State} (hp : SG M s)
include hp

/-- `ctx` and `rounds` kept, the first descriptor in `r10`, and `ZF` if there
is one slice. -/
theorem fastEntry_ok {st : State} (hs : Same s st) :
    WP isa (.block fastEntry) st fun s₁ => FBase s s₁ ∧ s₁.gpr .r10 = Src s ∧
      s₁.zf = some (decide (Cnt s = 1)) := by
  have sp := same_rsp hs
  obtain ⟨a₀, e₀⟩ := same_a hp.frontRead hs (i := 0) (by decide)
  obtain ⟨a₁, e₁⟩ := same_a hp.frontRead hs (i := 1) (by decide)
  obtain ⟨a₅, e₅⟩ := same_a hp.frontRead hs (i := 5) (by decide)
  have w : ∀ d, d + 8 ≤ 104 → InRegions st.wr (W s + BitVec.ofNat 64 d) (64 / 8) := fun d h => by
    rw [hs.wr]; exact w_in hp (by omega_arith)
  have gdi : st.gpr .rdi = K s := hs.gpr _ (by decide) (by decide) (by decide)
  have gsi : st.gpr .rsi = s.gpr .rsi := hs.gpr _ (by decide) (by decide) (by decide)
  have hC : Cnt s < 2 ^ 64 := (stackArg s 1).isLt
  have hz : ((stackArg s 1 - BitVec.ofNat 64 1) == 0) = decide (Cnt s = 1) := by
    rw [← ofNat_toNat (stackArg s 1)]
    exact sub_beq (by omega_arith) (by decide)
  have i1 := imm_eq (n := 1) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by
    simp only [fastEntry, gCtx, gRounds]
    xrun [a₀, e₀, a₁, e₁, a₅, e₅, w 0 (by decide), w 8 (by decide), gdi, gsi, i1], ?_, ?_, ?_⟩
  · refine ⟨?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.mx⟩
    · simp [gpr_setReg, gpr_arithFlags, sp]
    · have a : r ≠ .rax := by intro e; subst e; simp [calleeSaved] at hr
      have b : r ≠ .r10 := by intro e; subst e; simp [calleeSaved] at hr
      have c : r ≠ .r11 := by intro e; subst e; simp [calleeSaved] at hr
      simp [gpr_setReg, gpr_arithFlags, a, b, c]; exact hs.gpr r a b c
    · simp [rd_setReg, rd_arithFlags, hs.rd]
    · simp [wr_setReg, wr_arithFlags, hs.wr]
    · have c : ∀ d, d + 8 ≤ 104 → (kpR s).Contains (W s + BitVec.ofNat 64 d) (64 / 8) :=
        fun d h₂ => Offset.contains_base _ h₂ (by omega_arith)
      simp only [mem_setReg, mem_arithFlags]
      rw [← hs.mem]
      exact frame_kpR (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 0 (by decide))).writeW
        (List.mem_singleton_self _) _ (c 8 (by decide)))
    all_goals simp (disch := decide) only [mem_setReg, mem_arithFlags, gpr_setReg, gpr_arithFlags, reduceCtorEq,
      ↓reduceIte, Mem.readW_writeW_self64, readW_writeW_off]
    · exact hs.gpr _ (by decide) (by decide) (by decide)
    · exact hs.gpr _ (by decide) (by decide) (by decide)
    · exact hs.gpr _ (by decide) (by decide) (by decide)
  · simp [gpr_setReg, gpr_arithFlags]
  · simp only [zf_arithFlags]
    rw [hz]

end

end VG.Proof.AesGcm.X86_64.Gather
