module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssGroup
public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkForsV
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the internal function's proof, which its callers use through `Instances`.

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: `Verified`

`xmssPk` (`Impl/SlhDsa/X86/Verify.lean`) computes `xmss_pkFromSig`
(Algorithm 11): the digits, the table, the ends of the chains, the WOTS⁺
public key, `T_len` of them (`wotsPk_piece`), then `h′` heights of the
authentication path (`pathBody_piece`), within its leaf's frame
(`xmssPk_piece`). `T_len` and the path's `H`s are by `thash1` (lane 0
alone). It never writes `esp` itself (`xmssPk_nosp`), its calls take `36`
bytes and the most of `thash4`'s and `thash1`'s below its stack pointer
(`xmssPk_stackUse`),
and it is `Verified` for the stack `stk4 + 36` (`xmssPk_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR retR LeafEnd LeafPost)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf path)

/-! ## The WOTS⁺ public key -/

def wpFields (p : Params) : List Instr :=
  setField .ebx (Layout.laneB 0 + p.n + 16) 1 ++
    (setFieldM .ebx (Layout.laneB 0 + p.n + 20) .esp (20 + 4 * 1) ++
    (setField .ebx (Layout.laneB 0 + p.n + 24) 0 ++ setField .ebx (Layout.laneB 0 + p.n + 28) 0))

def wpCopy (p : Params) : List Instr :=
  copyWords .ebx (Layout.laneA 0 + (p.n + 32)) .ebx (Layout.laneB 0 + (p.n + 32)) (p.n / 4)

theorem wotsPk_eq (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) :
    Impl.SlhDsa.X86.Verify.wotsPk p f =
      .seq (.block (wpFields p)) (.seq (Impl.SlhDsa.X86.thashCall f.t1name f.t1 Layout.oB Layout.strideB
        (p.n + 32 + p.len * p.n)) (.block (wpCopy p))) := rfl

theorem wpFields_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (wpFields p)) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem wpCopy_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (wpCopy p)) (.block [] 1)).isSome = true := by
  rw [check_block, wpCopy, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_ebx_ebx1 copy_ebx_ebx1_x _ _ _ [])

/-- The fields of lane 0 of `B`: `WOTS_PK`, the key pair, two zero words. -/
theorem wpFields_ok {p : Params} {stk4 SL : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) :
    WP isa (.block (wpFields p)) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 16 + 16 ≤ x))) := by
  have hn := hx.n32
  have eB := laneB_eq 0
  simp only [wpFields]
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) (by decide)
    (addr_ebx h hb (by omega)) (inS h hb (by omega)) fun s₁ f₁ => ?_
  have b₁ : Body p stk4 s₀ s₁ := hb.write f₁.rd f₁.wr (f₁.gpr _ (by decide)) (f₁.gpr _ (by decide)) f₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  refine setFieldM_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 20))
    (addr_ebx h b₁ (by omega)) (inS h b₁ (by omega)) (by rw [addr_arg b₁]; exact inArg h b₁ (by decide))
    fun s₂ f₂ => ?_
  rw [addr_arg b₁, h.keepArg hn b₁ (by decide)] at f₂
  have b₂ : Body p stk4 s₀ s₂ := b₁.write f₂.rd f₂.wr (f₂.gpr _ (by decide)) (f₂.gpr _ (by decide)) f₂.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 24)) (by decide)
    (addr_ebx h b₂ (by omega)) (inS h b₂ (by omega)) fun s₃ f₃ => ?_
  have b₃ : Body p stk4 s₀ s₃ := b₂.write f₃.rd f₃.wr (f₃.gpr _ (by decide)) (f₃.gpr _ (by decide)) f₃.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  have h := setField_ok (s := s₃) (is := []) (Q := fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 16 + 16 ≤ x)))
    (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 28)) (v := 0) (d := Layout.laneB 0 + p.n + 28) (by decide)
    (addr_ebx h b₃ (by omega)) (inS h b₃ (by omega)) fun s₄ f₄ => WP.block_nil ?_
  · rwa [List.append_nil] at h
  have a₁ := agree_frame1 f₁.frame (by omega)
  have a₂ := agree_frame1 f₂.frame (by omega)
  have a₃ := agree_frame1 f₃.frame (by omega)
  have a₄ := agree_frame1 f₄.frame (by omega)
  refine ⟨b₃.write f₄.rd f₄.wr (f₄.gpr _ (by decide)) (f₄.gpr _ (by decide)) f₄.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega), ?_,
    (((a₁.trans a₂).trans a₃).trans a₄).mono fun x ⟨hx, h'⟩ => ⟨⟨⟨⟨hx, by omega⟩, hx, by omega⟩, hx, by omega⟩, hx,
      by omega⟩⟩
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add]
  simp only [at', ofNat_add']
  rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega,
    show Layout.laneB 0 + p.n + 20 + 4 = Layout.laneB 0 + p.n + 24 by omega,
    show Layout.laneB 0 + p.n + 24 + 4 = Layout.laneB 0 + p.n + 28 by omega]
  have g₁ := (((a₂.trans a₃).trans a₄).bytes (o := Layout.laneB 0 + p.n + 16) (l := 4) fun i hi => by omega)
  have g₂ := ((a₃.trans a₄).bytes (o := Layout.laneB 0 + p.n + 20) (l := 4) fun i hi => by omega)
  have g₃ := (a₄.bytes (o := Layout.laneB 0 + p.n + 24) (l := 4) fun i hi => by omega)
  simp only [at'] at g₁ g₂ g₃
  have e₄ := f₄.bytes; have e₃ := f₃.bytes; have e₂ := f₂.bytes; have e₁ := f₁.bytes
  simp only [at'] at e₁ e₂ e₃ e₄
  rw [g₁, g₂, g₃, e₁, e₂, e₃, e₄]
  simp only [List.append_assoc, idxN]

theorem chunk_take {X : List Byte} {n i L : Nat} (h : n * i + n ≤ L) : chunk (X.take L) n i = chunk X n i := by
  simp only [chunk, List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- The WOTS⁺ public key `xmssPk` computes. -/
abbrev wpkV (p : Params) (s₀ : State) : List Byte :=
  wotsPkFromSig p ((sigX p s₀).take (p.len * p.n)) (msgS p s₀) (pkS p s₀) (adrsOf (a16S p s₀) 0 (idxN s₀) 0 0)

theorem wpk_eq {p : Params} (hx : XP p) (s₀ : State) :
    T p (pkS p s₀) (a16S p s₀ ++ (toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4))
      ((List.range p.len).flatMap fun c => chainEnd p s₀ c) = wpkV p s₀ := by
  rw [wpkV, Proof.SlhDsa.wotsPkFromSig_eq p (a16S_length p s₀) (idxN_lt s₀)]
  have hw : p.w - 1 = 15 := by simp only [Params.w, hx.w]
  simp only [adrsOf, List.append_assoc]
  congr 1
  refine Proof.SlhDsa.flatMap_range_congr fun i hi => ?_
  have hoff : p.n * i + p.n ≤ p.len * p.n := by
    have h₁ : (i + 1) * p.n ≤ p.len * p.n := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul, Nat.mul_comm] at h₁; omega
  rw [chainEnd, sigC, chunk_take hoff, hw]
  simp only [Dg, chAdrs, adrsOf, List.append_assoc]

theorem geoT {p : Params} (hx : XP p) : Geo (famOf p) p.n Layout.oB Layout.strideB (p.n + 32 + p.len * p.n) := by
  have hl := hx.len
  refine ⟨by decide, by decide, by rw [strideB_eq]; have := hx.n32; omega, by omega, ?_, ?_, hx.fam.lenT⟩
  · rcases hx.n with e | e <;> rw [hl, e]
  · rcases hx.n with e | e <;> rw [hl, e, strideB_eq] <;> decide

theorem wotsPk_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht1 : T4 p stk4 f.t1 1) :
    Piece (XPre p stk4) (XPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ DigOk p s₀ s.mem ∧ ∀ c < p.len, EndAt p s₀ s.mem c)
      (fun s₀ s => Body p stk4 s₀ s ∧ LaneM p s₀ s.mem 0 (wpkV p s₀))
      (Impl.SlhDsa.X86.Verify.wotsPk p f) := by
  have hn := hx.n32
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul hx.len67 hn
  rw [wotsPk_eq]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ ((∀ c < p.len, EndAt p s₀ s.mem c) ∧
      bytesAt s.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4))
    (pieceSse [.ebx, .esp] (fun s₀ s h₀ ⟨hb, _, he⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact xg_ebx hpb hb hb'
        · exact xg_esp hpb hb hb') (wpFields_taint p)) ?_
  · refine (wpFields_ok hx h₀.base hb).mono fun s' ⟨hb', hf, ha⟩ => ⟨hb', fun c hc => ?_, hf⟩
    have := end_off hx hc
    rw [EndAt, ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact he c hc
  refine Piece.seq (thash_piece ht1.v ht1.sp ht1.su hn (.inr ⟨rfl, rfl⟩) (geoT hx) (fun s₀ h₀ => h₀.base)
    (fun _ _ h₀ h₀' hpb => xpub_regs h₀ h₀' hpb) (fun s₀ m => (∀ c < p.len, EndAt p s₀ m c) ∧
      bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4)) ?_
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, m, ⟨hro, hf⟩, he, _, ho⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (wpCopy_taint p)
  have h := h₀.base
  have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  refine WP.mono (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32))) (S := at' (scrA s₀) (Layout.laneB 0 + (p.n + 32)))
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (by exact inS h hb (by lo))
    (by exact inS' h hb (by lo))
    (Offset.disjoint _ (by lo) (by lo) (by lo)) (by omega)) fun s' c => ?_
  rw [hn4] at c
  refine ⟨hb.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_laneA _ (k := 0) (by decide) (by lo) (by lo), ?_⟩
  have e := ho 0 (by decide)
  rw [lane_msg he (.inr ⟨rfl, rfl⟩) (by decide)
      (f16 := toByte 1 4 ++ toByte (idxN s₀) 4 ++ toByte 0 4 ++ toByte 0 4)
      (M := (List.range p.len).flatMap fun c => chainEnd p s₀ c)
      (by rw [← laneB_oB]; exact hf)
      (by rw [← laneB_oB, bytesAt_chunks]; exact Proof.SlhDsa.flatMap_range_congr fun t ht => hro t ht),
    hx.fam.tw.T _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte]), wpk_eq hx s₀] at e
  rw [LaneM, show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, c.bytes, ← e, ← laneB_oB,
    show Layout.laneB 0 + (p.n + 32) = Layout.laneB 0 + p.n + 32 by omega]

/-! ## The authentication path -/

section PathCode
variable (p : Params)

def pA : List Instr :=
  [.mov .esi (.mem (Impl.SlhDsa.X86.Verify.xv 3))] ++ (mulN p.n .esi ++
    [.alu .add .esi (.mem Impl.SlhDsa.X86.Verify.xSig), .alu .add .esi (.imm (BitVec.ofNat 32 (p.len * p.n))),
      .mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 8)), .alu .and .eax (.imm 1)])

def pC1 : List Instr := copyWords .ebx (Layout.laneA 0 + (p.n + 32) + p.n) .esi 0 (p.n / 4)

def pC2 : List Instr :=
  copyWords .ebx (Layout.laneA 0 + (p.n + 32) + p.n) .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4) ++
    copyWords .ebx (Layout.laneA 0 + (p.n + 32)) .esi 0 (p.n / 4)

def pB : List Instr :=
  setField .ebx (Layout.laneA 0 + p.n + 16) 2 ++ (setField .ebx (Layout.laneA 0 + p.n + 20) 0 ++
    ([.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv 3)), .alu .add .ecx (.imm 1)] ++
    (setFieldR .ebx (Layout.laneA 0 + p.n + 24) .ecx ++
    ([.mov .edx (.mem (Impl.SlhDsa.X86.Verify.xv 8)), .shift .shr .edx 1, .store (Impl.SlhDsa.X86.Verify.xv 8) .edx] ++
    setFieldR .ebx (Layout.laneA 0 + p.n + 28) .edx))))

theorem pathBody_eq (f : Impl.SlhDsa.X86.Shake.Fns) : Impl.SlhDsa.X86.Verify.pathBody p f =
    .seq (.block (pA p)) (.seq (.ite .e (.block (pC1 p)) (.block (pC2 p))) (.seq (.block (pB p))
      (.seq (Impl.SlhDsa.X86.thashCall f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
        (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 3)), .alu .add .eax (.imm 1),
          .store (Impl.SlhDsa.X86.Verify.xv 3) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.hp))])))) := rfl

end PathCode

theorem pA_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (pA p)) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem pB_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (pB p)) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem pC1_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (pC1 p)) (.block [] 1)).isSome = true := by
  rw [check_block, pC1, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_esi_ebx2 copy_esi_ebx2_x _ _ _ [])

theorem pC2_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (pC2 p)) (.block [] 1)).isSome = true := by
  rw [check_block, pC2, ← List.append_nil (copyWords .ebx (Layout.laneA 0 + (p.n + 32)) _ _ _)]
  exact congrArg Option.isSome ((checkBlock_copy copy_ebx_ebx2 copy_ebx_ebx2_x _ _ _ _).trans
    (checkBlock_copy copy_esi_ebx2 copy_esi_ebx2_x _ _ _ []))

theorem pathEnd_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 3)), .alu .add .eax (.imm 1),
      .store (Impl.SlhDsa.X86.Verify.xv 3) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.hp))])
      (.block [] 1)).isSome = true := by
  kernel_rfl

section Path
variable (p : Params) (s₀ : State)

/-- The authentication path. -/
def authX : List Byte := (sigX p s₀).drop (p.len * p.n)

/-- The node at height `z` of the path. -/
def nodeX (z : Nat) : List Byte := path p (pkS p s₀) (a16S p s₀) 2 0 (idxN s₀) (authX p s₀) z (wpkV p s₀)

/-- The node at height `z` and the authentication path's, in order. -/
def pairX (z : Nat) : List Byte :=
  if idxN s₀ / 2 ^ z % 2 = 0 then nodeX p s₀ z ++ chunk (authX p s₀) p.n z
  else chunk (authX p s₀) p.n z ++ nodeX p s₀ z

end Path

theorem chunk_authX (p : Params) (s₀ : State) (z : Nat) :
    chunk (authX p s₀) p.n z = chunk (sigX p s₀) p.n (p.len + z) := by
  simp only [chunk, authX, List.drop_drop, Nat.mul_add, Nat.mul_comm p.n p.len]

theorem pathSig_off {p : Params} {z : Nat} (hz : z < p.hp) : p.n * (p.len + z) + p.n ≤ p.xmssSigLen := by
  have h₁ : (p.len + z + 1) * p.n ≤ (p.len + p.hp) * p.n := Nat.mul_le_mul_right _ (by omega)
  rw [Params.xmssSigLen]; rw [Nat.succ_mul, Nat.mul_comm] at h₁; omega

section
variable {p : Params} {stk4 : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 p.xmssSigLen s₀)
  (hb : Body p stk4 s₀ s)
include hx h hb

theorem pA_ok {z : Nat} (hz : z < p.hp) (hv3 : V1 s₀ s.mem 3 = BitVec.ofNat 32 z)
    (hv8 : V1 s₀ s.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ z)) :
    WP isa (.block (pA p)) s (fun s' => Body p stk4 s₀ s' ∧ s'.mem = s.mem ∧
      s'.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z)) ∧
      s'.zf = some (decide (idxN s₀ / 2 ^ z % 2 = 0))) := by
  have hn := hx.n32; have hl := hx.len67; have hh := hx.hp
  have hi := idxN_lt s₀
  simp only [pA, mulN, List.cons_append, List.nil_append]
  rw [V1] at hv3 hv8
  refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo))
    fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_addm rfl ?_ fun s₃ u₃ => wp_addi fun s₄ u₄ => ?_
  · rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, u₂.other _ (by decide), u₁.other _ (by decide)]
    rw [show (20 + 4 * 0 : Nat) = 20 + 4 * 0 from rfl, addr_arg hb]; exact inArg h hb (by decide)
  have ea : s₂.mem.readW (addr (s₂.gpr .esp) (20 + 4 * 0)) 32 = arg s₀ 0 := by
    rw [u₂.other _ (by decide), u₁.other _ (by decide), addr_arg hb, u₂.mem, u₁.mem]
    exact h.keepArg hn hb (by decide)
  have b₄ : Body p stk4 s₀ s₄ := hb.regs (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  have m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine wp_ldm rfl (by rw [addr_ebx h b₄ (by lo)]; exact inS' h b₄ (by lo))
    fun s₅ u₅ => wp_andiZ fun s₆ u₆ z₆ => WP.block_nil ⟨b₄.regs (by rw [u₆.rd, u₅.rd]) (by rw [u₆.wr, u₅.wr])
      (by rw [u₆.mem, u₅.mem]) (by rw [u₆.other _ (by decide), u₅.other _ (by decide)])
      (by rw [u₆.other _ (by decide), u₅.other _ (by decide)]), by rw [u₆.mem, u₅.mem, m₄], ?_, ?_⟩
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.gpr, ea, u₂.gpr, u₁.gpr,
      addr_ebx h hb (by lo), hv3, BitVec.ofNat_mul_ofNat, BitVec.add_comm (BitVec.ofNat 32 (z * p.n)),
      BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; rw [Nat.mul_add, Nat.mul_comm, Nat.mul_comm p.n z, Nat.add_comm, Nat.mul_comm p.len p.n]
  · rw [z₆, u₅.gpr, addr_ebx h b₄ (by lo), m₄, hv8,
      and1_beq (by have := Nat.div_le_self (idxN s₀) (2 ^ z); omega)]

/-- The authentication path's node after the lane's node. -/
theorem pC1_ok {z : Nat} (hz : z < p.hp) (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z))) :
    WP isa (.block (pC1 p)) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) (2 * p.n) =
        bytesAt s.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) p.n ++ chunk (authX p s₀) p.n z ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA 0 + p.n + 32 + p.n ∨ Layout.laneA 0 + p.n + 32 + p.n + p.n ≤ x))) := by
  have hn := hx.n32; have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  have hso := pathSig_off (p := p) hz
  have eA := laneA_eq 0
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32) + p.n))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * (p.len + z)))
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h hesi (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h hb (by omega))
    (by exact inSig h hb (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s' c => ?_
  rw [hn4] at c
  have ha := agree_frame1 c.frame (by omega)
  refine ⟨hb.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega), ?_,
    ha.mono fun x ⟨hx', h'⟩ => ⟨hx', by omega⟩⟩
  rw [show 2 * p.n = p.n + p.n by omega, bytesAt_add, ha.bytes fun i hi => ⟨by omega, by omega⟩]
  simp only [at', ofNat_add'] at c ⊢
  rw [show Layout.laneA 0 + p.n + 32 + p.n = Layout.laneA 0 + (p.n + 32) + p.n by omega, c.bytes,
    sigX_chunk hx h hb hso, chunk_authX]

/-- The authentication path's node before the lane's node. -/
theorem pC2_ok {z : Nat} (hz : z < p.hp) (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z))) :
    WP isa (.block (pC2 p)) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) (2 * p.n) =
        chunk (authX p s₀) p.n z ++ bytesAt s.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) p.n ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA 0 + p.n + 32 ∨ Layout.laneA 0 + p.n + 32 + 2 * p.n ≤ x))) := by
  have hn := hx.n32; have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  have hso := pathSig_off (p := p) hz
  have eA := laneA_eq 0
  refine WP.block_append (WP.mono (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32) + p.n))
    (S := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32)))
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (by exact inS h hb (by omega))
    (by exact inS' h hb (by omega))
    (Offset.disjoint _ (by omega) (by omega) (by omega)) (by omega)) fun s₁ c₁ => ?_)
  rw [hn4] at c₁
  have hb₁ : Body p stk4 s₀ s₁ := hb.write c₁.rd c₁.wr (c₁.gpr _ (by decide)) (c₁.gpr _ (by decide)) c₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega)
  have hesi₁ : s₁.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z)) := by rw [c₁.gpr _ (by decide), hesi]
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s₁)
    (D := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32)))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * (p.len + z)))
    (fun j hj => by rw [addr_ebx h hb₁ (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h hesi₁ (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h hb₁ (by omega))
    (by exact inSig h hb₁ (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s' c => ?_
  rw [hn4] at c
  have a₁ := agree_frame1 c₁.frame (by omega)
  have a₂ := agree_frame1 c.frame (by omega)
  refine ⟨hb₁.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega), ?_,
    (a₁.trans a₂).mono fun x ⟨hx', h'⟩ => ⟨⟨hx', by omega⟩, hx', by omega⟩⟩
  rw [show 2 * p.n = p.n + p.n by omega, bytesAt_add]
  simp only [at', ofNat_add'] at c c₁ ⊢
  have g₂ := a₂.bytes (o := Layout.laneA 0 + (p.n + 32) + p.n) (l := p.n) fun i hi => ⟨by omega, by omega⟩
  simp only [at'] at g₂
  rw [show Layout.laneA 0 + p.n + 32 + p.n = Layout.laneA 0 + (p.n + 32) + p.n by omega, g₂, c₁.bytes,
    show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, c.bytes,
    sigX_chunk hx h hb₁ hso, chunk_authX]

/-- The address's type, key pair, height and index; the index halved. -/
theorem pB_ok {z : Nat} (hz : z < p.hp) (hv3 : V1 s₀ s.mem 3 = BitVec.ofNat 32 z)
    (hv8 : V1 s₀ s.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ z)) :
    WP isa (.block (pB p)) s (fun s' => Body p stk4 s₀ s' ∧
      V1 s₀ s'.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ (z + 1)) ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 16)) 16 =
        toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte (idxN s₀ / 2 ^ (z + 1)) 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA 0 + p.n + 16 ∨ Layout.laneA 0 + p.n + 16 + 16 ≤ x) ∧
        (x + 1 ≤ Layout.oVar 1 8 ∨ Layout.oVar 1 8 + 4 ≤ x))) := by
  have hn := hx.n32; have hh := hx.hp
  have hi := idxN_lt s₀
  have hLz : idxN s₀ / 2 ^ z < 2 ^ 32 := by have := Nat.div_le_self (idxN s₀) (2 ^ z); omega
  have hLz' : idxN s₀ / 2 ^ (z + 1) < 2 ^ 32 := by have := Nat.div_le_self (idxN s₀) (2 ^ (z + 1)); omega
  have eA := laneA_eq 0
  have eV := oVar_eq 1 8
  rw [V1] at hv3 hv8
  simp only [pB]
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneA 0 + p.n + 16)) (by decide)
    (addr_ebx h hb (by omega)) (inS h hb (by omega)) fun s₁ f₁ => ?_
  have b₁ : Body p stk4 s₀ s₁ := hb.write f₁.rd f₁.wr (f₁.gpr _ (by decide)) (f₁.gpr _ (by decide)) f₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega)
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneA 0 + p.n + 20)) (by decide)
    (addr_ebx h b₁ (by omega)) (inS h b₁ (by omega)) fun s₂ f₂ => ?_
  have b₂ : Body p stk4 s₀ s₂ := b₁.write f₂.rd f₂.wr (f₂.gpr _ (by decide)) (f₂.gpr _ (by decide)) f₂.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega)
  have a₁ := agree_frame1 f₁.frame (by omega)
  have a₂ := agree_frame1 f₂.frame (by omega)
  simp only [List.cons_append, List.nil_append]
  refine wp_ldm rfl (by rw [addr_ebx h b₂ (by lo)]; exact inS' h b₂ (by lo)) fun s₃ u₃ => wp_addi fun s₄ u₄ => ?_
  have e₄ : s₄.gpr .ecx = BitVec.ofNat 32 (z + 1) := by
    rw [u₄.gpr, u₃.gpr, addr_ebx h b₂ (by lo), (a₁.trans a₂).word fun i hi => ⟨⟨by lo, by lo⟩, by lo, by lo⟩, hv3,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat]
  have b₄ : Body p stk4 s₀ s₄ := b₂.regs (by rw [u₄.rd, u₃.rd]) (by rw [u₄.wr, u₃.wr]) (by rw [u₄.mem, u₃.mem])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide)]) (by rw [u₄.other _ (by decide), u₃.other _ (by decide)])
  refine setFieldR_ok (r := .ecx) (by decide) (a := at' (scrA s₀) (Layout.laneA 0 + p.n + 24))
    (addr_ebx h b₄ (by omega)) (inS h b₄ (by omega)) fun s₅ f₅ => ?_
  rw [e₄, toNat_ofNat_lt (by omega)] at f₅
  have m₄ : s₄.mem = s₂.mem := by rw [u₄.mem, u₃.mem]
  have b₅ : Body p stk4 s₀ s₅ := b₄.write f₅.rd f₅.wr (f₅.gpr _ (by decide)) (f₅.gpr _ (by decide)) f₅.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega)
  have a₅ := agree_frame1 f₅.frame (by omega)
  rw [m₄] at a₅
  refine wp_ldm rfl (by rw [addr_ebx h b₅ (by lo)]; exact inS' h b₅ (by lo))
    fun s₆ u₆ => wp_shr (by decide) fun s₇ u₇ _ => wp_stm rfl
      (by rw [u₇.wr, u₆.wr, u₇.other _ (by decide), u₆.other _ (by decide), addr_ebx h b₅ (by lo)]
          exact inS h b₅ (by lo)) fun s₈ u₈ => ?_
  have e₇ : s₇.gpr .edx = BitVec.ofNat 32 (idxN s₀ / 2 ^ (z + 1)) := by
    rw [u₇.gpr, u₆.gpr, addr_ebx h b₅ (by lo), a₅.word fun i hi => ⟨by lo, by lo⟩,
      (a₁.trans a₂).word fun i hi => ⟨⟨by lo, by lo⟩, by lo, by lo⟩, hv8, shr1 hLz, Proof.SlhDsa.div_two_pow_succ]
  rw [u₇.other _ (by decide), u₆.other _ (by decide), addr_ebx h b₅ (by lo), e₇] at u₈
  have fr₈ : Frame [⟨at' (scrA s₀) (Layout.oVar 1 8), 4⟩] s₅.mem s₈.mem := by
    rw [u₈.mem, u₇.mem, u₆.mem]; exact frame_writeW (w := 32) _ _ _
  have b₈ : Body p stk4 s₀ s₈ := b₅.write (by rw [u₈.rd, u₇.rd, u₆.rd]) (by rw [u₈.wr, u₇.wr, u₆.wr])
    (by rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide)])
    (by rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide)]) fr₈ fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo)
  have a₈ := agree_frame1 fr₈ (by lo)
  have h9 := setFieldR_ok (s := s₈) (is := []) (r := .edx) (by decide) (Q := fun s' => Body p stk4 s₀ s' ∧
      V1 s₀ s'.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ (z + 1)) ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 16)) 16 =
        toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte (idxN s₀ / 2 ^ (z + 1)) 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA 0 + p.n + 16 ∨ Layout.laneA 0 + p.n + 16 + 16 ≤ x) ∧
        (x + 1 ≤ Layout.oVar 1 8 ∨ Layout.oVar 1 8 + 4 ≤ x)))
    (a := at' (scrA s₀) (Layout.laneA 0 + p.n + 28)) (addr_ebx h b₈ (by omega)) (inS h b₈ (by omega))
    fun s₉ f₉ => WP.block_nil ?_
  · rwa [List.append_nil] at h9
  rw [u₈.gpr, e₇, toNat_ofNat_lt (by omega)] at f₉
  have a₉ := agree_frame1 f₉.frame (by omega)
  refine ⟨b₈.write f₉.rd f₉.wr (f₉.gpr _ (by decide)) (f₉.gpr _ (by decide)) f₉.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ (k := 0) (by decide) (by omega) (by rw [strideA_eq]; omega), ?_, ?_, ?_⟩
  · rw [V1, a₉.word fun i hi => ⟨by lo, by lo⟩, u₈.mem, Mem.readW_writeW_self32]
  · rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add]
    simp only [at', ofNat_add']
    rw [show Layout.laneA 0 + p.n + 16 + 4 = Layout.laneA 0 + p.n + 20 by omega,
      show Layout.laneA 0 + p.n + 20 + 4 = Layout.laneA 0 + p.n + 24 by omega,
      show Layout.laneA 0 + p.n + 24 + 4 = Layout.laneA 0 + p.n + 28 by omega]
    have g₁ := ((((a₂.trans a₅).trans a₈).trans a₉).bytes (o := Layout.laneA 0 + p.n + 16) (l := 4)
      fun i hi => ⟨⟨⟨⟨by lo, by lo⟩, by lo, by lo⟩, by lo, by lo⟩, by lo, by lo⟩)
    have g₂ := (((a₅.trans a₈).trans a₉).bytes (o := Layout.laneA 0 + p.n + 20) (l := 4)
      fun i hi => ⟨⟨⟨by lo, by lo⟩, by lo, by lo⟩, by lo, by lo⟩)
    have g₃ := ((a₈.trans a₉).bytes (o := Layout.laneA 0 + p.n + 24) (l := 4) fun i hi => ⟨⟨by lo, by lo⟩, by lo, by lo⟩)
    simp only [at'] at g₁ g₂ g₃
    have e₁ := f₁.bytes; have e₂ := f₂.bytes; have e₅ := f₅.bytes; have e₉ := f₉.bytes
    simp only [at'] at e₁ e₂ e₅ e₉
    rw [g₁, g₂, g₃, e₁, e₂, e₅, e₉]
    simp only [List.append_assoc]
  · exact ((((a₁.trans a₂).trans a₅).trans a₈).trans a₉).mono fun x ⟨hx', h₁, h₂⟩ =>
      ⟨⟨⟨⟨⟨hx', by lo⟩, hx', by lo⟩, hx', by lo⟩, hx', by lo⟩, hx', by lo⟩

end

theorem geoHX {p : Params} (hx : XP p) : Geo (famOf p) p.n Layout.oA Layout.strideA (3 * p.n + 32) := by
  have := hx.n
  exact ⟨by decide, by decide, by rw [strideA_eq]; omega, by omega, by omega, by rw [strideA_eq]; omega,
    hx.fam.lenH⟩

/-- Height `z` of the path: variable 3 is `z`, variable 8 the index halved
`z` times, lane 0 of `A` the node. -/
def PS (p : Params) (s₀ : State) (m : Mem) (z : Nat) : Prop :=
  V1 s₀ m 3 = BitVec.ofNat 32 z ∧ V1 s₀ m 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ z) ∧ LaneM p s₀ m 0 (nodeX p s₀ z)

theorem pathBody_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht1 : T4 p stk4 f.t1 1)
    (z : Nat) (hz : z < p.hp) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ PS p s₀ s.mem z)
      (fun s₀ s => (Body p stk4 s₀ s ∧ PS p s₀ s.mem (z + 1)) ∧ isa.eval .ne s = some (decide (z + 1 < p.hp)))
      (Impl.SlhDsa.X86.Verify.pathBody p f) := by
  have hn := hx.n32; have hh := hx.hp
  have eA := laneA_eq 0
  rw [pathBody_eq]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ PS p s₀ s.mem z ∧
      s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z)) ∧
      s.zf = some (decide (idxN s₀ / 2 ^ z % 2 = 0)))
    (pieceSse [.ebx, .esp] (fun s₀ s h₀ ⟨hb, hs⟩ =>
      (pA_ok hx h₀.base hb hz hs.1 hs.2.1).mono fun s' ⟨hb', hm, he, hzf⟩ => ⟨hb', by rw [hm]; exact hs, he, hzf⟩)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact xg_ebx hpb hb hb'
        · exact xg_esp hpb hb hb') (pA_taint p)) ?_
  have hRe : ∀ {A : State → State → Prop}, (∀ s₀ s, A s₀ s → Body p stk4 s₀ s ∧
      s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * (p.len + z))) →
      ∀ s₀ s₀' s s', XPre p stk4 s₀ → XPre p stk4 s₀' → XPub p stk4 s₀ s₀' → A s₀ s → A s₀' s' →
        ∀ r ∈ [Reg.ebx, .esi], s.gpr r = s'.gpr r := fun hA s₀ s₀' s s' _ _ hpb ha ha' r hr => by
    obtain ⟨hb, hs⟩ := hA _ _ ha; obtain ⟨hb', hs'⟩ := hA _ _ ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact xg_ebx hpb hb hb'
    · rw [hs, hs', hpb.2.2.1]
  let PP : State → State → Prop := fun s₀ s => Body p stk4 s₀ s ∧ V1 s₀ s.mem 3 = BitVec.ofNat 32 z ∧
    V1 s₀ s.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ z) ∧
    bytesAt s.mem (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) (2 * p.n) = pairX p s₀ z
  refine Piece.seq (B := PP) (Piece.ite (fun s₀ => decide (idxN s₀ / 2 ^ z % 2 = 0))
      (fun s₀ s _ ⟨_, _, _, hzf⟩ => hzf) (fun _ _ _ _ hpb => by rw [idxN, idxN, hpb.2.2.2.1]) ?_ ?_) ?_
  · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨⟨hb, hs, he, _⟩, hbit⟩ => ?_)
      (hRe fun _ _ ⟨⟨hb, _, hs, _⟩, _⟩ => ⟨hb, hs⟩) (pC1_taint p)
    refine (pC1_ok hx h₀.base hb hz he).mono fun s' ⟨hb', hmsg, ha⟩ => ⟨hb', ?_, ?_, ?_⟩
    · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hs.1
    · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hs.2.1
    · rw [hmsg, hs.2.2, pairX, ite_eq_left (of_decide_eq_true hbit)]
  · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨⟨hb, hs, he, _⟩, hbit⟩ => ?_)
      (hRe fun _ _ ⟨⟨hb, _, hs, _⟩, _⟩ => ⟨hb, hs⟩) (pC2_taint p)
    refine (pC2_ok hx h₀.base hb hz he).mono fun s' ⟨hb', hmsg, ha⟩ => ⟨hb', ?_, ?_, ?_⟩
    · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hs.1
    · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hs.2.1
    · rw [hmsg, hs.2.2, pairX, ite_eq_right (of_decide_eq_false hbit)]
  let PR : State → Mem → Prop := fun s₀ m => V1 s₀ m 3 = BitVec.ofNat 32 z ∧
    V1 s₀ m 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ (z + 1)) ∧
    bytesAt m (at' (scrA s₀) (Layout.laneA 0 + p.n + 16)) 16 =
      toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte (idxN s₀ / 2 ^ (z + 1)) 4 ∧
    bytesAt m (at' (scrA s₀) (Layout.laneA 0 + p.n + 32)) (2 * p.n) = pairX p s₀ z
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ PR s₀ s.mem)
    (pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, h3, h8, hm⟩ =>
      (pB_ok hx h₀.base hb hz h3 h8).mono fun s' ⟨hb', h8', hf, ha⟩ =>
        ⟨hb', by rw [V1, ha.word fun i hi => ⟨by lo, by lo, by lo⟩]; exact h3, h8', hf,
          by rw [ha.bytes fun i hi => ⟨by lo, by lo, by lo⟩]; exact hm⟩)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (pB_taint p)) ?_
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ V1 s₀ s.mem 3 = BitVec.ofNat 32 z ∧
      V1 s₀ s.mem 8 = BitVec.ofNat 32 (idxN s₀ / 2 ^ (z + 1)) ∧ LaneM p s₀ s.mem 0 (nodeX p s₀ (z + 1)))
    ((thash_piece ht1.v ht1.sp ht1.su hn (.inl ⟨rfl, rfl⟩) (geoHX hx) (fun s₀ h₀ => h₀.base)
      (fun _ _ h₀ h₀' hpb => xpub_regs h₀ h₀' hpb) PR).mono (fun _ _ _ h => h)
      fun s₀ s' h₀ ⟨hb', m, ⟨h3, h8, hf, hm⟩, he, ha', ho⟩ => ⟨hb', ?_, ?_, ?_⟩) ?_
  · rw [V1, ha'.word fun i hi => keepsA hn (by lo)]; exact h3
  · rw [V1, ha'.word fun i hi => keepsA hn (by lo)]; exact h8
  · have e := ho 0 (by decide)
    rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega,
      lane_msg he (.inl ⟨rfl, rfl⟩) (by decide)
        (f16 := toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte (idxN s₀ / 2 ^ (z + 1)) 4)
        (M := pairX p s₀ z) (by rw [← laneA_oA]; exact hf) (by rw [← laneA_oA]; exact hm),
      hx.fam.tw.H _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte])] at e
    rw [LaneM, laneA_oA, e]
    simp only [nodeX, pairX, path, adrsOf, List.append_assoc]
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, h3, h8, hm⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (pathEnd_taint p)
  refine (counter_ok h₀.base hb (o := Layout.oVar 1 3) (d := 1) (N := p.hp) (by lo) (by lo) h3 (by omega)
    (by omega)).mono fun s' ⟨hb', hv', ha', hz', _⟩ => ⟨⟨hb', hv', ?_, ?_⟩, eval_ne hz' (by omega)⟩
  · rw [V1, ha'.word fun i hi => ⟨by lo, by lo⟩]; exact h8
  · exact hm.agree ha' fun i hi => ⟨by lo, by lo⟩

/-! ## `xmssPk` -/

theorem init_taint :
    (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
      .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem init_piece {p : Params} {stk4 : Nat} (hx : XP p) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ LaneM p s₀ s.mem 0 (wpkV p s₀))
      (fun s₀ s => Body p stk4 s₀ s ∧ PS p s₀ s.mem 0)
      (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
        .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax]) := by
  have hn := hx.n32
  refine pieceSse [.ebx, .esp] (fun s₀ s h₀ ⟨hb, hm⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact xg_ebx hpb hb hb'
      · exact xg_esp hpb hb hb') init_taint
  have h := h₀.base
  refine wp_movi fun s₁ u₁ => wp_stm rfl (by rw [u₁.wr, u₁.other _ (by decide), addr_ebx h hb (by lo)]; exact inS h hb (by lo))
    fun s₂ u₂ => ?_
  rw [u₁.other _ (by decide), addr_ebx h hb (by lo), u₁.gpr, u₁.mem] at u₂
  have fr₂ : Frame [⟨at' (scrA s₀) (Layout.oVar 1 3), 4⟩] s.mem s₂.mem := by
    rw [u₂.mem]; exact frame_writeW (w := 32) _ _ _
  have b₂ : Body p stk4 s₀ s₂ := hb.write (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr])
    (by rw [u₂.gpr, u₁.other _ (by decide)]) (by rw [u₂.gpr, u₁.other _ (by decide)]) fr₂ fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo)
  refine wp_ldm rfl (by rw [show (20 + 4 * 1 : Nat) = 20 + 4 * 1 from rfl, addr_arg b₂]; exact inArg h b₂ (by decide))
    fun s₃ u₃ => ?_
  rw [show (20 + 4 * 1 : Nat) = 20 + 4 * 1 from rfl, addr_arg b₂, h.keepArg hn b₂ (by decide)] at u₃
  have b₃ : Body p stk4 s₀ s₃ := b₂.regs u₃.rd u₃.wr u₃.mem (u₃.other _ (by decide)) (u₃.other _ (by decide))
  refine wp_stm rfl (by rw [addr_ebx h b₃ (by lo)]; exact inS h b₃ (by lo)) fun s₄ u₄ => WP.block_nil ?_
  rw [addr_ebx h b₃ (by lo), u₃.gpr, u₃.mem] at u₄
  have fr₄ : Frame [⟨at' (scrA s₀) (Layout.oVar 1 8), 4⟩] s₂.mem s₄.mem := by
    rw [u₄.mem]; exact frame_writeW (w := 32) _ _ _
  have a₂ := agree_frame1 fr₂ (by lo)
  have a₄ := agree_frame1 fr₄ (by lo)
  refine ⟨b₃.write u₄.rd u₄.wr (by rw [u₄.gpr]) (by rw [u₄.gpr])
      (rs := [⟨at' (scrA s₀) (Layout.oVar 1 8), 4⟩]) (by rw [u₃.mem]; exact fr₄) fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
    by rw [V1, a₄.word fun i hi => ⟨by lo, by lo⟩, u₂.mem, Mem.readW_writeW_self32]; rfl, ?_, ?_⟩
  · rw [V1, u₄.mem, Mem.readW_writeW_self32, Nat.pow_zero, Nat.div_one, idxN, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · have := (hm.agree a₂ fun i hi => ⟨by lo, by lo⟩).agree a₄ fun i hi => ⟨by lo, by lo⟩
    simpa only [nodeX, path] using this

theorem fin_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4)))
      (.block [] 1)).isSome = true := by
  rw [check_block, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_ebx_ebx1 copy_ebx_ebx1_x _ _ _ [])

theorem fin_piece {p : Params} {stk4 : Nat} (hx : XP p) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ PS p s₀ s.mem p.hp)
      (fun s₀ s => Body p stk4 s₀ s ∧ bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n = nodeX p s₀ p.hp)
      (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))) := by
  have hn := hx.n32; have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, _, _, hm⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (fin_taint p)
  have h := h₀.base
  refine WP.mono (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) Layout.oMsg) (S := at' (scrA s₀) (Layout.laneA 0 + (p.n + 32)))
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (by exact inS h hb (by lo))
    (by exact inS' h hb (by lo))
    (Offset.disjoint _ (by lo) (by lo) (by lo)) (by omega)) fun s' c => ?_
  rw [hn4] at c
  refine ⟨hb.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_msg _ (Nat.le_refl _) (by omega), ?_⟩
  rw [LaneM] at hm
  rw [c.bytes, ← hm, show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega]

theorem xmssPk_eq (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) :
    Impl.SlhDsa.X86.Verify.xmssPk p f = Impl.MlKem.X86.leaf
      (.seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))
      (.seq (Impl.SlhDsa.X86.Verify.permTable p) (.seq (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b)
        (.seq (Impl.SlhDsa.X86.Verify.wotsPk p f)
          (.seq (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
              .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
            (.seq (.loop (Impl.SlhDsa.X86.Verify.pathBody p f) .ne)
              (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))))))))) := rfl

theorem xmssPk_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4)
    (ht1 : T4 p stk4 f.t1 1) (hsp : NoSp (.seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))
      (.seq (Impl.SlhDsa.X86.Verify.permTable p) (.seq (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b)
        (.seq (Impl.SlhDsa.X86.Verify.wotsPk p f)
          (.seq (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
              .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
            (.seq (.loop (Impl.SlhDsa.X86.Verify.pathBody p f) .ne)
              (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))))))))))
    (hfp : noFp (.seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))
      (.seq (Impl.SlhDsa.X86.Verify.permTable p) (.seq (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b)
        (.seq (Impl.SlhDsa.X86.Verify.wotsPk p f)
          (.seq (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
              .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
            (.seq (.loop (Impl.SlhDsa.X86.Verify.pathBody p f) .ne)
              (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))))))))) = true) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => s = s₀)
      (fun s₀ s' => LeafPost (fun s => Body p stk4 s₀ s ∧
        bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n = nodeX p s₀ p.hp) s₀ s')
      (Impl.SlhDsa.X86.Verify.xmssPk p f) := by
  rw [xmssPk_eq]
  refine Piece.leaf (W p stk4) hsp hfp (fun s₀ h₀ => h₀.base.hE) (fun s₀ h₀ => h₀.base.leafW hx.n32)
    (fun _ _ _ _ hpb => by simp only [E0, hpb.2.1]) ?_
  refine Piece.seq ((xpro_piece hx).mono (fun _ _ _ h => h) fun _ _ _ ⟨hb, hd, hv⟩ => (⟨hb, hd, hv⟩ :
    Body p stk4 _ _ ∧ XM p _ _)) ?_
  refine Piece.seq ((permTable_piece hx).mono (fun _ _ _ h => h) fun _ _ _ ⟨hb, ⟨hd, hv⟩, ht⟩ =>
    (⟨hb, hd, ht, by rw [hv], fun c _ ⟨i, hi, _⟩ => absurd hi (by omega)⟩ : Body p stk4 _ _ ∧ GX p _ _ 0)) ?_
  refine Piece.seq (chains_piece hx ht4) (Piece.seq (wotsPk_piece hx ht1) (Piece.seq (init_piece hx) ?_))
  refine Piece.seq (Piece.loop (fun z s₀ s => Body p stk4 s₀ s ∧ PS p s₀ s.mem z) (N := p.hp) hx.hp1
    fun z hz => pathBody_piece hx ht1 z hz) ?_
  exact (fin_piece hx).mono (fun _ _ _ h => h) fun s₀ s _ ⟨hb, hv⟩ =>
    ⟨⟨hb.frame, by rw [hb.esp, Proof.MlKem.X86.P0_esp], by rw [hb.rd, pushed_rd], by rw [hb.wr, Proof.MlKem.X86.P0_wr]⟩,
      hb, hv⟩

/-! ## No write of `esp`, and the stack -/

/-- No instruction of `l` writes `esp`. -/
abbrev AS (l : List Instr) : Prop := l.all (fun i => !Taint.clobbers i .esp) = true

/-- No instruction of `l` writes `ebp`. -/
abbrev ASB (l : List Instr) : Prop := l.all (fun i => !Taint.clobbers i .ebp) = true

theorem AS.app {a b : List Instr} (ha : a.all (fun i => !Taint.clobbers i .esp) = true)
    (hb : b.all (fun i => !Taint.clobbers i .esp) = true) : (a ++ b).all (fun i => !Taint.clobbers i .esp) = true := by
  rw [List.all_append, ha, hb]; rfl

theorem ASB.app {a b : List Instr} (ha : a.all (fun i => !Taint.clobbers i .ebp) = true)
    (hb : b.all (fun i => !Taint.clobbers i .ebp) = true) : (a ++ b).all (fun i => !Taint.clobbers i .ebp) = true := by
  rw [List.all_append, ha, hb]; rfl

theorem digits_as (p : Params) : AS (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
    ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)) := by
  rw [xpro_eq]
  refine AS.app (by kernel_rfl) (AS.app ?_ (by kernel_rfl))
  rw [List.all_flatMap]
  exact List.all_eq_true.mpr fun _ _ => rfl

theorem digits_asB (p : Params) : ASB (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
    ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)) := by
  rw [xpro_eq]
  refine ASB.app (by kernel_rfl) (ASB.app ?_ (by kernel_rfl))
  rw [List.all_flatMap]
  exact List.all_eq_true.mpr fun _ _ => rfl

theorem endOut_as (p : Params) (k' : Nat) : AS (Impl.SlhDsa.X86.Verify.endOut p k') := by
  rw [endOut_eq, eoBody]
  exact AS.app (by kernel_rfl) (AS.app (by kernel_rfl) (AS.app (by kernel_rfl) (AS.app (by kernel_rfl)
    (AS.app (by kernel_rfl) (all_copy _ _ _ _ _)))))

theorem endOut_asB (p : Params) (k' : Nat) : ASB (Impl.SlhDsa.X86.Verify.endOut p k') := by
  rw [endOut_eq, eoBody]
  exact ASB.app (by kernel_rfl) (ASB.app (by kernel_rfl) (ASB.app (by kernel_rfl) (ASB.app (by kernel_rfl)
    (ASB.app (by kernel_rfl) (all_copyB _ _ _ _ _)))))

theorem chainGroup_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) :
    NoSp (Impl.SlhDsa.X86.Verify.chainGroup p f) := by
  have hg : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.groupChain p k') := fun k' =>
    NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.ite (nosp_all (by kernel_rfl)) (nosp_all (by kernel_rfl)))
      (nosp_all (by kernel_rfl)))
  have hl : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.chainLane p k') := fun k' => by
    rw [chainLane_eq]
    exact NoSp.seq (nosp_all (AS.app (by kernel_rfl) (AS.app (by kernel_rfl)
      (AS.app (all_copy _ _ _ _ _) (by kernel_rfl))))) (NoSp.ite (nosp_all (by kernel_rfl)) (nosp_all (by kernel_rfl)))
  have hr : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.restoreLane p k') := fun k' => by
    rw [restoreLane_eq]
    exact NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.ite (nosp_all (by kernel_rfl)) (NoSp.ite (nosp_all (by kernel_rfl))
      (nosp_all (AS.app (by kernel_rfl) (all_copy _ _ _ _ _)))))
  have hs : NoSp (Impl.SlhDsa.X86.Verify.stepBody p f) := by
    rw [stepBody_eq]
    exact NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (thashCall_nosp _ _ _ hsp) (NoSp.seq (hr 0) (NoSp.seq (hr 1)
      (NoSp.seq (hr 2) (NoSp.seq (hr 3) (nosp_all (by kernel_rfl)))))))
  have he : AS ((List.range 4).flatMap (Impl.SlhDsa.X86.Verify.endOut p) ++
      [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 0)), .alu .add .eax (.imm 4),
        .store (Impl.SlhDsa.X86.Verify.xv 0) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.len))]) := by
    rw [groupEnd_eq]
    exact AS.app (endOut_as p 0) (AS.app (endOut_as p 1) (AS.app (endOut_as p 2) (AS.app (endOut_as p 3)
      (by kernel_rfl))))
  exact NoSp.seq (hg 0) (NoSp.seq (hg 1) (NoSp.seq (hg 2) (NoSp.seq (hg 3) (NoSp.seq (nosp_all (by kernel_rfl))
    (NoSp.seq (hl 0) (NoSp.seq (hl 1) (NoSp.seq (hl 2) (NoSp.seq (hl 3) (NoSp.seq (nosp_all (by kernel_rfl))
      (NoSp.seq (NoSp.ite (NoSp.loop hs) (nosp_all (by kernel_rfl))) (nosp_all he)))))))))))

theorem chainGroup_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) :
    noFp (Impl.SlhDsa.X86.Verify.chainGroup p f) = true := by
  have hg : ∀ k', noFp (Impl.SlhDsa.X86.Verify.groupChain p k') = true := fun k' =>
    noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_ite (fp_all (by kernel_rfl)) (fp_all (by kernel_rfl)))
      (fp_all (by kernel_rfl)))
  have hl : ∀ k', noFp (Impl.SlhDsa.X86.Verify.chainLane p k') = true := fun k' => by
    rw [chainLane_eq]
    exact noFp_seq (fp_all (ASB.app (by kernel_rfl) (ASB.app (by kernel_rfl)
      (ASB.app (all_copyB _ _ _ _ _) (by kernel_rfl))))) (noFp_ite (fp_all (by kernel_rfl)) (fp_all (by kernel_rfl)))
  have hr : ∀ k', noFp (Impl.SlhDsa.X86.Verify.restoreLane p k') = true := fun k' => by
    rw [restoreLane_eq]
    exact noFp_seq (fp_all (by kernel_rfl)) (noFp_ite (fp_all (by kernel_rfl)) (noFp_ite (fp_all (by kernel_rfl))
      (fp_all (ASB.app (by kernel_rfl) (all_copyB _ _ _ _ _)))))
  have hs : noFp (Impl.SlhDsa.X86.Verify.stepBody p f) = true := by
    rw [stepBody_eq]
    exact noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (thashCall_fp _ _ _ hsp) (noFp_seq (hr 0) (noFp_seq (hr 1)
      (noFp_seq (hr 2) (noFp_seq (hr 3) (fp_all (by kernel_rfl)))))))
  have he : ASB ((List.range 4).flatMap (Impl.SlhDsa.X86.Verify.endOut p) ++
      [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 0)), .alu .add .eax (.imm 4),
        .store (Impl.SlhDsa.X86.Verify.xv 0) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.len))]) := by
    rw [groupEnd_eq]
    exact ASB.app (endOut_asB p 0) (ASB.app (endOut_asB p 1) (ASB.app (endOut_asB p 2) (ASB.app (endOut_asB p 3)
      (by kernel_rfl))))
  exact noFp_seq (hg 0) (noFp_seq (hg 1) (noFp_seq (hg 2) (noFp_seq (hg 3) (noFp_seq (fp_all (by kernel_rfl))
    (noFp_seq (hl 0) (noFp_seq (hl 1) (noFp_seq (hl 2) (noFp_seq (hl 3) (noFp_seq (fp_all (by kernel_rfl))
      (noFp_seq (noFp_ite (noFp_loop hs) (fp_all (by kernel_rfl))) (fp_all he)))))))))))

theorem xmssPk_body_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) (hsp1 : NoSp f.t1) :
    NoSp (.seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))
      (.seq (Impl.SlhDsa.X86.Verify.permTable p) (.seq (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b)
        (.seq (Impl.SlhDsa.X86.Verify.wotsPk p f)
          (.seq (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
              .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
            (.seq (.loop (Impl.SlhDsa.X86.Verify.pathBody p f) .ne)
              (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))))))))) := by
  have hpt : NoSp (Impl.SlhDsa.X86.Verify.permTable p) :=
    NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.loop (NoSp.seq (nosp_all (by kernel_rfl))
      (NoSp.seq (NoSp.loop (nosp_all (by kernel_rfl))) (nosp_all (by kernel_rfl)))))
  have hw : NoSp (Impl.SlhDsa.X86.Verify.wotsPk p f) := by
    rw [wotsPk_eq]
    exact NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (thashCall_nosp _ _ _ hsp1) (nosp_all (all_copy _ _ _ _ _)))
  have hpb : NoSp (Impl.SlhDsa.X86.Verify.pathBody p f) := by
    rw [pathBody_eq]
    exact NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.ite (nosp_all (all_copy _ _ _ _ _))
      (nosp_all (AS.app (all_copy _ _ _ _ _) (all_copy _ _ _ _ _)))) (NoSp.seq (nosp_all (by kernel_rfl))
        (NoSp.seq (thashCall_nosp _ _ _ hsp1) (nosp_all (by kernel_rfl)))))
  exact NoSp.seq (nosp_all (digits_as p)) (NoSp.seq hpt (NoSp.seq (NoSp.loop (chainGroup_nosp p f hsp))
    (NoSp.seq hw (NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.loop hpb) (nosp_all (all_copy _ _ _ _ _)))))))

theorem xmssPk_body_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) (hsp1 : noFp f.t1 = true) :
    noFp (.seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p) ++
        ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 0) .eax] : List Instr)))
      (.seq (Impl.SlhDsa.X86.Verify.permTable p) (.seq (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b)
        (.seq (Impl.SlhDsa.X86.Verify.wotsPk p f)
          (.seq (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Verify.xv 3) .eax,
              .mov .eax (.mem Impl.SlhDsa.X86.Verify.xIdx), .store (Impl.SlhDsa.X86.Verify.xv 8) .eax])
            (.seq (.loop (Impl.SlhDsa.X86.Verify.pathBody p f) .ne)
              (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (p.n + 32)) (p.n / 4))))))))) = true := by
  have hpt : noFp (Impl.SlhDsa.X86.Verify.permTable p) = true :=
    noFp_seq (fp_all (by kernel_rfl)) (noFp_loop (noFp_seq (fp_all (by kernel_rfl))
      (noFp_seq (noFp_loop (fp_all (by kernel_rfl))) (fp_all (by kernel_rfl)))))
  have hw : noFp (Impl.SlhDsa.X86.Verify.wotsPk p f) = true := by
    rw [wotsPk_eq]
    exact noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (thashCall_fp _ _ _ hsp1) (fp_all (all_copyB _ _ _ _ _)))
  have hpb : noFp (Impl.SlhDsa.X86.Verify.pathBody p f) = true := by
    rw [pathBody_eq]
    exact noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_ite (fp_all (all_copyB _ _ _ _ _))
      (fp_all (ASB.app (all_copyB _ _ _ _ _) (all_copyB _ _ _ _ _)))) (noFp_seq (fp_all (by kernel_rfl))
        (noFp_seq (thashCall_fp _ _ _ hsp1) (fp_all (by kernel_rfl)))))
  exact noFp_seq (fp_all (digits_asB p)) (noFp_seq hpt (noFp_seq (noFp_loop (chainGroup_fp p f hsp))
    (noFp_seq hw (noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_loop hpb) (fp_all (all_copyB _ _ _ _ _)))))))

theorem xmssPk_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) (hsp1 : NoSp f.t1) :
    NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f) := by
  rw [xmssPk_eq]; exact NoSp.leaf (xmssPk_body_nosp p f hsp hsp1)

theorem xmssPk_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) (hsp1 : noFp f.t1 = true) :
    noFp (Impl.SlhDsa.X86.Verify.xmssPk p f) = true := by
  rw [xmssPk_eq]; exact Fp.leaf (xmssPk_body_fp p f hsp hsp1)

theorem xmssPk_stackUse (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) :
    stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) = max (stackUse f.t4) (stackUse f.t1) + 36 := by
  simp only [Impl.SlhDsa.X86.Verify.xmssPk, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Verify.permTable,
    Impl.SlhDsa.X86.Verify.permDigit, Impl.SlhDsa.X86.Verify.chainGroup, Impl.SlhDsa.X86.Verify.groupChain,
    Impl.SlhDsa.X86.Verify.chainLane, Impl.SlhDsa.X86.Verify.stepBody, Impl.SlhDsa.X86.Verify.restoreLane,
    Impl.SlhDsa.X86.Verify.wotsPk, Impl.SlhDsa.X86.Verify.pathBody, thashCall_su, stackUse, frameBytes,
    Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero, Nat.max_self,
    Nat.add_assoc, Nat.add_max_add_right, Nat.reduceAdd, Nat.reduceMul, Nat.zero_add]

/-! ## `Verified` -/

theorem xmssSigLen_le {p : Params} (hx : XP p) : p.xmssSigLen ≤ 16800 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add hx.len67 hx.hp) hx.n32) (by decide)

/-- `xmssPk` meets its contract, for the stack `thash4`'s and 36 bytes. -/
theorem xmssPk_verified {p : Params} (hx : XP p) (hf : Proof.SlhDsa.Fam7 p) {stk4 : Nat} (hs : stk4 ≤ 4096)
    {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4) (ht1 : T4 p stk4 f.t1 1) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p (stk4 + 36)) := by
  refine Piece.verified ((xmssPk_piece hx ht4 ht1 (xmssPk_body_nosp p f ht4.sp ht1.sp) (xmssPk_body_fp p f ht4.fp ht1.fp)).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hl => ?_) ⟨vsat p.xmssSigLen, vsat_regions hs (xmssSigLen_le hx), ⟨_, _, vsat_env hf hx.n32 _⟩,
      by rw [vsat_arg1]; exact Nat.two_pow_pos _⟩
  obtain ⟨habi, henv, hv, fr⟩ := h₀.base.post hx.n32 hl
  refine ⟨habi, fun pk a16 he => ⟨henv pk a16 he, ?_, fr⟩⟩
  have e₁ : pkS p s₀ = pk := he.seedA 0 (by decide)
  have e₂ : a16S p s₀ = a16 := he.adrsA 0 (by decide)
  rw [hv, ← e₁, ← e₂, Proof.SlhDsa.xmssPkFromSig_eq p (a16S_length p s₀) (arg s₀ 1).isLt]
  rfl

/-! ## The parameter sets -/

theorem sets_shake {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : p.family = .shake := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem sets_fp {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : FP p := by
  have hf := FamOk.shake (sets_shake h)
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, hf, by decide, by decide, by decide, by decide, by decide⟩

theorem sets_xp {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : XP p := by
  have hf := FamOk.shake (sets_shake h)
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, hf, by decide, by decide, by decide, by decide⟩

theorem fp_sha2 : FP sha2_128s :=
  ⟨by decide, FamOk.of_fam7 (.inr rfl), by decide, by decide, by decide, by decide, by decide⟩

theorem xp_sha2 : XP sha2_128s :=
  ⟨by decide, FamOk.of_fam7 (.inr rfl), by decide, by decide, by decide, by decide⟩

/-- `forsPk` meets its contract for SLH-DSA-SHAKE-128s, -128f and -256s. -/
theorem forsPk_verified_sets {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) {stk4 : Nat}
    (hs : stk4 ≤ 4096) {f : Impl.SlhDsa.X86.Shake.Fns} (hv : Verified X86.target f.t4 (thash4Contract (famOf p) p.n stk4))
    (hsp : NoSp f.t4) (hsu : stackUse f.t4 ≤ stk4)
    (hv1 : Verified X86.target f.t1 (thash4Contract (famOf p) p.n stk4 1)) (hsp1 : NoSp f.t1)
    (hsu1 : stackUse f.t1 ≤ stk4) (hfp : noFp f.t4 = true) (hfp1 : noFp f.t1 = true) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p (stk4 + 36)) :=
  forsPk_verified (sets_fp h) (.inl (sets_shake h)) hs ⟨hv, hsp, hsu, hfp⟩ ⟨hv1, hsp1, hsu1, hfp1⟩

/-- `xmssPk` meets its contract for SLH-DSA-SHAKE-128s, -128f and -256s. -/
theorem xmssPk_verified_sets {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) {stk4 : Nat}
    (hs : stk4 ≤ 4096) {f : Impl.SlhDsa.X86.Shake.Fns} (hv : Verified X86.target f.t4 (thash4Contract (famOf p) p.n stk4))
    (hsp : NoSp f.t4) (hsu : stackUse f.t4 ≤ stk4)
    (hv1 : Verified X86.target f.t1 (thash4Contract (famOf p) p.n stk4 1)) (hsp1 : NoSp f.t1)
    (hsu1 : stackUse f.t1 ≤ stk4) (hfp : noFp f.t4 = true) (hfp1 : noFp f.t1 = true) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p (stk4 + 36)) :=
  xmssPk_verified (sets_xp h) (.inl (sets_shake h)) hs ⟨hv, hsp, hsu, hfp⟩ ⟨hv1, hsp1, hsu1, hfp1⟩

end VG.Proof.SlhDsa.X86.VerifyPk
