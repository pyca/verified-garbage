module

-- separate module: the leaves' loop and the call of `wotsLeaves4`, a stage of `xmssTree`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
public import VerifiedGarbage.Proof.SlhDsa.XmssSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `xmssTree`: the leaves

The loop of the leaves, four at a time by `wotsLeaves4` (`leafBody`), as a
`Piece` (`leaves_piece`), from the invariant `LInv` after `j` groups: the
digits, the first `4j` leaves at `oN`, and once `idx < 4j` the WOTS⁺
signature by `idx` at `sig`. A group (`body_piece`) is the arguments
(`args_piece`), the call (`wcall_piece`, from `wots4Contract`: `wpre`,
`wpost`) and the next key pair (`next_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.XmssT

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (wotsAdrs treeAdrs)
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf leaf_eq)

/-- The code of the callees. -/
abbrev wotsC (p : Params) (t4name : String) (t4 : Prog isa) : Prog isa :=
  Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) t4name t4

/-- The callee's permissions: its arguments, `scratch` and `d..d+l` of the
signature. -/
abbrev rdC (s₀ : State) (k : Nat) : List Region := [below (s₀.gpr .esp - 16) (4 * k)]
abbrev wrC (s₀ : State) (d l : Nat) : List Region := [⟨scrA s₀, scratchLen⟩, ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩]

/-! ## The invariant -/

/-- After `j` groups (`esi` the key pair `4e` of the next). -/
structure LInv (p : Params) (stack e j : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 (4 * e)
  dig : ∀ i < p.len, digitAt s.mem (scrA s₀) i = (wotsDigits p (msgOf p s₀)).getD i 0
  nodes : ∀ k < 4 * j, bytesAt s.mem (at' (scrA s₀) (Layout.oN + k * p.n)) p.n =
    leaf p (skOf p s₀) (pkOf p s₀) (aOf p s₀) k
  wsig : (arg s₀ 1).toNat < 4 * j → bytesAt s.mem (sigA s₀) (p.len * p.n) =
    wotsSign p (msgOf p s₀) (skOf p s₀) (pkOf p s₀) (wotsAdrs (aOf p s₀) (arg s₀ 1).toNat)

theorem LInv.regs {p : Params} {stack e j : Nat} {s₀ s s' : State} (h : LInv p stack e j s₀ s)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hb : s'.gpr .ebx = s.gpr .ebx)
    (hs : s'.gpr .esp = s.gpr .esp) (hi : s'.gpr .esi = s.gpr .esi) : LInv p stack e j s₀ s' where
  ctx := ⟨by rw [hb, h.ctx.bx], by rw [hs, h.ctx.sp], by rw [hrd, h.ctx.rd], by rw [hwr, h.ctx.wr],
    by rw [hm]; exact h.ctx.fr⟩
  esi := by rw [hi, h.esi]
  dig := by rw [hm]; exact h.dig
  nodes := by rw [hm]; exact h.nodes
  wsig := by rw [hm]; exact h.wsig

/-! ## The arguments -/

/-- After the arguments: `eax` the key pair, `ecx` `sig`, `edx` `idx`. -/
def A1 (p : Params) (stack j : Nat) (s₀ s : State) : Prop :=
  LInv p stack j j s₀ s ∧ s.gpr .eax = BitVec.ofNat 32 (4 * j) ∧ s.gpr .ecx = arg s₀ 0 ∧ s.gpr .edx = arg s₀ 1

theorem args_wp {p : Params} {stack j : Nat} {s₀ s : State} (he : Ent p stack s₀) (h : LInv p stack j j s₀ s) :
    WP isa (.block [.mov .eax (.reg .esi), .mov .ecx (.mem Impl.SlhDsa.X86.Xmss.aSig),
      .mov .edx (.mem Impl.SlhDsa.X86.Xmss.aIdx)]) s (A1 p stack j s₀) := by
  simp only [Impl.SlhDsa.X86.Xmss.aSig, Impl.SlhDsa.X86.Xmss.aIdx, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.at_]
  refine wp_mov fun s₁ u₁ => ?_
  have e₁ : s₁.gpr .esp = s₀.gpr .esp - 16 := by rw [u₁.other _ (by decide), h.ctx.sp]
  refine wp_ldm' e₁ (addr_arg s₀ 0) (by rw [u₁.rd, u₁.wr]; exact arg_in he h.ctx (by decide)) fun s₂ u₂ => ?_
  have e₂ : s₂.gpr .esp = s₀.gpr .esp - 16 := by rw [u₂.other _ (by decide), e₁]
  refine wp_ldm' e₂ (addr_arg s₀ 1) (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact arg_in he h.ctx (by decide))
    fun s₃ u₃ => WP.block_nil ?_
  have hm : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  refine ⟨h.regs hm (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₃.other _ (by decide), e₂, h.ctx.sp])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]), ?_, ?_, ?_⟩
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h.esi]
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.mem, h.ctx.arg he (by decide)]
  · rw [u₃.gpr, u₂.mem, u₁.mem, h.ctx.arg he (by decide)]

/-! ## Calls from the body -/

theorem Ctx.espNat {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v) :
    (v.gpr .esp).toNat = (s₀.gpr .esp).toNat - 16 := by
  rw [hc.sp, show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, sub_toNat (by have := he.sp; have := he.st; omega_arith)]

/-- The stack below the body's `esp`, within the entry's. -/
theorem vstk_sub {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v) {k : Nat}
    (hk : 16 + k ≤ stack) : Region.Sub (below (v.gpr .esp) k) (below (s₀.gpr .esp) stack) := by
  rw [hc.sp]; exact below_in hk he.sp

/-- The callee's memory, in `scratch`. -/
theorem ent_byte {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    {rs : List Reg} (hrs : .esp ∉ rs) (hk : 20 + 4 * rs.length ≤ stack) {o : Nat} (ho : o < 65536) :
    (pushed rs v).callEntry.mem (at' (scrA s₀) o) = v.mem (at' (scrA s₀) o) := by
  have hfit : 4 * rs.length + 4 ≤ (v.gpr .esp).toNat := by rw [hc.espNat he]; have := he.sp; omega_arith
  refine callEntry_frame hfit hrs _ fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact fun hx => he.stkS (vstk_sub he hc (by omega_arith)) _ hx (Offset.contains_base _ (by
    simp only [scratchLen]; omega_arith) (by omega_arith))

theorem ent_env {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    {rs : List Reg} (hrs : .esp ∉ rs) (hk : 20 + 4 * rs.length ≤ stack) :
    Env p (pushed rs v).callEntry.mem (scrA s₀) (pkOf p s₀) (aOf p s₀) := by
  have hfit : 4 * rs.length + 4 ≤ (v.gpr .esp).toNat := by rw [hc.espNat he]; have := he.sp; omega_arith
  refine env_keep he.n32 (hc.env he) ((callEntry_frame hfit hrs).mono fun r hr => List.mem_append_right _ hr)
    fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact (he.stkS (vstk_sub he hc (by omega_arith))).symm.sub_left (Region.sub_prefix (by rw [eT]; decide))

theorem ent_bytes {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    {rs : List Reg} (hrs : .esp ∉ rs) (hk : 20 + 4 * rs.length ≤ stack) {o l : Nat} (ho : o + l ≤ 65536) :
    bytesAt (pushed rs v).callEntry.mem (at' (scrA s₀) o) l = bytesAt v.mem (at' (scrA s₀) o) l :=
  Proof.MlKem.bytesAt_congr fun i hi => by
    rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact ent_byte he hc hrs hk (by omega_arith)

/-- The arguments a callee of three arguments sees. -/
theorem args3 {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    (rd wr : List Region) :
    arg ((pushed [.edx, .ecx, .eax] v).callEntry.withRegions rd wr) 0 = v.gpr .eax ∧
      arg ((pushed [.edx, .ecx, .eax] v).callEntry.withRegions rd wr) 1 = v.gpr .ecx ∧
      arg ((pushed [.edx, .ecx, .eax] v).callEntry.withRegions rd wr) 2 = v.gpr .edx := by
  have hfit : 4 * [Reg.edx, .ecx, .eax].length + 4 ≤ (v.gpr .esp).toNat := by
    rw [hc.espNat he]; have := he.sp; have := he.st; simp only [List.length_cons, List.length_nil]; omega_arith
  simp only [arg_withRegions]
  exact ⟨callEntry_arg hfit (by decide) (i := 0) (by decide), callEntry_arg hfit (by decide) (i := 1) (by decide),
    callEntry_arg hfit (by decide) (i := 2) (by decide)⟩

/-- The bytes at `a`, as `L` strings of `n`. -/
theorem bytesAt_chunks (m : Mem) (a : Addr) (n : Nat) : ∀ L,
    bytesAt m a (L * n) = (List.range L).flatMap fun i => bytesAt m (a + BitVec.ofNat 64 (i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.succ_mul, Proof.MlKem.bytesAt_add, bytesAt_chunks m a n L, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem wotsSign_eq (p : Params) (M skSeed pkSeed a16 : List Byte) (idx : Nat) :
    wotsSign p M skSeed pkSeed (wotsAdrs a16 idx) =
      (List.range p.len).flatMap fun i =>
        Proof.SlhDsa.wotsChainAt p skSeed pkSeed a16 idx i ((wotsDigits p M).getD i 0) := rfl

/-! ## The call of `wotsLeaves4` -/

section WCall
variable {p : Params} {stack stkW j : Nat} {s₀ v : State} (he : Ent p stack s₀) (hW : 32 + stkW ≤ stack)
  (hj : 4 * j + 4 ≤ 2 ^ p.hp)

/-- The callee's entry state. -/
abbrev wEnt (s₀ v : State) (p : Params) : State :=
  (pushed [.edx, .ecx, .eax] v).callEntry.withRegions (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n))

include he hW hj in
theorem wpre (h : A1 p stack j s₀ v) :
    CallPre (wots4Contract p stkW) [.edx, .ecx, .eax] (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n)) v := by
  obtain ⟨hI, ha, hcx, hdx⟩ := h
  have hc := hI.ctx
  have hps := he.ps
  have hn32 := hps.n32
  have hp512 := hps.pow
  obtain ⟨a0, a1, a2⟩ := args3 he hc (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n))
  have hsl : 0 + p.len * p.n ≤ p.xmssSigLen := by rw [sigLen_eq]; omega_arith
  have h3 : [Reg.edx, .ecx, .eax].length = 3 := rfl
  have hR := callee_regions he hc (rs := [.edx, .ecx, .eax]) (stk := stkW) (by rw [h3]; omega_arith) hsl
  obtain ⟨cov, covw⟩ := callee_cov he hc (rs := [.edx, .ecx, .eax]) hsl
  have hbx : (wEnt s₀ v p).gpr .ebx = s₀.gpr .ebx := by
    rw [State.withRegions_gpr, callEntry_gpr' _ _ (by decide), hc.bx]
  have hS : scrA (wEnt s₀ v p) = scrA s₀ := by rw [scrA, hbx]
  have h4j : (BitVec.ofNat 32 (4 * j)).toNat = 4 * j := toNat_ofNat_lt (by omega_arith)
  refine ⟨⟨?_, ⟨pkOf p s₀, aOf p s₀, ?_⟩, ?_, ?_, ?_, fun i hi => ?_⟩, cov, covw⟩
  · have eo : (arg (wEnt s₀ v p) 1).setWidth 64 = sigA s₀ + BitVec.ofNat 64 0 := by
      rw [a1, hcx, BitVec.add_zero]
    rw [eo]; exact hR
  · rw [hS, State.withRegions_mem]
    exact ent_env he hc (by decide) (by rw [h3]; omega_arith)
  · rw [a0, ha, h4j]; omega_arith
  · rw [a0, ha, h4j, eSlots]
    have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega_arith) hn32
    omega_arith
  · rw [a2, hdx]; exact he.idx
  · rw [hS]
    simp only [digitAt, State.withRegions_mem]
    rw [ent_byte he hc (by decide) (by rw [h3]; omega_arith) (by rw [eDig]; have := hps.len; omega_arith)]
    have := hI.dig i hi
    simp only [digitAt] at this
    rw [this]
    have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) (msgOf p s₀) i
    simp only [Params.w, hps.lgw] at this
    exact this

/-- What a call of `wotsLeaves4` keeps of `scratch`. -/
theorem wc_disj {S sig : Addr} {X kp stk : Nat} {sp : BitVec 32} (hn : p.n ≤ 32)
    (hsig : Region.Disjoint ⟨sig, X⟩ ⟨S, Layout.oSigTmp⟩) (hX : p.len * p.n ≤ X)
    (hstk : (below sp stk).Disjoint ⟨S, scratchLen⟩) (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots) {o l : Nat}
    (ho : (Layout.oDigits ≤ o ∧ o + l ≤ Layout.oDigits + 128) ∨ (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + kp * p.n)) :
    ∀ r ∈ wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp stk], Region.Disjoint ⟨at' S o, l⟩ r := by
  rw [eSlots, Nat.add_mul] at hkp
  simp only [eDig, eN] at ho
  have hol : o + l ≤ Layout.oSigTmp := by rw [eT]; rcases ho with h | h <;> omega_arith
  have h1 : 12640 ≤ o := by rcases ho with h | h <;> omega_arith
  intro r hr
  simp only [wotsChanges, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl) | rfl | rfl
  · have h := Offset.disjoint S (d := o) (n := l) (e := 0) (k := 1600) (.inr (by omega_arith))
      (by rw [eT] at hol; omega_arith) (by omega_arith)
    rwa [show S + BitVec.ofNat 64 0 = S from BitVec.add_zero S] at h
  · exact Offset.disjoint S (.inr (by omega_arith)) (by rw [eT] at hol; omega_arith) (by omega_arith)
  · exact Offset.disjoint S (.inr (by simp only [Layout.oVars]; omega_arith)) (by rw [eT] at hol; omega_arith)
      (by simp only [Layout.oVars]; omega_arith)
  · exact Offset.disjoint S (.inr (by simp only [eLA, Layout.strideA]; omega_arith)) (by rw [eT] at hol; omega_arith)
      (by simp only [eLA, Layout.strideA]; omega_arith)
  · exact Offset.disjoint S (.inr (by simp only [eLB, Layout.strideB]; omega_arith)) (by rw [eT] at hol; omega_arith)
      (by simp only [eLB, Layout.strideB]; omega_arith)
  · refine Offset.disjoint S ?_ (by rw [eT] at hol; omega_arith) (by rw [eN]; omega_arith)
    rw [eN]; rcases ho with h | h <;> omega_arith
  · refine Offset.disjoint S ?_ (by rw [eT] at hol; omega_arith) (by rw [eK]; omega_arith)
    rw [eK]; rcases ho with h | h <;> omega_arith
  · exact sig_scr hsig hol |>.symm.sub_left (Region.sub_prefix hX) |>.symm
  · exact (hstk.sub_right (Offset.sub_base S (by simp only [scratchLen]; rw [eT] at hol; omega_arith))).symm

/-- The regions a call of `wotsLeaves4` changes are within `W`. -/
theorem wc_sub {S sig : Addr} {X kp stk : Nat} {sp : BitVec 32} {B : Region}
    (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots) (hX : p.len * p.n ≤ X) (hB : Region.Sub (below sp stk) B) :
    ∀ r ∈ wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp stk],
      ∃ R ∈ changes p S ++ [⟨sig, X⟩, B], Region.Sub r R := by
  intro r hr
  simp only [wotsChanges, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl) | rfl | rfl
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' S Layout.oVars, 384⟩, by simp [changes], Region.sub_prefix (by decide)⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩))), fun _ h => h⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩))), fun _ h => h⟩
  · rw [eSlots, Nat.add_mul] at hkp
    exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes],
      Offset.sub S (by omega_arith) (by rw [eSlots]; omega_arith)⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp, Region.sub_prefix hX⟩
  · exact ⟨_, by simp, hB⟩

end WCall

/-- A byte apart from a frame's regions. -/
theorem frame_byte {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {x : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨x, 1⟩ r) : m' x = m x :=
  hf x fun r hr hc => hd r hr x (Region.contains_self x 1) hc

/-- The stack below `E - k` within the body's. -/
theorem sub_body {E : BitVec 32} {stack k l : Nat} (hk : 16 ≤ k) (hkl : k + l ≤ stack) (hs : stack ≤ E.toNat) :
    Region.Sub (below (E - BitVec.ofNat 32 k) l) (below (E - 16) (stack - 16)) := by
  show Region.Sub ⟨(E - BitVec.ofNat 32 k - BitVec.ofNat 32 l).setWidth 64, l⟩
    ⟨(E - 16 - BitVec.ofNat 32 (stack - 16)).setWidth 64, stack - 16⟩
  rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, sub16]
  exact bsub (by omega_arith) (by omega_arith) (by omega_arith)

theorem sub_body' {E : BitVec 32} {stack l : Nat} (hl : 16 + l ≤ stack) (hs : stack ≤ E.toNat) :
    Region.Sub (below (E - 16) l) (below (E - 16) (stack - 16)) :=
  below_sub (by omega_arith) (by
    rw [show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, sub_toNat (by omega_arith)]; omega_arith)

section WPost
variable {p : Params} {stack stkW j : Nat} {s₀ v : State} (he : Ent p stack s₀) (hW : 32 + stkW ≤ stack)
  (hj : 4 * j + 4 ≤ 2 ^ p.hp)
include he hW hj

/-- The state after the call of `wotsLeaves4`. -/
theorem wpost (hv : A1 p stack j s₀ v) {s' : State} (h₁ : s'.rd = v.rd) (h₂ : s'.wr = v.wr)
    (h₃ : ∀ r ∈ calleeSaved, s'.gpr r = v.gpr r)
    (h₅ : ∃ s₂ : State, Frame [below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length)] s₂.mem s'.mem ∧
      (wots4Contract p stkW).post (wEnt s₀ v p) s₂) : LInv p stack j (j + 1) s₀ s' := by
  obtain ⟨hI, ha, hcx, hdx⟩ := hv
  obtain ⟨s₂, f₂, post⟩ := h₅
  have hc := hI.ctx
  have hps := he.ps
  have hn32 := hps.n32
  have hl := hps.len
  have hp512 := hps.pow
  have hsp := he.sp
  have hst := he.st
  have hln := hps.lnLe
  have h3 : [Reg.edx, .ecx, .eax].length = 3 := rfl
  obtain ⟨a0, a1, a2⟩ := args3 he hc (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n))
  have hbx : (wEnt s₀ v p).gpr .ebx = s₀.gpr .ebx := by
    rw [State.withRegions_gpr, callEntry_gpr' _ _ (by decide), hc.bx]
  have hS : scrA (wEnt s₀ v p) = scrA s₀ := by rw [scrA, hbx]
  have cesp : (wEnt s₀ v p).gpr .esp = s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * 3) := by
    rw [State.withRegions_gpr, callee_esp hc, h3]
  have h4j : (BitVec.ofNat 32 (4 * j)).toNat = 4 * j := toNat_ofNat_lt (by omega_arith)
  have hfit : 4 * [Reg.edx, .ecx, .eax].length + 4 ≤ (v.gpr .esp).toNat := by
    rw [hc.espNat he, h3]; omega_arith
  have hcm : Frame [below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length + 4)] v.mem
      (pushed [.edx, .ecx, .eax] v).callEntry.mem := callEntry_frame hfit (by decide)
  have envC : Env p (wEnt s₀ v p).mem (scrA s₀) (pkOf p s₀) (aOf p s₀) := by
    rw [State.withRegions_mem]; exact ent_env he hc (by decide) (by rw [h3]; omega_arith)
  have skC : SkAt p (wEnt s₀ v p).mem (scrA s₀) (skOf p s₀) := by
    unfold SkAt
    rw [State.withRegions_mem, ent_bytes he hc (by decide) (by rw [h3]; omega_arith)
      (by rw [eSk]; omega_arith)]
    exact hc.sk he
  simp only [wots4Contract] at post
  rw [hS, a0, a1, a2, ha, hcx, hdx, cesp, h4j] at post
  obtain ⟨-, nodes₂, sigIn, sigOut, fr₂⟩ := post (pkOf p s₀) (aOf p s₀) (skOf p s₀) envC skC
  -- the frame, from `v`
  have hB₁ : Region.Sub (below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length + 4))
      (below (s₀.gpr .esp - 16) (stack - 16)) := by
    rw [hc.sp, h3]; exact sub_body' (by omega_arith) hsp
  have hB₂ : Region.Sub (below (s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * 3)) stkW)
      (below (s₀.gpr .esp - 16) (stack - 16)) := sub_body (by omega_arith) (by omega_arith) hsp
  have hB₃ : Region.Sub (below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length))
      (below (s₀.gpr .esp - 16) (stack - 16)) := by
    rw [hc.sp, h3]; exact sub_body' (by omega_arith) hsp
  have FU : Frame (wotsChanges p (scrA s₀) (4 * j) ++ [⟨sigA s₀, p.len * p.n⟩, below (s₀.gpr .esp - 16) (stack - 16)])
      v.mem s'.mem := by
    rw [State.withRegions_mem] at fr₂
    refine (hcm.sub fun r hr => ?_).trans ((fr₂.sub fun r hr => ?_).trans (f₂.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, hB₁⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, by simp, fun _ h => h⟩
        · exact ⟨_, by simp, hB₂⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, hB₃⟩
  have hkp : (4 * j + 4) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [eSlots]; have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega_arith) hn32; omega_arith
  have hX : p.len * p.n ≤ p.xmssSigLen := by rw [sigLen_eq]; omega_arith
  have hstkS : (below (s₀.gpr .esp - 16) (stack - 16)).Disjoint ⟨scrA s₀, scratchLen⟩ := he.stkS he.wstkSub
  have keep : ∀ {o l : Nat}, ((Layout.oDigits ≤ o ∧ o + l ≤ Layout.oDigits + 128) ∨
      (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + 4 * j * p.n)) →
      ∀ r ∈ wotsChanges p (scrA s₀) (4 * j) ++ [⟨sigA s₀, p.len * p.n⟩, below (s₀.gpr .esp - 16) (stack - 16)],
        Region.Disjoint ⟨at' (scrA s₀) o, l⟩ r := fun ho => wc_disj hn32 he.R.out_scr hX hstkS hkp ho
  -- the stack apart from `scratch` and `sig`
  have hB₃S : ∀ r ∈ [below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length)], Region.Disjoint ⟨scrA s₀, scratchLen⟩ r :=
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hstkS.sub_left hB₃).symm
  have hB₃O : ∀ r ∈ [below (v.gpr .esp) (4 * [Reg.edx, .ecx, .eax].length)], Region.Disjoint ⟨sigA s₀, p.xmssSigLen⟩ r :=
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (he.stkO fun x h => he.wstkSub x (hB₃ x h)).symm
  refine ⟨hc.step (by rw [h₃ _ (by simp [calleeSaved])]) (by rw [h₃ _ (by simp [calleeSaved])]) h₁ h₂ FU
      (wc_sub hkp hX (fun _ h => h)), by rw [h₃ _ (by simp [calleeSaved]), hI.esi], fun i hi => ?_, fun k hk => ?_,
    fun hi => ?_⟩
  · have e := hI.dig i hi
    simp only [digitAt] at e ⊢
    rw [frame_byte FU (keep (o := Layout.oDigits + i) (.inl ⟨by omega_arith, by omega_arith⟩)), e]
  · by_cases hk' : k < 4 * j
    · rw [Proof.MlKem.bytesAt_frame FU (keep (.inr ⟨by omega_arith, by
        have := Nat.mul_le_mul_right p.n (show k + 1 ≤ 4 * j by omega_arith); rw [Nat.add_mul, Nat.one_mul] at this
        omega_arith⟩)) (by omega_arith)]
      exact hI.nodes k hk'
    · obtain ⟨c, hc4, rfl⟩ : ∃ c, c < 4 ∧ k = 4 * j + c := ⟨k - 4 * j, by omega_arith, by omega_arith⟩
      have hk2 : (4 * j + c + 1) * p.n ≤ (4 * j + 4) * p.n := Nat.mul_le_mul_right _ (by omega_arith)
      rw [Proof.MlKem.bytesAt_frame f₂ (fun r hr => (hB₃S r hr).sub_left (Offset.sub_base _ (by
        simp only [scratchLen]; rw [eN]; rw [Nat.add_mul, Nat.one_mul] at hk2; rw [eSlots] at hkp; omega_arith)))
        (by omega_arith), nodes₂ c hc4, leaf_eq]
  · rw [Proof.MlKem.bytesAt_frame f₂ (fun r hr => (hB₃O r hr).sub_left (Region.sub_prefix hX)) (by omega_arith)]
    by_cases hin : 4 * j ≤ (arg s₀ 1).toNat ∧ (arg s₀ 1).toNat < 4 * j + 4
    · rw [bytesAt_chunks, wotsSign_eq]
      refine Proof.SlhDsa.flatMap_range_congr fun i hi' => ?_
      rw [sigIn hin i hi']
      congr 1
      have e := hI.dig i hi'
      simp only [digitAt, State.withRegions_mem] at e ⊢
      rw [ent_byte he hc (by decide) (by rw [h3]; omega_arith) (by rw [eDig]; omega_arith), e]
    · rw [sigOut hin, State.withRegions_mem, Proof.MlKem.bytesAt_frame hcm (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (he.stkO fun x h => he.wstkSub x (hB₁ x h)).symm.sub_left (Region.sub_prefix hX)) (by omega_arith)]
      exact hI.wsig (by omega_arith)

end WPost

/-! ## The pieces -/

section Pieces
variable {p : Params} {stack : Nat}

/-- The arguments' block. -/
theorem args_taint :
    (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block [.mov .eax (.reg .esi), .mov .ecx (.mem Impl.SlhDsa.X86.Xmss.aSig),
      .mov .edx (.mem Impl.SlhDsa.X86.Xmss.aIdx)]) (.block [] 1024)).isSome = true := by
  taint_decide

theorem next_taint (hp : Nat) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block [.alu .add .esi (.imm 4),
      .alu .cmp .esi (.imm (BitVec.ofNat 32 (2 ^ hp)))]) (.block [] 1024)).isSome = true := by
  rfl

/-- `esp`, `ebx` and `esi` agree in two runs. -/
theorem linv_agree {e j : Nat} {s₀ s₀' s s' : State} (hp : (xmssContract p stack).pub s₀ s₀')
    (h : LInv p stack e j s₀ s) (h' : LInv p stack e j s₀' s') : ∀ r ∈ [Reg.esp, .ebx, .esi], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h.ctx.sp, h'.ctx.sp, hp.2.1]
  · rw [h.ctx.bx, h'.ctx.bx, hp.1]
  · rw [h.esi, h'.esi]

theorem args_piece (j : Nat) :
    Piece (Ent p stack) (xmssContract p stack).pub (LInv p stack j j) (A1 p stack j)
      (.block [.mov .eax (.reg .esi), .mov .ecx (.mem Impl.SlhDsa.X86.Xmss.aSig),
        .mov .edx (.mem Impl.SlhDsa.X86.Xmss.aIdx)]) :=
  pieceSse [.esp, .ebx, .esi] (fun _ _ he h => args_wp he h)
    (fun _ _ _ _ _ _ hp h h' => linv_agree hp h h') args_taint

theorem next_wp {j : Nat} {s₀ s : State} (he : Ent p stack s₀) (hj : 4 * j + 4 ≤ 2 ^ p.hp)
    (h : LInv p stack j (j + 1) s₀ s) :
    WP isa (.block [.alu .add .esi (.imm 4), .alu .cmp .esi (.imm (BitVec.ofNat 32 (2 ^ p.hp)))]) s
      fun s' => LInv p stack (j + 1) (j + 1) s₀ s' ∧ isa.eval .ne s' = some (decide (j + 1 < 2 ^ p.hp / 4)) := by
  have hp4 := he.ps.pow4
  have hp512 := he.ps.pow
  refine wp_addi fun s₁ u₁ => ?_
  have e₁ : s₁.gpr .esi = BitVec.ofNat 32 (4 * (j + 1)) := by
    rw [u₁.gpr, h.esi, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, BitVec.ofNat_add_ofNat,
      show 4 * (j + 1) = 4 * j + 4 by omega_arith]
  refine wp_cmpi fun s₂ u₂ _ hz => WP.block_nil ⟨?_, ?_⟩
  · have hm : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
    refine ⟨h.ctx.step (rs := []) (by rw [u₂.gpr, u₁.other _ (by decide)]) (by rw [u₂.gpr, u₁.other _ (by decide)])
      (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [hm]; exact Frame.refl _ _)
      (fun _ h => absurd h List.not_mem_nil), by rw [u₂.gpr, e₁], by rw [hm]; exact h.dig,
      by rw [hm]; exact h.nodes, by rw [hm]; exact h.wsig⟩
  · show s₂.zf.map (!·) = _
    rw [hz, e₁, sub_beq (by omega_arith) (by omega_arith), Option.map_some]
    congr 1
    by_cases hc : 4 * (j + 1) = 2 ^ p.hp
    · rw [decide_eq_true hc, decide_eq_false (by omega_arith)]; rfl
    · rw [decide_eq_false hc, decide_eq_true (by omega_arith)]; rfl

end Pieces

section Calls
variable {p : Params} {stack stkW : Nat} {t4name wn : String} {t4 : Prog isa}
  (hv : Verified X86.target (wotsC p t4name t4) (wots4Contract p stkW)) (hsp : NoSp (wotsC p t4name t4))
  (hsu : stackUse (wotsC p t4name t4) ≤ stkW) (hW : 32 + stkW ≤ stack)
include hv hsp hsu hW

/-- The call of `wotsLeaves4`. -/
theorem wcall_piece {j : Nat} (hj : 4 * j + 4 ≤ 2 ^ p.hp) :
    Piece (Ent p stack) (xmssContract p stack).pub (A1 p stack j) (LInv p stack j (j + 1))
      (Impl.MlKem.X86.callWith [.edx, .ecx, .eax] wn (wotsC p t4name t4)) := by
  refine Piece.callWith (k := wots4Contract p stkW) hv.1 hv.2.1 hsp (by simp) (by decide)
    (fun s₀ => rdC s₀ 3) (fun s₀ => wrC s₀ 0 (p.len * p.n)) (fun s₀ s he h => ?_)
    (fun s₀ s he h => wpre he hW hj h) (fun s₀ s₀' s s' he he' hp h h' => ?_)
    (fun s₀ s s' he h h₁ h₂ h₃ _ h₅ => wpost he hW hj h h₁ h₂ h₃ h₅)
  · rw [h.1.ctx.espNat he]; have := he.sp; simp only [List.length_cons, List.length_nil]; omega_arith
  · obtain ⟨hb, hs, h0⟩ := hp
    refine ⟨by simp only [rdC, hs], by simp only [wrC, scrA, sigA, hb, h0], by rw [h.1.ctx.sp, h'.1.ctx.sp, hs], ?_⟩
    obtain ⟨a0, a1, -⟩ := args3 he h.1.ctx (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n))
    obtain ⟨a0', a1', -⟩ := args3 he' h'.1.ctx (rdC s₀ 3) (wrC s₀ 0 (p.len * p.n))
    refine ⟨?_, ?_, by rw [a0, a0', h.2.1, h'.2.1], by rw [a1, a1', h.2.2.1, h'.2.2.1, h0]⟩
    · rw [State.withRegions_gpr, State.withRegions_gpr, callEntry_gpr' _ _ (by decide),
        callEntry_gpr' _ _ (by decide), h.1.ctx.bx, h'.1.ctx.bx, hb]
    · rw [State.withRegions_gpr, State.withRegions_gpr, callEntry_esp', callEntry_esp', h.1.ctx.sp,
        h'.1.ctx.sp, hs]

/-- A group of four leaves. -/
theorem body_piece {j : Nat} (hj : 4 * j + 4 ≤ 2 ^ p.hp) :
    Piece (Ent p stack) (xmssContract p stack).pub (LInv p stack j j)
      (fun s₀ s => LInv p stack (j + 1) (j + 1) s₀ s ∧ isa.eval .ne s = some (decide (j + 1 < 2 ^ p.hp / 4)))
      (Impl.SlhDsa.X86.Xmss.leafBody (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn t4) :=
  Piece.seq (args_piece j) (Piece.seq (wcall_piece hv hsp hsu hW hj)
    (pieceSse [.esp, .ebx, .esi] (fun _ _ he h => next_wp he hj h)
      (fun _ _ _ _ _ _ hp h h' => linv_agree hp h h') (next_taint p.hp)))

/-- The loop of the leaves. -/
theorem leaves_piece (hps : PS p) :
    Piece (Ent p stack) (xmssContract p stack).pub (LInv p stack 0 0)
      (LInv p stack (2 ^ p.hp / 4) (2 ^ p.hp / 4))
      (.loop (Impl.SlhDsa.X86.Xmss.leafBody (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn t4) .ne) := by
  have h4 := hps.pow4
  have h8 := hps.pow8
  exact Piece.loop (fun k => LInv p stack k k) (N := 2 ^ p.hp / 4) (by omega_arith) fun k hk =>
    body_piece hv hsp hsu hW (by omega_arith)

end Calls

end VG.Proof.SlhDsa.X86.XmssT
