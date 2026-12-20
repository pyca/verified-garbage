module

-- separate module: the leaves' loop, a stage of `xmssTree`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.XmssDigits
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsCT
public import VerifiedGarbage.Proof.SlhDsa.XmssSpec
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: `xmssTree`, its prologue and its leaves

As on AArch64 (`Proof/SlhDsa/AArch64/XmssLeaves.lean`): the facts of the
entry state the proof uses (`XE`), the prologue and the digits
(`entry_ok`), and the loop of the leaves (`leaves_ok`), four at a time by
`wotsLeaves4` (`Wots4.wots4call_ok`). Registers: `r4` = `scratch`, `r5` =
`idx`, `r6` = `sig`, `r7` the key pair of the next group; the caller's `r4`
to `r7` and `lr` in frame 1, its `r8` to `r11` kept by the callees.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Xmss

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf leaf_eq)

/-! ## The layout, as numbers -/

theorem oSave1_eq (i : Nat) : Layout.oSave 1 i = 1088 + 4 * i := rfl
theorem oVar3_eq (i : Nat) : Layout.oVar 3 i = 1256 + 4 * i := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 1344 := rfl
theorem oDigits_eq : Layout.oDigits = 1536 := rfl
theorem oMsg_eq : Layout.oMsg = 1664 := rfl
theorem oA_eq : Layout.oA = 2752 := rfl
theorem oN_eq : Layout.oN = 12096 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29760 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem laneA_eq (k : Nat) : Layout.laneA k = 2752 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3264 + 2208 * k := rfl

variable {p : Params}

theorem xmssSigLen_eq : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen, Nat.add_mul]

/-! ## The entry state -/

/-- The contract's frame: the parts of `scratch` the internal functions may
change, and the signature. -/
abbrev XC (p : Params) (S sig : BitVec 32) : List Region := changes p S ++ [⟨State.addr sig, p.xmssSigLen⟩]

/-- What the proof uses of the entry state `σ`. -/
structure XE (p : Params) (σ : State) (S sig : BitVec 32) (pk a : List Byte) : Prop where
  r0 : σ.gpr .r0 = S
  r2 : σ.gpr .r2 = sig
  reg : Regions σ S [] ⟨State.addr sig, p.xmssSigLen⟩
  env : Env p σ.mem S pk a
  idx : (σ.gpr .r1).toNat < 2 ^ 31

/-- The sizes the code is built for: `Wots4.Sz`, and `2 ≤ h′ ≤ 9`. -/
structure XSz (p : Params) : Prop where
  sz : Wots4.Sz p
  hp2 : 2 ≤ p.hp
  hp9 : p.hp ≤ 9

section
variable {σ : State} {S sig : BitVec 32} {pk a : List Byte}

theorem XE.fit (hX : XE p σ S sig pk a) : S.toNat + 65536 ≤ 2 ^ 32 := by
  have := hX.reg.scr_fit; simpa [scratchLen] using this

theorem XE.sig_fit (hX : XE p σ S sig pk a) : sig.toNat + p.xmssSigLen ≤ 2 ^ 32 := by
  have := hX.reg.out_fit; simp only at this; rwa [Wots4.addr_toNat] at this

theorem XE.scr (hX : XE p σ S sig pk a) {s : State} (hw : s.wr = σ.wr) : Scr s S :=
  ⟨hX.fit, by rw [hw, hX.reg.wr_eq]; exact List.mem_cons_self ..⟩

theorem XE.sig_mem (hX : XE p σ S sig pk a) {s : State} (hw : s.wr = σ.wr) :
    (⟨State.addr sig, p.xmssSigLen⟩ : Region) ∈ s.wr := by
  rw [hw, hX.reg.wr_eq]; simp

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem XE.dsig (hX : XE p σ S sig pk a) {o l b m : Nat} (hl : o + l ≤ p.xmssSigLen) (hb : b + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨State.addr sig + BitVec.ofNat 64 o, l⟩ ⟨at' S b, m⟩ :=
  (hX.reg.out_scr.sub_left (Offset.sub_base _ hl)).sub_right (Offset.sub_base _ hb)

theorem XE.dsig0 (hX : XE p σ S sig pk a) {l b m : Nat} (hl : l ≤ p.xmssSigLen) (hb : b + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨State.addr sig, l⟩ ⟨at' S b, m⟩ :=
  (hX.reg.out_scr.sub_left (Region.sub_prefix hl)).sub_right (Offset.sub_base _ hb)

end

/-- Two ranges of `scratch`. -/
theorem dS {S : BitVec 32} {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint _ h (by omega) (by omega)

/-- A range of `scratch` above `work`. -/
theorem dW {S : BitVec 32} {a n : Nat} (h : workUsed ≤ a) (ha : a + n ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨State.addr S, workUsed⟩ :=
  Offset.disjoint_base _ h (by omega)

theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (r := ⟨a, 4⟩) (Region.contains_self _ _) hd (by decide)

/-- `Env` through a frame of regions apart from the lanes' `PK.seed` and `a16`. -/
theorem env_frame (hn : p.n ≤ 32) {m m' : Mem} {S : BitVec 32} {pk a : List Byte} (hE : Env p m S pk a)
    {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ {o l : Nat}, Layout.oA ≤ o ∨ (Layout.oMid ≤ o ∧ o + l ≤ Layout.oMid + 32) → o + l ≤ Layout.oN →
      ∀ r ∈ rs, Region.Disjoint ⟨at' S o, l⟩ r) :
    Env p m' S pk a := by
  have k : ∀ o l, Layout.oA ≤ o → o + l ≤ Layout.oN → bytesAt m' (at' S o) l = bytesAt m (at' S o) l :=
    fun o l h₁ h₂ => bytesAt_frame hf (hd (.inl h₁) h₂) (by rw [oN_eq] at h₂; omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    mid_frame hE.mid hf (hd (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) (by rw [oN_eq]; decide))⟩
  · rw [k _ _ (by rw [laneA_eq, oA_eq]; omega) (by rw [laneA_eq, oN_eq]; omega)]; exact hE.seedA j hj
  · rw [k _ _ (by rw [laneB_eq, oA_eq]; omega) (by rw [laneB_eq, oN_eq]; omega)]; exact hE.seedB j hj
  · rw [k _ _ (by rw [laneA_eq, oA_eq]; omega) (by rw [laneA_eq, oN_eq]; omega)]; exact hE.adrsA j hj
  · rw [k _ _ (by rw [laneB_eq, oA_eq]; omega) (by rw [laneB_eq, oN_eq]; omega)]; exact hE.adrsB j hj

/-! ## The leaves -/

/-- The callee-saved registers `xmssTree` does not save, which its callees keep. -/
abbrev kept : List Reg := [.r8, .r9, .r10, .r11]

/-- The leaves' invariant after `j` groups of four, from the entry state `σ`. -/
structure LInv (p : Params) (σ : State) (S sig : BitVec 32) (pk a sk M : List Byte) (j : Nat) (u : State) : Prop where
  r4 : u.gpr .r4 = S
  r5 : u.gpr .r5 = σ.gpr .r1
  r6 : u.gpr .r6 = sig
  r7 : u.gpr .r7 = BitVec.ofNat 32 (4 * j)
  kept : ∀ r ∈ kept, u.gpr r = σ.gpr r
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  env : Env p u.mem S pk a
  skat : SkAt p u.mem S sk
  saved : ∀ i < 5, u.mem.readW (at' S (Layout.oSave 1 i)) 32 = σ.gpr (Impl.SlhDsa.Arm.Xmss.saved.getD i .r4)
  dig : ∀ i < p.len, digitAt u.mem S i = (wotsDigits p M).getD i 0
  nodes : ∀ k < 4 * j, bytesAt u.mem (at' S (Layout.oN + k * p.n)) p.n = leaf p sk pk a k
  wsig : (σ.gpr .r1).toNat < 4 * j →
    bytesAt u.mem (State.addr sig) (p.len * p.n) = wotsSign p M sk pk (wotsAdrs a (σ.gpr .r1).toNat)
  frame : Frame (XC p S sig) σ.mem u.mem

/-- The parts of `scratch` a call of `wotsLeaves4` on the key pairs from `kp` keeps. -/
theorem wc_disj (hz : Wots4.Sz p) {σ : State} {S sig : BitVec 32} {pk a : List Byte} (hX : XE p σ S sig pk a)
    {kp o l : Nat} (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots)
    (ho : (1088 ≤ o ∧ o + l ≤ Layout.oA) ∨ (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + kp * p.n)) :
    ∀ r ∈ wotsChanges p S kp ++ [⟨State.addr sig, p.len * p.n⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn32 := hz.n32
  rw [nodeSlots_eq, Nat.add_mul] at hkp
  rw [oA_eq, oN_eq] at ho
  have hX' : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  intro r hr
  simp only [wotsChanges, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl) | rfl)
  · exact dW (by simp only [workUsed]; omega) (by omega)
  · exact dS (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega) (by omega)
      (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
  · exact dS (by rw [laneA_eq]; simp only [Layout.strideA]; omega) (by omega)
      (by rw [laneA_eq]; simp only [Layout.strideA]; omega)
  · exact dS (by rw [laneB_eq]; simp only [Layout.strideB]; omega) (by omega)
      (by rw [laneB_eq]; simp only [Layout.strideB]; omega)
  · exact dS (by rw [oN_eq]; omega) (by omega) (by rw [oN_eq]; omega)
  · exact (hX.dsig0 hX' (by rw [oSigTmp_eq]; omega)).symm

/-- The regions a call of `wotsLeaves4` changes are among `xmssTree`'s. -/
theorem wc_sub {S sig : BitVec 32} {kp : Nat} (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots)
    (hX : p.len * p.n ≤ p.xmssSigLen) :
    ∀ r ∈ wotsChanges p S kp ++ [⟨State.addr sig, p.len * p.n⟩], ∃ R ∈ XC p S sig, Region.Sub r R := by
  intro r hr
  simp only [wotsChanges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((rfl | rfl) | hr) | rfl) | rfl)
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
      Offset.sub _ (by simp [Layout.oFrame]) (by simp [Layout.oFrame, Layout.oVars, Layout.frameLen])⟩
  · exact ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), fun _ h => h⟩
  · rw [nodeSlots_eq, Nat.add_mul] at hkp
    exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes],
      Offset.sub _ (by omega) (by rw [nodeSlots_eq]; omega)⟩
  · exact ⟨_, by simp, Region.sub_prefix hX⟩

theorem wotsSign_eq (M skSeed pkSeed a16 : List Byte) (idx : Nat) :
    wotsSign p M skSeed pkSeed (wotsAdrs a16 idx) =
      (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 idx i ((wotsDigits p M).getD i 0) := rfl

/-- The code of a pass of the leaves' loop. -/
abbrev leafCode (p : Params) (T : Thash4Impl p.family p.n) (t4name wn : String) : Prog isa :=
  Impl.SlhDsa.Arm.Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn T.code

/-- The regions of a call of `wotsLeaves4`. -/
abbrev wW (p : Params) (S sig : BitVec 32) : List Region := [⟨State.addr S, scratchLen⟩, ⟨State.addr sig, p.len * p.n⟩]

/-- The arguments of a call of `wotsLeaves4`, after the moves. -/
structure Call1 (p : Params) (σ : State) (S sig : BitVec 32) (j : Nat) (u v : State) : Prop where
  r0 : v.gpr .r0 = S
  r1 : v.gpr .r1 = BitVec.ofNat 32 (4 * j)
  r2 : v.gpr .r2 = σ.gpr .r1
  r3 : v.gpr .r3 = sig
  sp : v.sp = σ.sp
  other : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → v.gpr r = u.gpr r
  mem : v.mem = u.mem
  rd : v.rd = u.rd
  wr : v.wr = u.wr
  pre : (wots4Contract p).pre (v.callEntry.withRegions [] (wW p S sig))
  c₁ : Covers ([] ++ wW p S sig) (v.rd ++ v.wr)
  c₂ : Covers (wW p S sig) v.wr

/-- The moves before a call of `wotsLeaves4`. -/
theorem args_ok (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a)
    {j : Nat} (hj : 4 * (j + 1) ≤ 2 ^ p.hp) {u : State} (hI : LInv p σ S sig pk a sk M j u) :
    WP isa (.block [Impl.SlhDsa.Arm.mov .r0 .r4, Impl.SlhDsa.Arm.mov .r1 .r7, Impl.SlhDsa.Arm.mov .r2 .r5,
      Impl.SlhDsa.Arm.mov .r3 .r6]) u (Call1 p σ S sig j u) := by
  have hz := hs.sz
  have hn32 := hz.n32
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs.hp9
      _ = 512 := rfl
  have hX' : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  have hsf := hX.sig_fit
  simp only [Impl.SlhDsa.Arm.mov]
  refine wp_movr fun u₁ e₁ => wp_movr fun u₂ e₂ => wp_movr fun u₃ e₃ => wp_movr fun u₄ e₄ => WP.block_nil ?_
  have hm₄ : u₄.mem = u.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have a1 : u₄.gpr .r0 = S := by
    rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, hI.r4]
  have a2 : u₄.gpr .r1 = BitVec.ofNat 32 (4 * j) := by
    rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), hI.r7]
  have a3 : u₄.gpr .r2 = σ.gpr .r1 := by
    rw [e₄.other _ (by decide), e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide), hI.r5]
  have a4 : u₄.gpr .r3 = sig := by
    rw [e₄.gpr, e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide), hI.r6]
  have awr : u₄.wr = σ.wr := by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr, hI.wr]
  have ard : u₄.rd = σ.rd := by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd, hI.rd]
  have asp : u₄.sp = σ.sp := by rw [e₄.sp, e₃.sp, e₂.sp, e₁.sp, hI.sp]
  have h4j : (BitVec.ofNat 32 (4 * j)).toNat = 4 * j := by rw [BitVec.toNat_ofNat]; omega
  have g0 := Wots4.ce_gpr (s := u₄) [] (wW p S sig) (r := .r0) (by decide)
  have g1 := Wots4.ce_gpr (s := u₄) [] (wW p S sig) (r := .r1) (by decide)
  have g2 := Wots4.ce_gpr (s := u₄) [] (wW p S sig) (r := .r2) (by decide)
  have g3 := Wots4.ce_gpr (s := u₄) [] (wW p S sig) (r := .r3) (by decide)
  have hc : Covers (wW p S sig) u₄.wr := Covers.of_sub fun r hr => by
    simp only [wW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by rw [awr, hX.reg.wr_eq]; exact List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, hX.sig_mem awr, 0, by simp, by simpa using hX'⟩
  refine ⟨a1, a2, a3, a4, asp, fun r h0 h1 h2 h3 => by rw [e₄.other _ h3, e₃.other _ h2, e₂.other _ h1,
    e₁.other _ h0], hm₄, by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd], by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr],
    ⟨⟨rfl, by rw [g0, g3, a1, a4]; rfl, by rw [g0, a1]; exact hX.reg.scr_fit, by
        rw [g3, a4]; simp only; rw [Wots4.addr_toNat]; omega,
      by rw [g3, a4, g0, a1]; exact hX.reg.out_scr.sub_left (Region.sub_prefix hX'),
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
      ⟨pk, a, by rw [g0, a1, State.withRegions_mem, State.callEntry_mem, hm₄]; exact hI.env⟩,
      by rw [g1, a2, h4j]; omega,
      by rw [g1, a2, h4j, nodeSlots_eq]; have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega) hn32; omega,
      by rw [g2, a3]; exact hX.idx,
      fun i hi => by
        rw [g0, a1, State.withRegions_mem, State.callEntry_mem, hm₄, hI.dig i hi]
        have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) M i
        simp only [Params.w, hz.lgw] at this; exact this⟩,
    by rw [List.nil_append]; exact Covers.right hc, hc⟩

theorem ofNat_add32 (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add a b).symm

/-- The Z flag of `x - y` for values below `2³²`. -/
theorem z_sub {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 y == 0) = decide (x = y) := by
  rw [sub_beq_zero]
  by_cases e : x = y
  · subst e; simp
  · rw [decide_eq_false e]
    refine beq_eq_false_iff_ne.mpr fun h => e ?_
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- A group of four leaves, from the invariant after `j` groups. -/
theorem leaf_step (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name wn : String) {σ : State} {S sig : BitVec 32}
    {pk a sk M : List Byte} (hX : XE p σ S sig pk a) {j : Nat} (hj : 4 * (j + 1) ≤ 2 ^ p.hp) {u : State}
    (hI : LInv p σ S sig pk a sk M j u) :
    WP isa (leafCode p T t4name wn) u fun u' =>
      u'.z = decide (4 * (j + 1) = 2 ^ p.hp) ∧ LInv p σ S sig pk a sk M (j + 1) u' := by
  have hz := hs.sz
  have hn32 := hz.n32
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs.hp9
      _ = 512 := rfl
  have hX' : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  have hkp : (4 * j + 4) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [nodeSlots_eq]; have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega) hn32; omega
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  unfold leafCode Impl.SlhDsa.Arm.Xmss.leafBody
  refine WP.seq (WP.mono (args_ok hs hX hj hI) fun v c1 => ?_)
  refine WP.seq (Wots4.wots4call_ok hz T t4name wn c1.pre c1.c₁ c1.c₂ fun s' h₁ h₂ h₃ _ h₅ hpost => ?_)
  -- what the call did
  have h4j : (BitVec.ofNat 32 (4 * j)).toNat = 4 * j := by rw [BitVec.toNat_ofNat]; omega
  have e0 := Wots4.ce_gpr (s := v) [] (wW p S sig) (r := .r0) (by decide)
  have e1 := Wots4.ce_gpr (s := v) [] (wW p S sig) (r := .r1) (by decide)
  have e2 := Wots4.ce_gpr (s := v) [] (wW p S sig) (r := .r2) (by decide)
  have e3 := Wots4.ce_gpr (s := v) [] (wW p S sig) (r := .r3) (by decide)
  simp only [wots4Contract, e0, e1, e2, e3, c1.r0, c1.r1, c1.r2, c1.r3, h4j, State.withRegions_mem,
    State.callEntry_mem, c1.mem] at hpost
  obtain ⟨env₂, nodes₂, sigIn, sigOut, fr₂⟩ := hpost pk a sk hI.env hI.skat
  have hkeep : ∀ {o l : Nat}, ((1088 ≤ o ∧ o + l ≤ Layout.oA) ∨ (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + 4 * j * p.n)) →
      ∀ r ∈ wotsChanges p S (4 * j) ++ [⟨State.addr sig, p.len * p.n⟩], Region.Disjoint ⟨at' S o, l⟩ r :=
    fun ho => wc_disj hz hX hkp ho
  -- the tail: the next key pair, and the condition
  have hr7 : s'.gpr .r7 = BitVec.ofNat 32 (4 * j) := by
    rw [h₅ _ (by decide) (by decide), c1.other _ (by decide) (by decide) (by decide) (by decide), hI.r7]
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) fun t₁ f₁ => ?_
  rw [← List.append_nil (Impl.SlhDsa.Arm.subsI _ _ _ _)]
  refine subsI_ok (by decide : Reg.r7 ≠ .r1) fun t₂ f₂ => WP.block_nil ?_
  have h7 : t₂.gpr .r7 = BitVec.ofNat 32 (4 * (j + 1)) := by
    rw [f₂.other _ (by decide) (by decide), f₁.gpr, hr7, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
      ofNat_add32 (4 * j) 4, Nat.mul_succ]
  have hm₂ : t₂.mem = s'.mem := by rw [f₂.fl.mem, f₁.mem]
  have hcs : ∀ r ∈ preserved, r ≠ .lr → r ≠ .r7 → t₂.gpr r = u.gpr r := fun r hr hl h7' => by
    have h0 : r ≠ .r0 := by intro e; subst e; simp [preserved] at hr
    have h1 : r ≠ .r1 := by intro e; subst e; simp [preserved] at hr
    have h2 : r ≠ .r2 := by intro e; subst e; simp [preserved] at hr
    have h3 : r ≠ .r3 := by intro e; subst e; simp [preserved] at hr
    rw [f₂.other _ h0 h1, f₁.other _ h7', h₅ r hr hl, c1.other r h0 h1 h2 h3]
  have hkt : ∀ r ∈ kept, t₂.gpr r = σ.gpr r := fun r hr => by
    have hp : r ∈ preserved := by
      simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [preserved]
    have hl : r ≠ .lr := by intro e; subst e; simp [kept] at hr
    have h7' : r ≠ .r7 := by intro e; subst e; simp [kept] at hr
    rw [hcs r hp hl h7', hI.kept r hr]
  refine ⟨?_, by rw [hcs _ (by simp [preserved]) (by decide) (by decide), hI.r4],
    by rw [hcs _ (by simp [preserved]) (by decide) (by decide), hI.r5],
    by rw [hcs _ (by simp [preserved]) (by decide) (by decide), hI.r6], h7, hkt,
    by rw [f₂.fl.sp, f₁.sp, h₃, c1.sp], by rw [f₂.fl.rd, f₁.rd, h₁, c1.rd, hI.rd],
    by rw [f₂.fl.wr, f₁.wr, h₂, c1.wr, hI.wr], by rw [hm₂]; exact env₂, ?_, ?_,
    fun i hi => ?_, fun k hk => ?_, fun hk => ?_, ?_⟩
  · rw [f₂.fl.z, f₁.gpr, hr7, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_add32 (4 * j) 4,
      z_sub (by omega) (by omega), Nat.mul_succ]
  · have h0 := hI.skat
    unfold SkAt at h0 ⊢
    rw [← h0, hm₂, bytesAt_frame fr₂ (hkeep (.inl ⟨by rw [oSkSeed_eq]; omega,
      by rw [oSkSeed_eq, oA_eq]; omega⟩)) (by omega)]
  · intro i hi
    rw [hm₂, oSave1_eq, readW_frame fr₂ fun r hr => hkeep (o := 1088 + 4 * i) (l := 4)
      (.inl ⟨by omega, by rw [oA_eq]; omega⟩) r hr, ← oSave1_eq, hI.saved i hi]
  · simp only [digitAt]
    rw [hm₂, frame_byte fr₂ (hkeep (.inl ⟨by rw [oDigits_eq]; omega,
      by rw [oDigits_eq, oA_eq]; rw [hz.len] at hi; omega⟩))]
    exact hI.dig i hi
  · rw [hm₂]
    by_cases hk' : k < 4 * j
    · rw [bytesAt_frame fr₂ (hkeep (.inr ⟨by omega, by
        have := Nat.mul_le_mul_right p.n (show k + 1 ≤ 4 * j by omega); rw [Nat.add_mul, Nat.one_mul] at this
        omega⟩)) (by omega)]
      exact hI.nodes k hk'
    · obtain ⟨c, hc4, rfl⟩ : ∃ c, c < 4 ∧ k = 4 * j + c := ⟨k - 4 * j, by omega, by omega⟩
      rw [nodes₂ c hc4, leaf_eq]
  · rw [hm₂]
    by_cases hin : 4 * j ≤ (σ.gpr .r1).toNat ∧ (σ.gpr .r1).toNat < 4 * j + 4
    · rw [Wots4.sig_flat, wotsSign_eq]
      exact Proof.SlhDsa.flatMap_range_congr fun i hi => by rw [sigIn hin i hi, hI.dig i hi]
    · rw [sigOut hin]
      exact hI.wsig (by omega)
  · rw [hm₂]
    exact hI.frame.trans (fr₂.sub (wc_sub hkp hX'))

/-- The loop of a run (as `VerifyBase.wpLoop`). -/
theorem wpLoop {body : Prog isa} {c : Cond} {I : Nat → State → Prop} {Q : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (h : ∀ m s, I m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q s') ∧ (cont m = true → g m < m ∧ I (g m) s'))
    (n : Nat) {s : State} (hs : I n s) : WP isa (.loop body c) s Q :=
  WP.loop (M := isa) I (fun m s hI => WP.mono (h m s hI) fun s' ⟨he, hq, hi⟩ => by
    cases hc : cont m
    · exact .inl ⟨by rw [he, hc], hq hc⟩
    · exact .inr ⟨by rw [he, hc], g m, (hi hc).1, (hi hc).2⟩) n s hs

/-- The loop's invariant, `m` groups before the end. -/
def LI (p : Params) (σ : State) (S sig : BitVec 32) (pk a sk M : List Byte) (m : Nat) (s : State) : Prop :=
  ∃ j, m = 2 ^ (p.hp - 2) - j ∧ j < 2 ^ (p.hp - 2) ∧ LInv p σ S sig pk a sk M j s

theorem pow_hp (hhp : 2 ≤ p.hp) : 2 ^ p.hp = 4 * 2 ^ (p.hp - 2) := by
  rw [show p.hp = p.hp - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega

theorem eval_ne (s : State) : isa.eval .ne s = some (!s.z) := rfl

/-- A pass of the leaves' loop. -/
theorem leaves_step (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name wn : String) {σ : State}
    {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a) :
    ∀ m s, LI p σ S sig pk a sk M m s →
      WP isa (leafCode p T t4name wn) s fun s' =>
        isa.eval .ne s' = some (decide (m ≠ 1)) ∧
        (decide (m ≠ 1) = false → LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) s') ∧
        (decide (m ≠ 1) = true → m - 1 < m ∧ LI p σ S sig pk a sk M (m - 1) s') := by
  have h4 := pow_hp hs.hp2
  intro m s ⟨j, hm, hj, hI⟩
  refine WP.mono (leaf_step hs T t4name wn hX (by omega) hI) fun s' ⟨he, hI'⟩ =>
    ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [eval_ne, he, ← decide_not]; congr 1; subst hm; exact decide_eq_decide.mpr (by omega)
  · have : j + 1 = 2 ^ (p.hp - 2) := by simp only [decide_eq_false_iff_not, Decidable.not_not] at hc; omega
    rw [← this]; exact hI'
  · simp only [decide_eq_true_eq] at hc
    exact ⟨by omega, j + 1, by omega, by omega, hI'⟩

/-- The leaves' loop: `2^h′ / 4` groups of four. -/
theorem leaves_ok (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name wn : String) {σ : State}
    {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a)
    {u : State} (h0 : LInv p σ S sig pk a sk M 0 u) :
    WP isa (.loop (leafCode p T t4name wn) .ne) u (LInv p σ S sig pk a sk M (2 ^ (p.hp - 2))) :=
  wpLoop (fun m => decide (m ≠ 1)) (fun m => m - 1) (leaves_step hs T t4name wn hX)
    (2 ^ (p.hp - 2)) ⟨0, by omega, Nat.one_le_two_pow, h0⟩

/-! ## The prologue and the digits -/

/-- The first block of `xmssTree`. -/
abbrev entryCode (p : Params) : Prog isa :=
  .seq (.block Impl.SlhDsa.Arm.Xmss.pro)
    (.seq (Impl.SlhDsa.Arm.Xmss.digits ⟨p.n, p.len⟩) (.block ([.mov .r7 (.imm 0)] : List Instr)))

theorem saved_len : Impl.SlhDsa.Arm.Xmss.saved.length = 5 := rfl

/-- The prologue and the digits, from `xmssTree`'s precondition: the leaves'
invariant before the first group. -/
theorem entry_ok (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a : List Byte} (hX : XE p σ S sig pk a)
    {sk : List Byte} (hsk : SkAt p σ.mem S sk) :
    WP isa (entryCode p) σ
      (LInv p σ S sig pk a sk (bytesAt σ.mem (at' S Layout.oMsg) p.n) 0) := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hl := hz.len
  have hf := hX.fit
  rw [entryCode, Impl.SlhDsa.Arm.Xmss.pro]
  refine WP.seq ?_
  refine WP.block_append (WP.mono (saveRegsAt_ok (s := σ) (o := Layout.oSave 1 0) (b := .r0)
    (rs := Impl.SlhDsa.Arm.Xmss.saved) (by decide) (by rw [hX.r0, saved_len, oSave1_eq]; omega)
    (by rw [hX.r0]; exact (hX.scr rfl).inW (by rw [saved_len, oSave1_eq]; omega))) fun t ht => ?_)
  rw [hX.r0] at ht
  simp only [Impl.SlhDsa.Arm.mov]
  refine wp_movr fun t₁ u₁ => wp_movr fun t₂ u₂ => wp_movr fun t₃ u₃ => WP.block_nil ?_
  have k₃ : Keep σ t₃ := ((ht.keep.trans (upd_keep u₁)).trans (upd_keep u₂)).trans (upd_keep u₃)
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have h4 : t₃.gpr .r4 = S := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, ht.gpr, hX.r0]
  have hg₃ : ∀ r, r ≠ .r4 → r ≠ .r5 → r ≠ .r6 → t₃.gpr r = σ.gpr r := fun r h4 h5 h6 => by
    rw [u₃.other _ h6, u₂.other _ h5, u₁.other _ h4, ht.gpr]
  refine WP.seq (WP.mono (digits_ok hz.nv hl hz.lgw h4 (hX.scr k₃.wr)) fun t₄ ⟨hdig, hfd, hg₄, k₄⟩ => ?_)
  refine wp_movi (by decide) fun t₅ u₅ => WP.block_nil ?_
  rw [hm₃] at hdig hfd
  have hm₅ : t₅.mem = t₄.mem := u₅.mem
  have hfs : Frame [⟨at' S (Layout.oSave 1 0), 20⟩] σ.mem t.mem := by
    have := ht.frame; rwa [saved_len] at this
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 1088 ∨ 1108 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S (Layout.oSave 1 0), 20⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dS (by rw [oSave1_eq]; omega) h₂ (by rw [oSave1_eq]; omega)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oDigits ∨ Layout.oDigits + p.len ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oDigits, p.len⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dS h₁ h₂ (by rw [oDigits_eq, hl]; omega)
  have hM : bytesAt t.mem (at' S Layout.oMsg) p.n = bytesAt σ.mem (at' S Layout.oMsg) p.n :=
    bytesAt_frame hfs (hd₁ (by rw [oMsg_eq]; omega) (by rw [oMsg_eq]; omega)) (by omega)
  rw [hM] at hdig
  have hF : Frame ([(⟨at' S (Layout.oSave 1 0), 20⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩]) σ.mem t₅.mem := by
    rw [hm₅]
    exact (hfs.mono fun r hr => List.mem_append_left _ hr).trans (hfd.mono fun r hr => List.mem_append_right _ hr)
  have hkeep : ∀ {o l : Nat}, (1108 ≤ o ∧ o + l ≤ Layout.oDigits) ∨ (Layout.oDigits + p.len ≤ o ∧ o + l ≤ 65536) →
      ∀ r ∈ [(⟨at' S (Layout.oSave 1 0), 20⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩],
        Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l ho r hr
    rw [oDigits_eq] at ho
    rcases List.mem_append.mp hr with hr | hr
    · exact hd₁ (by omega) (by omega) r hr
    · exact hd₂ (by rw [oDigits_eq]; omega) (by omega) r hr
  have hsub : ∀ r ∈ [(⟨at' S (Layout.oSave 1 0), 20⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩],
      ∃ R ∈ XC p S sig, Region.Sub r R := by
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub _ (by rw [oSave1_eq]; simp [Layout.oVars]) (by rw [oSave1_eq]; simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oDigits, 128⟩, by simp [changes], Region.sub_prefix (by rw [hl]; omega)⟩
  have hg₅ : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .r7 → t₅.gpr r = t₃.gpr r :=
    fun r h0 h1 h2 h3 h12 h7 => by rw [u₅.other _ h7, hg₄ r h0 h1 h2 h3 h12]
  have k₅ : KeepM σ t₅ := ((KeepM.of k₃).trans k₄).trans (KeepM.of (upd_keep u₅))
  refine ⟨by rw [hg₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4],
    by rw [hg₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₃.other _ (by decide),
      u₂.gpr, u₁.other _ (by decide), ht.gpr],
    by rw [hg₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), ht.gpr, hX.r2],
    by rw [u₅.gpr]; rfl,
    fun r hr => ?_, k₅.sp, k₅.rd, k₅.wr,
    env_frame hn32 hX.env hF fun ho₁ ho₂ => fun r hr => by
      rw [oA_eq] at ho₁; simp only [Layout.oMid] at ho₁; rw [oN_eq] at ho₂
      rcases List.mem_append.mp hr with hr | hr
      · exact hd₁ (by omega) (by omega) r hr
      · exact hd₂ (by rw [oDigits_eq, hl]; omega) (by omega) r hr, ?_, fun i hi => ?_, fun i hi => by simp only [digitAt]; rw [hm₅]; exact hdig i hi,
    fun k hk => absurd hk (by omega), fun hk => absurd hk (by omega), hF.sub hsub⟩
  · simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hg₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hg₃ _ (by decide) (by decide) (by decide))
  · unfold SkAt at hsk ⊢
    rw [← hsk]
    exact bytesAt_frame hF (hkeep (.inl ⟨by rw [oSkSeed_eq]; omega, by rw [oSkSeed_eq, oDigits_eq]; omega⟩)) (by omega)
  · have hw := ht.words i (by rw [saved_len]; exact hi)
    rw [hm₅, readW_frame hfd fun r hr => hd₂ (by rw [oDigits_eq, oSave1_eq]; omega) (by rw [oSave1_eq]; omega) r hr,
      show Layout.oSave 1 i = Layout.oSave 1 0 + 4 * i by simp [oSave1_eq], at'_add, hw]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < Impl.SlhDsa.Arm.Xmss.saved.length by
      rw [saved_len]; exact hi), Option.getD_some]

end VG.Proof.SlhDsa.Arm.Xmss
