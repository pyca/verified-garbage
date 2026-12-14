module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Contracts
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
public import VerifiedGarbage.Impl.SlhDsa.Arm.Tree
public import VerifiedGarbage.Proof.Framework.Arm.Steps
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: `levels`, its entry, prologue and alignment

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsBase.lean`, `TreeBase.lean`):
the facts of the entry state the proof uses (`Entry`), what holds at every
point of the code (`Base`: the registers that hold `scratch` and the nodes,
the caller's registers in frame 3, the parameters in frame 3, and the frame
of what the function may change), the prologue, and the alignment of the
three shifted values to the first height (`align`). On ARMv7 the nodes are
always at `scratch + oN`, the parameters `capBase`, `adrsBase`, `type`, `kp`
and `idx` are variables 0 to 4 of frame 3, and `⌊adrsBase / 2^(z+1)⌋` is
variable 5, which the code shifts at each height.

Also the generic facts the other modules share: two runs of code, each with
its invariants (`relSeq`), a block that the taint analysis proves constant
time (`taintR`), and the bytes of `scratch` and of the path.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm

/-! ## Sizes, and the layout as numbers -/

/-- What `levels` needs of the parameter set, the hypotheses of
`levels_verified` bundled for its proofs: `n` 16, 24 or 32, and a family of
tweakable hashes that `thash4` computes (`Wots4.Sz` gives both). -/
structure NFam (p : Params) : Prop where
  nv : p.n = 16 ∨ p.n = 24 ∨ p.n = 32
  fok : FamOk p

theorem NFam.n16 {p : Params} (h : NFam p) : 16 ≤ p.n := by rcases h.nv with e | e | e <;> rw [e] <;> decide
theorem NFam.n32 {p : Params} (h : NFam p) : p.n ≤ 32 := by rcases h.nv with e | e | e <;> rw [e] <;> decide
theorem NFam.n8 {p : Params} (h : NFam p) : p.n % 8 = 0 := by rcases h.nv with e | e | e <;> rw [e] <;> decide

theorem oSave3_eq (i : Nat) : Layout.oSave 3 i = 1216 + 4 * i := rfl
theorem oVar3_eq (i : Nat) : Layout.oVar 3 i = 1256 + 4 * i := rfl
theorem var_eq (i : Nat) : Tree.var i = 1256 + 4 * i := rfl
theorem oFrame3_eq : Layout.oFrame 3 = 1216 := rfl
theorem frameLen_eq : Layout.frameLen = 64 := rfl
theorem laneA_eq (k : Nat) : Layout.laneA k = 2752 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3264 + 2208 * k := rfl
theorem oN_eq : Layout.oN = 12096 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29760 := rfl

/-! ## Generic facts -/

theorem add0 (x : Addr) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem at0 (x : BitVec 32) : at' x 0 = State.addr x := BitVec.add_zero _

theorem bytesAt_length (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by
  simp [bytesAt]

theorem bytesAt_split (m : Mem) (S : BitVec 32) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, ofNat_add', Nat.add_assoc]

/-- Byte `i` of `bytesAt`. -/
theorem getD_bytesAt (m : Mem) (a : Addr) {L i : Nat} (hi : i < L) :
    (bytesAt m a L).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The `L` bytes at `a` are `l` if each is. -/
theorem bytesAt_eq {m : Mem} {a : Addr} {L : Nat} {l : List Byte} (hl : l.length = L)
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = l.getD i 0) : bytesAt m a L = l :=
  Proof.SlhDsa.ext_getD (by simp [bytesAt, hl]) fun i hi => by
    simp only [bytesAt, List.length_map, List.length_range] at hi
    rw [getD_bytesAt _ _ hi, h i hi]

theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

/-- A word a frame does not meet is unchanged. -/
theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (r := ⟨a, 4⟩) (Region.contains_self _ _) hd (by decide)

theorem shr1 {x : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 x >>> 1 = BitVec.ofNat 32 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega_using [hx])]

theorem div_pow_succ (x m : Nat) : x / 2 ^ m / 2 = x / 2 ^ (m + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- `x / 2^m`, shifted right by one. -/
theorem shr_div {x m : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 (x / 2 ^ m) >>> 1 = BitVec.ofNat 32 (x / 2 ^ (m + 1)) := by
  rw [shr1 (by have := Nat.div_le_self x (2 ^ m); omega_using [this, hx]), div_pow_succ]

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · rw [decide_eq_false e]
    refine beq_eq_false_iff_ne.mpr fun h => e ?_
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The Z flag of `x - y` for values below `2³²`. -/
theorem z_sub {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  rw [sub_beq_zero, ofNat_beq ha hb]

theorem ofNat_add32 (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem encodable_small {k : Nat} (hk : k < 4) : encodable (BitVec.ofNat 32 k) = true := by
  have : ∀ k < 4, encodable (BitVec.ofNat 32 k) = true := by decide
  exact this k hk

theorem encodable_n {p : Params} (h : NFam p) : encodable (BitVec.ofNat 32 p.n) = true := by
  rcases h.nv with e | e | e <;> rw [e] <;> decide

/-! ## Two runs, each with its own invariants -/

/-- `c₁` then `c₂`, from states each satisfying a predicate of its own. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- Code the taint analysis proves constant time from the registers `rs`. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) {hc : VG.Taint.Hint taint.T}
    (h : (taint.check (Taint.ofRegs rs) c hc).isSome = true) : RelCT isa P c fun _ _ => True :=
  RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-! ## The entry state -/

variable (p : Params)

/-- The parameters of frame 3, at the entry state. -/
abbrev capB (σ : State) (S : BitVec 32) : Nat := (varAt σ.mem S 3 0).toNat
abbrev baseA (σ : State) (S : BitVec 32) : Nat := (varAt σ.mem S 3 1).toNat
abbrev tyA (σ : State) (S : BitVec 32) : Nat := (varAt σ.mem S 3 2).toNat
abbrev kpA (σ : State) (S : BitVec 32) : Nat := (varAt σ.mem S 3 3).toNat
abbrev idxA (σ : State) (S : BitVec 32) : Nat := (varAt σ.mem S 3 4).toNat

/-- What the proof uses of the entry state `σ`: `scratch` `S`, the
authentication path `AU`, the number `c = 2^h` of nodes, the first height
`z₀`, and the parameters of frame 3. -/
structure Entry (σ : State) (S AU : BitVec 32) (c h z₀ : Nat) (pkSeed a16 : List Byte) : Prop where
  r0 : σ.gpr .r0 = S
  r1 : σ.gpr .r1 = BitVec.ofNat 32 c
  r2 : σ.gpr .r2 = BitVec.ofNat 32 z₀
  r3 : σ.gpr .r3 = AU
  reg : Regions σ S [] ⟨State.addr AU, h * p.n⟩
  env : Env p σ.mem S pkSeed a16
  h_pos : 1 ≤ h
  h_le : z₀ + h ≤ 14
  cnt : c = 2 ^ h
  cap : (c + 8) * p.n ≤ 32 * Layout.nodeSlots
  v0 : capB σ S < 2 ^ 24
  v1 : baseA σ S < 2 ^ 24
  v4 : idxA σ S < 2 ^ 31

/-- Frame 3: the saved registers and the variables. -/
abbrev frameR (S : BitVec 32) : Region := ⟨at' S 1216, 64⟩

/-- The saved registers and the variables 0 to 4, which `levels` keeps. -/
abbrev svR (S : BitVec 32) : Region := ⟨at' S 1216, 60⟩

/-- What `levels` may change: the contract's, and the path. -/
abbrev lch (S AU : BitVec 32) (c h : Nat) : List Region :=
  levelsChanges p S c ++ [⟨State.addr AU, h * p.n⟩]

variable {p} {σ : State} {S AU : BitVec 32} {c h z₀ : Nat} {pkSeed a16 : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S AU c h z₀ pkSeed a16) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r4 : s.gpr .r4 = S
  r5 : s.gpr .r5 = S + BitVec.ofNat 32 Layout.oN
  saved : ∀ i < 9, s.mem.readW (at' S (Layout.oSave 3 i)) 32 = σ.gpr (Tree.saved.getD i .r4)
  vars : ∀ i < 5, s.mem.readW (at' S (Layout.oVar 3 i)) 32 = σ.mem.readW (at' S (Layout.oVar 3 i)) 32
  frame : Frame (lch p S AU c h) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S AU c h z₀ pkSeed a16)
include hE

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 32 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw, hE.reg.wr_eq]; exact List.mem_cons_self ..

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  ⟨⟨State.addr S, 65536⟩, hE.scr_mem hw, Offset.contains_base _ h (by omega_using [h])⟩

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n :=
  inRegions_wr (hE.inScr hw h)

/-- The address of `S + o`, which does not wrap. -/
theorem addrS {o : Nat} (ho : o < 65536) : State.addr (S + BitVec.ofNat 32 o) = at' S o :=
  addr_add (by have := hE.scr_fit; omega_using [this, ho])

theorem toNatS {o : Nat} (ho : o < 65536) : (S + BitVec.ofNat 32 o).toNat = S.toNat + o := by
  have := hE.scr_fit
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 32 by omega_using [ho]),
    Nat.mod_eq_of_lt (by omega_using [this, ho])]

/-- A range of the path is writable. -/
theorem inAU {s : State} (hw : s.wr = σ.wr) {o n : Nat} (hl : o + n ≤ h * p.n) (hn : 0 < n) :
    InRegions s.wr (State.addr AU + BitVec.ofNat 64 o) n :=
  ⟨⟨State.addr AU, h * p.n⟩, by rw [hw, hE.reg.wr_eq]; simp, Offset.contains_base _ hl (by
    have hf := hE.reg.out_fit; simp only at hf; omega_using [hf, hl, hn])⟩

/-- A range of the path and one of `scratch` below `oSigTmp`. -/
theorem dAU {o l a m : Nat} (hl : o + l ≤ h * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨State.addr AU + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base _ hl)).sub_right (Offset.sub_base _ ha)

theorem c_le (hz : NFam p) : c ≤ 2 ^ 13 := by
  have := hE.cap; rw [nodeSlots_eq] at this
  have h16 : (c + 8) * 16 ≤ (c + 8) * p.n := Nat.mul_le_mul_left _ hz.n16
  have hc := hE.cnt
  omega_using [this, h16, hc]

theorem nodes_fit : Layout.oN + (c + 8) * p.n ≤ 28736 := by
  have := hE.cap; rw [nodeSlots_eq] at this; rw [oN_eq]; omega_using [this]

end Entry

/-- Two ranges of `scratch` that do not overlap. -/
theorem dscr {S : BitVec 32} {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint _ h (by omega_using [ha]) (by omega_using [hb])

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : BitVec 32} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dscr (Or.symm h) hb ha) (by omega_using [hb])

/-! ## `Base`, through writes -/

/-- The registers `Base` fixes. -/
abbrev LR : List Reg := [.r4, .r5]

theorem lr_mem {r : Reg} (h : r ∈ LR) : r = .r4 ∨ r = .r5 := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

theorem Base.regs {hE : Entry p σ S AU c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r4],
    by rw [hg _ (by simp), hb.r5], fun i hi => by rw [hm, hb.saved i hi], fun i hi => by rw [hm, hb.vars i hi],
    by rw [hm]; exact hb.frame⟩

/-- `Base` through a register write (the flags aside). -/
theorem Base.upd {hE : Entry p σ S AU c h z₀ pkSeed a16} {t t' : State} {d : Reg} {v : BitVec 32}
    (hb : Base hE t) (u : Upd t t' d v) (hd : d ≠ .r4 ∧ d ≠ .r5) : Base hE t' :=
  hb.regs u.mem u.rd u.wr u.sp fun r hr => u.other _ (by rcases lr_mem hr with rfl | rfl; exacts [hd.1.symm, hd.2.symm])

/-- `Base` through a change of memory in ranges of `lch` away from the saved
registers and the parameters. -/
theorem Base.ofFrameSv {hE : Entry p σ S AU c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ lch p S AU c h, Region.Sub r R)
    (hsv : ∀ r ∈ rs, Region.Disjoint (svR S) r) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.r4],
    by rw [hg _ (by simp), hb.r5],
    fun i hi => by
      rw [readW_frame hf (fun r hr => (hsv r hr).sub_left (by
          rw [oSave3_eq]; exact Offset.sub _ (by omega_using []) (by omega_using [hi]))), hb.saved i hi],
    fun i hi => by
      rw [readW_frame hf (fun r hr => (hsv r hr).sub_left (by
          rw [oVar3_eq]; exact Offset.sub _ (by omega_using []) (by omega_using [hi]))), hb.vars i hi],
    hb.frame.trans (hf.sub hs)⟩

theorem svR_sub (S : BitVec 32) : Region.Sub (svR S) (frameR S) := Region.sub_prefix (by decide)

/-- `Base` through a change of memory in ranges of `lch` away from frame 3. -/
theorem Base.ofFrame {hE : Entry p σ S AU c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ lch p S AU c h, Region.Sub r R)
    (hfr : ∀ r ∈ rs, Region.Disjoint (frameR S) r) : Base hE t' :=
  hb.ofFrameSv hrd hwr hsp hg hf hs fun r hr => (hfr r hr).sub_left (svR_sub S)

/-- Frame 3 is in what `levels` may change. -/
theorem frameR_mem (S AU : BitVec 32) (c h : Nat) : frameR S ∈ lch p S AU c h := by
  simp only [lch, levelsChanges, List.mem_append, List.mem_cons]
  exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))

/-- Variable 5 of frame 3, `⌊adrsBase / 2^(z+1)⌋`. -/
abbrev V5 (S : BitVec 32) (m : Mem) (x : Nat) : Prop := m.readW (at' S (Layout.oVar 3 5)) 32 = BitVec.ofNat 32 x

theorem V5.frame {S : BitVec 32} {m m' : Mem} {x : Nat} (h : V5 S m x) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint (frameR S) r) : V5 S m' x := by
  rw [V5, readW_frame hf (fun r hr => (hd r hr).sub_left (by
    rw [oVar3_eq]; exact Offset.sub _ (by omega_using []) (by omega_using [])))]
  exact h

/-- `Base` through a store of variable 5. -/
theorem Base.v5 {hE : Entry p σ S AU c h z₀ pkSeed a16} {t t' : State} (hb : Base hE t) {v : BitVec 32}
    (hm : t'.mem = t.mem.writeW (at' S (Layout.oVar 3 5)) v) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r) : Base hE t' :=
  hb.ofFrameSv hrd hwr hsp hg (by rw [hm]; exact frame_writeW32 _ _ _)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, frameR_mem S AU c h, by rw [oVar3_eq]; exact Offset.sub _ (by omega_using []) (by omega_using [])⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [oVar3_eq]; exact dscr (Or.inl (by omega_using [])) (by omega_using []) (by omega_using []))

/-! ## Loads and stores at `scratch` -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `ldr t, [r4, #off]`, `r4` holding `scratch`. -/
theorem wp_ldrS {t : Reg} {off : Nat} (h4 : s.gpr .r4 = S) (ho : off < 4096) (hfit : S.toNat + 65536 ≤ 2 ^ 32)
    (hin : InRegions (s.rd ++ s.wr) (at' S off) 4)
    (k : ∀ s', Upd s s' t (s.mem.readW (at' S off) 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldr t .r4 off :: is)) s Q := by
  subst h4; exact wp_ldr' ho (by omega_using [hfit, ho]) hin k

/-- `str t, [r4, #off]`, `r4` holding `scratch`. -/
theorem wp_strS {t : Reg} {off : Nat} (h4 : s.gpr .r4 = S) (ho : off < 4096) (hfit : S.toNat + 65536 ≤ 2 ^ 32)
    (hout : InRegions s.wr (at' S off) 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW (at' S off) (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.str t .r4 off :: is)) s Q := by
  subst h4; exact wp_str' ho (by omega_using [hfit, ho]) hout k

end

/-! ## The prologue -/

theorem varAt_ofNat (m : Mem) (S : BitVec 32) (f i : Nat) : m.readW (at' S (Layout.oVar f i)) 32 =
    BitVec.ofNat 32 (varAt m S f i).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- The shifted values at the `m`-th step of the alignment, and the other
registers of the prologue. -/
structure SH (hE : Entry p σ S AU c h z₀ pkSeed a16) (m : Nat) (t : State) : Prop where
  base : Base hE t
  r6 : t.gpr .r6 = AU
  r7 : t.gpr .r7 = BitVec.ofNat 32 z₀
  r8 : t.gpr .r8 = BitVec.ofNat 32 c
  r10 : t.gpr .r10 = BitVec.ofNat 32 (idxA σ S / 2 ^ m)
  r11 : t.gpr .r11 = BitVec.ofNat 32 (capB σ S / 2 ^ m)
  v5 : V5 S t.mem (baseA σ S / 2 ^ (m + 1))
  fr : Frame [frameR S] σ.mem t.mem

theorem pro_eq : Tree.pro = saveRegsAt 1216 .r0 Tree.saved ++
    ([.mov .r4 (.reg .r0)] : List Instr) ++ lea .r5 .r4 Layout.oN ++
    ([.mov .r8 (.reg .r1), .mov .r7 (.reg .r2), .mov .r6 (.reg .r3), .ldr .r10 .r4 1272, .ldr .r11 .r4 1256,
      .ldr .r0 .r4 1260, .mov .r0 (.shifted .r0 .lsr 1), .str .r0 .r4 1276] : List Instr) := rfl

theorem saved_getD {i : Nat} (hi : i < Tree.saved.length) : Tree.saved.getD i .r4 = Tree.saved[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem pro_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) : WP isa (.block Tree.pro) σ (SH hE 0) := by
  have hfit := hE.scr_fit
  rw [pro_eq, List.append_assoc, List.append_assoc]
  refine WP.block_append (WP.mono (saveRegsAt_ok (s := σ) (b := .r0) (o := 1216) (rs := Tree.saved)
    (by decide) (by rw [hE.r0]; show S.toNat + 1216 + 36 ≤ _; omega_using [hfit])
    (by rw [hE.r0]; exact hE.inScr rfl (by decide))) fun t sv => ?_)
  rw [hE.r0] at sv
  have hlen : Tree.saved.length = 9 := rfl

  rw [List.singleton_append]
  refine wp_movr fun t₁ u₁ => ?_
  have h4 : t₁.gpr .r4 = S := by rw [u₁.gpr, sv.gpr, hE.r0]
  refine lea_ok (.inl (by decide)) fun t₂ u₂ => ?_
  rw [h4] at u₂
  refine wp_movr fun t₃ u₃ => wp_movr fun t₄ u₄ => wp_movr fun t₅ u₅ => ?_
  have k5 : ∀ r, r ≠ .r5 → r ≠ .r8 → r ≠ .r7 → r ≠ .r6 → t₅.gpr r = t₁.gpr r := fun r a b c d => by
    rw [u₅.other _ d, u₄.other _ c, u₃.other _ b, u₂.other _ a]
  have h4' : t₅.gpr .r4 = S := by rw [k5 _ (by decide) (by decide) (by decide) (by decide), h4]
  have hm₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hrd₅ : t₅.rd = σ.rd := by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, sv.keep.rd]
  have hwr₅ : t₅.wr = σ.wr := by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, sv.keep.wr]
  have hvar : ∀ i, i < 6 → t.mem.readW (at' S (Layout.oVar 3 i)) 32 = σ.mem.readW (at' S (Layout.oVar 3 i)) 32 :=
    fun i hi => readW_frame sv.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [oVar3_eq]; exact dscr (Or.inr (by omega_using [hlen])) (by omega_using [hi]) (by omega_using [hlen])
  refine wp_ldrS h4' (by decide) hfit (by rw [hrd₅, hwr₅]; exact hE.inScr' rfl (by decide)) fun t₆ u₆ => ?_
  refine wp_ldrS (by rw [u₆.other _ (by decide), h4']) (by decide) hfit
    (by rw [u₆.rd, u₆.wr, hrd₅, hwr₅]; exact hE.inScr' rfl (by decide)) fun t₇ u₇ => ?_
  refine wp_ldrS (by rw [u₇.other _ (by decide), u₆.other _ (by decide), h4']) (by decide) hfit
    (by rw [u₇.rd, u₇.wr, u₆.rd, u₆.wr, hrd₅, hwr₅]; exact hE.inScr' rfl (by decide)) fun t₈ u₈ => ?_
  refine wp_mov (eval_lsr (by decide)) fun t₉ u₉ => ?_
  have h4₉ : t₉.gpr .r4 = S := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), h4']
  refine wp_strS h4₉ (by decide) hfit
    (by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, hwr₅]; exact hE.inScr rfl (by decide)) fun t₁₀ u₁₀ => WP.block_nil ?_
  have hm₉ : t₉.mem = t.mem := by rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, hm₅]
  have hb₁₀ : t₁₀.mem = t.mem.writeW (at' S 1276) (t₉.gpr .r0) := by rw [u₁₀.mem, hm₉]
  have k₁₀ : ∀ r, r ≠ .r0 → r ≠ .r10 → r ≠ .r11 → t₁₀.gpr r = t₅.gpr r := fun r a b c => by
    rw [u₁₀.gpr, u₉.other _ a, u₈.other _ a, u₇.other _ c, u₆.other _ b]
  have hw : (⟨at' S 1276, 4⟩ : Region).Disjoint ⟨at' S 1216, 60⟩ :=
    dscr (Or.inr (by omega_using [])) (by omega_using []) (by omega_using [])
  have hfr : Frame [frameR S] σ.mem (t.mem.writeW (at' S 1276) (t₉.gpr .r0)) :=
    (sv.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_using []) (by omega_using [hlen])⟩).trans
    ((frame_writeW32 _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_using []) (by omega_using [])⟩)
  have hsaved : ∀ i < 9, t₁₀.mem.readW (at' S (Layout.oSave 3 i)) 32 = σ.gpr (Tree.saved.getD i .r4) := by
    intro i hi
    rw [hb₁₀, Mem.readW_writeW_sep (Offset.sep _ (Or.inl (by rw [oSave3_eq]; omega_using [hi]))
      (by rw [oSave3_eq]; omega_using [hi]) (by omega_using [])) (by decide)]
    have := sv.words i (by rw [hlen]; exact hi)
    rw [ofNat_add', show 1216 + 4 * i = Layout.oSave 3 i from (oSave3_eq i).symm] at this
    rw [this, saved_getD (by rw [hlen]; exact hi)]
  refine ⟨⟨by rw [u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, hrd₅], by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, hwr₅],
      by rw [u₁₀.sp, u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, sv.keep.sp],
      by rw [k₁₀ _ (by decide) (by decide) (by decide), h4'],
      by rw [k₁₀ _ (by decide) (by decide) (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
        u₃.other _ (by decide), u₂.gpr],
      hsaved, fun i hi => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb₁₀, Mem.readW_writeW_sep (Offset.sep _ (Or.inl (by rw [oVar3_eq]; omega_using [hi]))
      (by rw [oVar3_eq]; omega_using [hi]) (by omega_using [])) (by decide), hvar i (by omega_using [hi])]
  · rw [hb₁₀]
    exact hfr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, frameR_mem S AU c h, fun _ h => h⟩
  · rw [k₁₀ _ (by decide) (by decide) (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), sv.gpr, hE.r3]
  · rw [k₁₀ _ (by decide) (by decide) (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), sv.gpr, hE.r2]
  · rw [k₁₀ _ (by decide) (by decide) (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr,
      u₂.other _ (by decide), u₁.other _ (by decide), sv.gpr, hE.r1]
  · rw [u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, hm₅,
      show (1272 : Nat) = Layout.oVar 3 4 from rfl, hvar 4 (by decide), varAt_ofNat, Nat.pow_zero, Nat.div_one]
  · rw [u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.mem, hm₅,
      show (1256 : Nat) = Layout.oVar 3 0 from rfl, hvar 0 (by decide), varAt_ofNat, Nat.pow_zero, Nat.div_one]
  · rw [V5, hb₁₀, show Layout.oVar 3 5 = 1276 from rfl, Mem.readW_writeW_self32, u₉.gpr, u₈.gpr, u₇.mem, u₆.mem, hm₅,
      show (1260 : Nat) = Layout.oVar 3 1 from rfl, hvar 1 (by decide), varAt_ofNat,
      shr1 (BitVec.isLt _), Nat.zero_add, Nat.pow_one]
  · rw [hb₁₀]; exact hfr

/-! ## The alignment to the first height -/

theorem align_eq : Tree.align = .seq (.block [.cmp .r7 (.imm 0)]) (.ite .eq (.block [])
    (.seq (.block [.mov .r0 (.reg .r7)]) (.loop (.block [.mov .r10 (.shifted .r10 .lsr 1), .mov .r11 (.shifted .r11 .lsr 1),
      .ldr .r1 .r4 1276, .mov .r1 (.shifted .r1 .lsr 1), .str .r1 .r4 1276, .subs .r0 .r0 (.imm 1)]) .ne))) := rfl

theorem z_sub0 {a : Nat} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a - 0 == 0) = decide (a = 0) :=
  z_sub (b := 0) ha (by decide)

theorem z_sub1 {a : Nat} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a - 1 == 0) = decide (a = 1) :=
  z_sub (b := 1) ha (by decide)

theorem ofNat_sub1 {a : Nat} (ha : 1 ≤ a) (ha' : a < 2 ^ 32) : BitVec.ofNat 32 a - 1 = BitVec.ofNat 32 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
  omega_using [ha, ha']

/-- One step of the alignment. -/
theorem alignStep_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) {m n : Nat} {u : State}
    (hu : SH hE m u) (h0 : u.gpr .r0 = BitVec.ofNat 32 n) (hn : 1 ≤ n) (hn' : n < 15) :
    WP isa (.block [.mov .r10 (.shifted .r10 .lsr 1), .mov .r11 (.shifted .r11 .lsr 1),
      .ldr .r1 .r4 1276, .mov .r1 (.shifted .r1 .lsr 1), .str .r1 .r4 1276, .subs .r0 .r0 (.imm 1)]) u
      fun u' => SH hE (m + 1) u' ∧ u'.gpr .r0 = BitVec.ofNat 32 (n - 1) ∧ u'.z = decide (n = 1) := by
  have hfit := hE.scr_fit
  have hidx : idxA σ S < 2 ^ 32 := by have := hE.v4; omega_using [this]
  have hcap : capB σ S < 2 ^ 32 := by have := hE.v0; omega_using [this]
  have hbase : baseA σ S < 2 ^ 32 := by have := hE.v1; omega_using [this]
  refine wp_mov (eval_lsr (by decide)) fun v₁ w₁ => wp_mov (eval_lsr (by decide)) fun v₂ w₂ => ?_
  have h4 : v₂.gpr .r4 = S := by rw [w₂.other _ (by decide), w₁.other _ (by decide), hu.base.r4]
  refine wp_ldrS h4 (by decide) hfit (by rw [w₂.rd, w₂.wr, w₁.rd, w₁.wr, hu.base.rd, hu.base.wr]; exact hE.inScr' rfl (by decide)) fun v₃ w₃ => wp_mov (eval_lsr (by decide)) fun v₄ w₄ => ?_
  refine wp_strS (by rw [w₄.other _ (by decide), w₃.other _ (by decide), h4]) (by decide) hfit
    (by rw [w₄.wr, w₃.wr, w₂.wr, w₁.wr, hu.base.wr]; exact hE.inScr rfl (by decide)) fun v₅ w₅ => ?_
  refine wp_subs (eval_imm (by decide)) fun v₆ w₆ => WP.block_nil ?_
  have hm₄ : v₄.mem = u.mem := by rw [w₄.mem, w₃.mem, w₂.mem, w₁.mem]
  have hb₄ : Base hE v₄ := ((((hu.base.upd w₁ ⟨by decide, by decide⟩).upd w₂ ⟨by decide, by decide⟩).upd w₃
    ⟨by decide, by decide⟩).upd w₄ ⟨by decide, by decide⟩)
  have hw₅ : v₅.mem = v₄.mem.writeW (at' S (Layout.oVar 3 5)) (v₄.gpr .r1) := w₅.mem
  have hb₅ : Base hE v₅ := hb₄.v5 hw₅ w₅.rd w₅.wr w₅.sp fun r _ => by rw [w₅.gpr]
  have hb₆ : Base hE v₆ := hb₅.regs w₆.fl.mem w₆.fl.rd w₆.fl.wr w₆.fl.sp fun r hr => w₆.other _ (by
    rcases lr_mem hr with rfl | rfl <;> decide)
  have g₆ : ∀ r, r ≠ .r0 → r ≠ .r1 → v₆.gpr r = v₂.gpr r := fun r a b => by
    rw [w₆.other _ a, w₅.gpr, w₄.other _ b, w₃.other _ b]
  have hv1 : v₄.gpr .r1 = BitVec.ofNat 32 (baseA σ S / 2 ^ (m + 1 + 1)) := by
    rw [w₄.gpr, w₃.gpr, w₂.mem, w₁.mem]
    have := hu.v5
    rw [V5] at this
    rw [show (1276 : Nat) = Layout.oVar 3 5 from rfl, this, shr_div hbase]
  refine ⟨⟨hb₆, by rw [g₆ _ (by decide) (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r6],
    by rw [g₆ _ (by decide) (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r7],
    by rw [g₆ _ (by decide) (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hu.r8],
    by rw [g₆ _ (by decide) (by decide), w₂.other _ (by decide), w₁.gpr, hu.r10, shr_div hidx],
    by rw [g₆ _ (by decide) (by decide), w₂.gpr, w₁.other _ (by decide), hu.r11, shr_div hcap],
    by rw [V5, w₆.fl.mem, hw₅, Mem.readW_writeW_self32, hv1], ?_⟩, ?_, ?_⟩
  · rw [w₆.fl.mem, hw₅, hm₄]
    exact hu.fr.trans ((frame_writeW32 _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, by rw [oVar3_eq]; exact Offset.sub _ (by omega_using []) (by omega_using [])⟩)
  · rw [w₆.gpr, w₅.gpr, w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide),
      w₁.other _ (by decide), h0, ofNat_sub1 hn (by omega_using [hn'])]
  · rw [w₆.fl.z, w₅.gpr, w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide),
      w₁.other _ (by decide), h0, z_sub1 (by omega_using [hn'])]

theorem align_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) {t : State} (ht : SH hE 0 t) :
    WP isa Tree.align t (SH hE z₀) := by
  have hz : z₀ < 15 := by have := hE.h_le; omega_using [this]
  rw [align_eq]
  refine WP.seq (wp_cmp (eval_imm (by decide)) fun t₀ g₀ f₀ => WP.block_nil ?_)
  have hb₀ : Base hE t₀ := ht.base.regs f₀.mem f₀.rd f₀.wr f₀.sp fun r _ => by rw [g₀]
  have ht₀ : SH hE 0 t₀ := ⟨hb₀, by rw [g₀, ht.r6], by rw [g₀, ht.r7], by rw [g₀, ht.r8], by rw [g₀, ht.r10],
    by rw [g₀, ht.r11], by rw [V5, f₀.mem]; exact ht.v5, by rw [f₀.mem]; exact ht.fr⟩
  have hz0 : t₀.z = decide (z₀ = 0) := by rw [f₀.z, ht.r7]; exact z_sub0 (by omega_using [hz])
  refine WP.ite (decide (z₀ = 0)) (by show some t₀.z = _; rw [hz0]) (fun e => ?_) (fun e => ?_)
  · have : z₀ = 0 := of_decide_eq_true e
    subst this; exact WP.block_nil ht₀
  · have hz0 : z₀ ≠ 0 := of_decide_eq_false e
    refine WP.seq (wp_movr fun t₁ u₁ => WP.block_nil ?_)
    have hs₁ : SH hE 0 t₁ := ⟨ht₀.base.upd u₁ ⟨by decide, by decide⟩, by rw [u₁.other _ (by decide), ht₀.r6],
      by rw [u₁.other _ (by decide), ht₀.r7], by rw [u₁.other _ (by decide), ht₀.r8],
      by rw [u₁.other _ (by decide), ht₀.r10], by rw [u₁.other _ (by decide), ht₀.r11],
      by rw [V5, u₁.mem]; exact ht₀.v5, by rw [u₁.mem]; exact ht₀.fr⟩
    refine WP.loop (M := isa) (Inv := fun n (u : State) => 1 ≤ n ∧ n ≤ z₀ ∧ SH hE (z₀ - n) u ∧
      u.gpr .r0 = BitVec.ofNat 32 n) (fun n u hI => ?_) z₀ t₁
      ⟨by omega_using [hz0], Nat.le_refl _, by rw [Nat.sub_self]; exact hs₁, by rw [u₁.gpr, ht₀.r7]⟩
    obtain ⟨h₁, h₂, hu, h0⟩ := hI
    refine WP.mono (alignStep_ok hE (m := z₀ - n) (n := n) hu h0 h₁ (by omega_using [h₂, hz])) fun u' ⟨hs, h0', hz'⟩ => ?_
    have hm : z₀ - n + 1 = z₀ - (n - 1) := by omega_using [h₁, h₂]
    rw [hm] at hs
    by_cases e1 : n = 1
    · subst e1
      exact Or.inl ⟨by show some (!u'.z) = _; rw [hz', decide_eq_true rfl]; rfl, by simpa using hs⟩
    · refine Or.inr ⟨by show some (!u'.z) = _; rw [hz', decide_eq_false e1]; rfl, n - 1, by omega_using [h₁],
        by omega_using [h₁, e1], by omega_using [h₂], hs, h0'⟩

end VG.Proof.SlhDsa.Arm.Levels
