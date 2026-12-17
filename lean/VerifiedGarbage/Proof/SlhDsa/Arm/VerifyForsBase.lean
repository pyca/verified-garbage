module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyBase
public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
import VerifiedGarbage.Proof.SlhDsa.ForsSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `forsPk`: the values, and the prologue

`forsPk(scratch = r0, sig = r1, kp = r2)` (`Impl/SlhDsa/Arm/Verify.lean`)
computes the FORS public key of the signature at `sig` one tree at a time.
Here: the values it computes, in terms of the entry state `σ` (the indices
`Ix`, the nodes of each tree's path `node`), what every state after its
prologue keeps (`FB`), and its prologue: the saves and the indices
(`entry_ok`), whose value is `base_2b(md, a, k)`'s (`index_val`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase

variable {p : Params}

/-! ## The values -/

/-- The FORS indices of the digest at `oDigest` (`base_2b(md, a, k)`). -/
def Ix (p : Params) (m : Mem) (S : BitVec 32) (i : Nat) : Nat := (base2b (mdAt p m S) p.a p.k).getD i 0

theorem ix_lt (p : Params) (m : Mem) (S : BitVec 32) (i : Nat) : Ix p m S i < 2 ^ p.a :=
  Proof.SlhDsa.base2b_getD_lt _ _ _ _

/-- The leaf number of tree `i`'s index. -/
def leafNum (p : Params) (I : Nat → Nat) (i : Nat) : Nat := i * 2 ^ p.a + I i

/-- Piece `j` of tree `i` of the signature at `r1`: its private key value
(`j = 0`), then its authentication path. -/
def sigAt (p : Params) (σ : State) (i j : Nat) : Addr := at' (σ.gpr .r1) ((i * (p.a + 1) + j) * p.n)

/-- Node `z` of tree `i`'s path, from its leaf: the root at `z = a`. -/
def node (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (i z : Nat) : List Byte :=
  path p pk a 3 (σ.gpr .r2).toNat (leafNum p I i) (bytesAt σ.mem (sigAt p σ i 1) (p.a * p.n)) z
    (F p pk (adrsOf a 3 (σ.gpr .r2).toNat 0 (leafNum p I i)) (bytesAt σ.mem (sigAt p σ i 0) p.n))

/-! ## Addresses -/

/-- Field `d` of lane 0 of `A`'s address, and its message. -/
abbrev fA (p : Params) (d : Nat) : Nat := Layout.laneA 0 + p.n + d
abbrev mA (p : Params) : Nat := Layout.laneA 0 + p.n + 32
/-- Where root `i` goes, in lane 0 of `B`. -/
abbrev rB (p : Params) (i : Nat) : Nat := Layout.laneB 0 + p.n + 32 + i * p.n

/-- Arithmetic on the layout's offsets. -/
macro "lay" : tactic => `(tactic| ((try simp only [fA, mA, rB, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
  Layout.strideA, Layout.strideB, Layout.oFidx, Layout.oMsg, Layout.oDigest, Layout.oSave, Layout.oFrame,
  Layout.oVars, Layout.frameLen, Layout.oN, Layout.workLen, workUsed, scratchLen]) <;> omega))

theorem adrsA_eq (d : Nat) : Impl.SlhDsa.Arm.Verify.adrsA p d = fA p d := rfl
theorem msgA_eq : Impl.SlhDsa.Arm.Verify.msgA p = mA p := rfl

/-- `[x + o]`, for `x + o` that does not wrap. -/
theorem at'_shift {x : BitVec 32} {o d : Nat} (h : x.toNat + o < 2 ^ 32) :
    at' (x + BitVec.ofNat 32 o) d = at' x (o + d) := by
  rw [show at' (x + BitVec.ofNat 32 o) d = State.addr (x + BitVec.ofNat 32 o) + BitVec.ofNat 64 d from rfl,
    addr_at' h, ofNat_add']

theorem toNat_add32 {x : BitVec 32} {o : Nat} (h : x.toNat + o < 2 ^ 32) :
    (x + BitVec.ofNat 32 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [h]), Nat.mod_eq_of_lt h]

/-! ## What every state after the prologue keeps -/

/-- The registers `forsPk` saves, in frame 2. -/
abbrev fsaved : List Reg := Impl.SlhDsa.Arm.Verify.fsaved

/-- What `forsPk`'s states keep, from the entry state `σ`, for `PK.seed`
`pk`, the tree's `a16` `a`, and the indices `I`. -/
structure FB (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (u : State) : Prop where
  r4 : u.gpr .r4 = σ.gpr .r0
  r5 : u.gpr .r5 = σ.gpr .r2
  r11 : u.gpr .r11 = σ.gpr .r11
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  env : Env p u.mem (σ.gpr .r0) pk a
  saved : ∀ i (h : i < fsaved.length),
    u.mem.readW (at' (σ.gpr .r0) (Layout.oSave 2 0) + BitVec.ofNat 64 (4 * i)) 32 = σ.gpr fsaved[i]
  fidx : ∀ i < p.k, u.mem.readW (at' (σ.gpr .r0) (Layout.oFidx + 4 * i)) 32 = BitVec.ofNat 32 (I i)
  frame : Frame (changes p (σ.gpr .r0)) σ.mem u.mem

/-- What the precondition gives, with the scratch at `S`. -/
structure Ctx (p : Params) (σ : State) : Prop where
  reg : Regions σ (σ.gpr .r0) [⟨State.addr (σ.gpr .r1), p.forsSigLen⟩] ⟨State.addr (σ.gpr .r0), 0⟩

theorem Ctx.fit {σ : State} (c : Ctx p σ) : (σ.gpr .r0).toNat + 65536 ≤ 2 ^ 32 := c.reg.scr_fit

theorem Ctx.scr {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ σ.wr := by
  rw [c.reg.wr_eq]; exact List.mem_cons_self

theorem Ctx.sig_fit {σ : State} (c : Ctx p σ) : (σ.gpr .r1).toNat + p.forsSigLen ≤ 2 ^ 32 := by
  have := c.reg.rd_fit _ List.mem_cons_self
  simp only at this
  rwa [addr_toNat] at this

theorem Ctx.sig_rd {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r1), p.forsSigLen⟩ : Region) ∈ σ.rd := by
  rw [c.reg.rd_eq]; exact List.mem_cons_self

/-- Every part of the changes is in `scratch`. -/
theorem changes_sub (hP : VP p) (S : BitVec 32) : ∀ r ∈ changes p S, Region.Sub r ⟨State.addr S, 65536⟩ := by
  have hn := hP.n32
  intro r hr
  rw [← at0]
  simp only [changes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl))
  · rw [← at0]; exact sub_scr S (Nat.le_refl _) (by simp only [workUsed]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · obtain ⟨k, hk, rfl | rfl⟩ := laneTails_mem hr
    · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oDigits]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oN, Layout.nodeSlots]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oMsg]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oFidx]; omega)

/-- The signature's bytes are outside the changes. -/
theorem sig_keep (hP : VP p) {σ : State} (c : Ctx p σ) {m : Mem} (hf : Frame (changes p (σ.gpr .r0)) σ.mem m)
    {x l : Nat} (h : x + l ≤ p.forsSigLen) :
    bytesAt m (at' (σ.gpr .r1) x) l = bytesAt σ.mem (at' (σ.gpr .r1) x) l := by
  have hd := c.reg.rd_scr _ List.mem_cons_self
  have hsl : p.forsSigLen ≤ 65536 := by
    have := hP.n32; have := hP.k; have := hP.a
    simp only [Params.forsSigLen]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show p.k ≤ 33 by omega) (show 1 + p.a ≤ 15 by omega))
      (show p.n ≤ 32 by omega)) (by decide)
  refine bytesAt_frame hf (fun r hr => ?_) (by omega)
  exact (hd.sub_left (Offset.sub_base _ h)).sub_right (changes_sub hP _ r hr)

theorem laneA_tail_mem (S : BitVec 32) {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩))

theorem laneB_tail_mem (S : BitVec 32) {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem work_mem (S : BitVec 32) : (⟨State.addr S, workUsed⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

/-- A region within `changes`, for the frames of the steps. -/
abbrev InCh (p : Params) (S : BitVec 32) (r : Region) : Prop := ∃ R ∈ changes p S, Region.Sub r R

theorem inCh_laneA0 (hP : VP p) (S : BitVec 32) {x l : Nat} (h₁ : Layout.laneA 0 + p.n + 16 ≤ x)
    (h₂ : x + l ≤ Layout.laneA 0 + Layout.strideA) : InCh p S ⟨at' S x, l⟩ := by
  have hn := hP.n32
  exact ⟨_, laneA_tail_mem S (k := 0) (by decide), sub_scr S h₁ (by
    simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₂ ⊢; omega)⟩

theorem inCh_laneB0 (hP : VP p) (S : BitVec 32) {x l : Nat} (h₁ : Layout.laneB 0 + p.n + 16 ≤ x)
    (h₂ : x + l ≤ Layout.laneB 0 + Layout.strideB) : InCh p S ⟨at' S x, l⟩ := by
  have hn := hP.n32
  exact ⟨_, laneB_tail_mem S (k := 0) (by decide), sub_scr S h₁ (by
    simp only [Layout.laneB, Layout.oB, Layout.strideB] at h₂ ⊢; omega)⟩

theorem inCh_tchA (hP : VP p) (S : BitVec 32) :
    ∀ r ∈ tch p.n S Layout.oA Layout.strideA, InCh p S r := by
  have hn := hP.n32
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · exact ⟨_, laneA_tail_mem S hk, sub_scr S (by
      simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega) (by
      simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)⟩
  · exact ⟨_, work_mem S, by rw [at0]; exact fun _ h => h⟩

theorem inCh_tchB (hP : VP p) (S : BitVec 32) :
    ∀ r ∈ tch p.n S Layout.oB Layout.strideB, InCh p S r := by
  have hn := hP.n32
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · exact ⟨_, laneB_tail_mem S hk, sub_scr S (by
      simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega) (by
      simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)⟩
  · exact ⟨_, work_mem S, by rw [at0]; exact fun _ h => h⟩

/-- A frame within the changes. -/
theorem frame_ch {S : BitVec 32} {rs : List Region} {m m' : Mem} (h : Frame rs m m') (hs : ∀ r ∈ rs, InCh p S r) :
    Frame (changes p S) m m' :=
  h.sub hs

/-! ## The index of a tree -/

theorem toNat_byte32 (x : BitVec 8) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega_using [this])]

/-- What `Fors.index` computes, from the three bytes: bits `q` to `q + a - 1`
of them, most significant first. -/
theorem index_val (x₀ x₁ x₂ : BitVec 8) {q a : Nat} (hq : q < 8) (ha : a ≤ 14) :
    (((x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8) ||| x₂.setWidth 32) <<< (8 + q)) >>> (32 - a) =
      BitVec.ofNat 32 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ (24 - q - a) % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have e₁ : (x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8).toNat = x₀.toNat * 65536 + x₁.toNat * 256 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_byte32, toNat_byte32,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega_using [h₀]),
      Nat.mod_eq_of_lt (by omega_using [h₁]), show x₀.toNat * 2 ^ 16 = (x₀.toNat * 2 ^ 16 / 2 ^ 16) <<< 16 by
        rw [Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos 16)],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega_using [h₁]), Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos 16)]
  have e₂ : ((x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8) ||| x₂.setWidth 32).toNat =
      x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [BitVec.toNat_or, e₁, toNat_byte32, show x₀.toNat * 65536 + x₁.toNat * 256 =
      (x₀.toNat * 256 + x₁.toNat) <<< 8 by rw [Nat.shiftLeft_eq]; omega_using [],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega_using [h₂]), Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  generalize hy : x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat = y at e₂
  have hy24 : y < 2 ^ 24 := by rw [← hy]; omega_using [h₀, h₁, h₂]
  have hlt : y / 2 ^ (24 - q - a) % 2 ^ a < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.pow_le_pow_right (by decide) (by omega_using [ha]))
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e₂, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    toNat32 hlt,
    show (2 : Nat) ^ 32 = 2 ^ (32 - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega_using [ha])],
    Nat.mod_mul_right_div_self,
    show (2 : Nat) ^ (32 - a) = 2 ^ (8 + q) * 2 ^ (24 - q - a) by rw [← Nat.pow_add]; congr 1; omega_using [hq, ha],
    Nat.mul_comm y, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- A byte of the digest, in `md` or one of the two after it. -/
theorem getD_bytesAt (m : Mem) (b : Addr) {L j : Nat} (h : j < L) :
    (bytesAt m b L).getD j 0 = m (b + BitVec.ofNat 64 j) := by
  simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some]

/-- Index `t` from the bytes of the digest in memory `m`, which hold `σ`'s. -/
theorem ix_eq (hP : VP p) {m : Mem} {S : BitVec 32} {t : Nat} (ht : t < p.k) {y₀ y₁ y₂ : BitVec 8}
    (e₀ : y₀ = m (at' S (Layout.oDigest + t * p.a / 8)))
    (e₁ : t * p.a / 8 + 1 < p.mdLen → y₁ = m (at' S (Layout.oDigest + (t * p.a / 8 + 1))))
    (e₂ : t * p.a / 8 + 2 < p.mdLen → y₂ = m (at' S (Layout.oDigest + (t * p.a / 8 + 2)))) :
    Ix p m S t = (y₀.toNat * 65536 + y₁.toNat * 256 + y₂.toNat) / 2 ^ (24 - t * p.a % 8 - p.a) % 2 ^ p.a := by
  have hl : (mdAt p m S).length = (p.k * p.a + 7) / 8 := by rw [mdAt, bytesAt_length, hP.md]
  have hb : t * p.a / 8 < p.mdLen := by
    rw [hP.md]; have := Nat.mul_le_mul_right p.a (show t + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
    have := hP.a1; omega
  have gd : ∀ j, j < p.mdLen → ((mdAt p m S).getD j 0).toNat = (m (at' S (Layout.oDigest + j))).toNat :=
    fun j hj => by rw [mdAt, getD_bytesAt _ _ hj, at'_add]
  refine X86_64.Fors.index_eq hl hP.a ht (by rw [e₀, gd _ hb])
    (fun h => by rw [e₁ (by rw [hl, ← hP.md] at h; exact h), gd _ (by rw [hl, ← hP.md] at h; exact h)])
    (fun h => by rw [e₂ (by rw [hl, ← hP.md] at h; exact h), gd _ (by rw [hl, ← hP.md] at h; exact h)])
    y₁.isLt y₂.isLt

/-! ## The trees' loop -/

/-- Before tree `t`: the trees below it computed, their roots in lane 0 of
`B`; `r7` the tree, `r6` its signature, `r10` `t·2^a`. -/
structure TI (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (t : Nat) (u : State) : Prop where
  fb : FB p σ pk a I u
  tk : t ≤ p.k
  r7 : u.gpr .r7 = BitVec.ofNat 32 t
  r6 : u.gpr .r6 = σ.gpr .r1 + BitVec.ofNat 32 (t * (p.a + 1) * p.n)
  r10 : u.gpr .r10 = BitVec.ofNat 32 (t * 2 ^ p.a)
  roots : ∀ i < t, bytesAt u.mem (at' (σ.gpr .r0) (rB p i)) p.n = node p σ pk a (I) i p.a

/-! ## The prologue -/

/-- After `j` indices, from the state `s₁` before them. -/
structure IP (p : Params) (σ s₁ : State) (j : Nat) (u : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → u.gpr r = s₁.gpr r
  keep : Keep s₁ u
  fidx : ∀ i < j, u.mem.readW (at' (σ.gpr .r0) (Layout.oFidx + 4 * i)) 32 =
    BitVec.ofNat 32 (Ix p σ.mem (σ.gpr .r0) i)
  frame : Frame [⟨at' (σ.gpr .r0) Layout.oFidx, 4 * j⟩] s₁.mem u.mem

/-- Index `t`. -/
theorem index_ok (hP : VP p) {σ s₁ : State} (c : Ctx p σ) (h4 : s₁.gpr .r4 = σ.gpr .r0) (hw : s₁.wr = σ.wr)
    (hdg : ∀ j < 64, s₁.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) = σ.mem (at' (σ.gpr .r0) (Layout.oDigest + j)))
    {t : Nat} (ht : t < p.k) (u : State) (hu : IP p σ s₁ t u) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.index p.a t)) u (IP p σ s₁ (t + 1)) := by
  have hfit := c.fit
  have ha := hP.a
  have ha1 := hP.a1
  have hk := hP.k
  have hta : t * p.a ≤ 33 * 14 := Nat.mul_le_mul (by omega) ha
  have hwr : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.keep.wr, hw]; exact c.scr
  have hr4 : u.gpr .r4 = σ.gpr .r0 := by rw [hu.gpr _ (by decide) (by decide), h4]
  have hm : ∀ j < 64, u.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) = σ.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) := fun j hj => by
    rw [← hdg j hj]
    have hd : Region.Disjoint ⟨at' (σ.gpr .r0) (Layout.oDigest + j), 1⟩ ⟨at' (σ.gpr .r0) Layout.oFidx, 4 * t⟩ :=
      disj_scr (σ.gpr .r0) (.inl (by simp only [Layout.oDigest, Layout.oFidx]; omega)) (by simp only [Layout.oDigest]; omega)
        (by simp only [Layout.oFidx]; omega)
    exact frame_byte hu.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hd
  simp only [Impl.SlhDsa.Arm.Fors.index]
  have hq : t * p.a % 8 < 8 := Nat.mod_lt _ (by decide)
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' hwr (by simp only [Layout.oDigest]; omega)) fun u₁ v₁ => ?_
  rw [← v₁.other _ (by decide)] at hr4
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' (by rw [v₁.wr]; exact hwr) (by simp only [Layout.oDigest]; omega)) fun u₂ v₂ => ?_
  rw [← v₂.other _ (by decide)] at hr4
  refine wp_mov (eval_lsl (by decide)) fun u₃ v₃ => ?_
  rw [← v₃.other _ (by decide)] at hr4
  refine wp_dp (op := .orr) (eval_lsl (by decide)) fun u₄ v₄ => ?_
  rw [← v₄.other _ (by decide)] at hr4
  refine wp_ldrb (by simp only [Layout.oDigest]; omega) (by rw [hr4]; exact addr_at' (by simp only [Layout.oDigest]; omega))
    (in_scr' (by rw [v₄.wr, v₃.wr, v₂.wr, v₁.wr]; exact hwr) (by simp only [Layout.oDigest]; omega)) fun u₅ v₅ => ?_
  rw [← v₅.other _ (by decide)] at hr4
  refine wp_dp (op := .orr) (eval_reg _ _) fun u₆ v₆ => ?_
  rw [← v₆.other _ (by decide)] at hr4
  refine wp_mov (eval_lsl (by omega)) fun u₇ v₇ => ?_
  rw [← v₇.other _ (by decide)] at hr4
  refine wp_mov (eval_lsr (by omega)) fun u₈ v₈ => ?_
  rw [← v₈.other _ (by decide)] at hr4
  have hw8 : InRegions u₈.wr (at' (u₈.gpr .r4) (Layout.oFidx + 4 * t)) 4 := by
    rw [hr4, v₈.wr, v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]
    exact in_scr hwr (by simp only [Layout.oFidx]; omega)
  refine wp_str' (by simp only [Layout.oFidx]; omega) (by rw [hr4]; simp only [Layout.oFidx]; omega) hw8
    fun u₉ v₉ => WP.block_nil ?_
  -- the value stored
  have e5 : u₅.gpr .r1 = (u.mem (at' (σ.gpr .r0) (Layout.oDigest + t * p.a / 8 + 2))).setWidth 32 := by
    rw [v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have e6 : u₆.gpr .r0 = ((u.mem (at' (σ.gpr .r0) (Layout.oDigest + t * p.a / 8))).setWidth 32 <<< 16 |||
      (u.mem (at' (σ.gpr .r0) (Layout.oDigest + t * p.a / 8 + 1))).setWidth 32 <<< 8) |||
      (u.mem (at' (σ.gpr .r0) (Layout.oDigest + t * p.a / 8 + 2))).setWidth 32 := by
    rw [v₆.gpr, e5, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₃.other _ (by decide), v₂.gpr, v₂.other _ (by decide),
      v₁.gpr, v₁.mem]
    rfl
  have hval : u₈.gpr .r0 = BitVec.ofNat 32 (Ix p σ.mem (σ.gpr .r0) t) := by
    rw [v₈.gpr, v₇.gpr, e6, index_val _ _ _ hq ha]
    refine congrArg (BitVec.ofNat 32) (ix_eq hP ht (hm _ (by omega)) (fun _ => ?_) (fun _ => ?_)).symm
    · rw [Nat.add_assoc]; exact hm _ (by omega)
    · rw [Nat.add_assoc]; exact hm _ (by omega)
  have hk8 : Keep u u₈ := (upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans ((upd_keep v₄).trans
    ((upd_keep v₅).trans ((upd_keep v₆).trans ((upd_keep v₇).trans (upd_keep v₈)))))))
  have hm8 : u₈.mem = u.mem := by rw [v₈.mem, v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have hfw : Frame [⟨at' (σ.gpr .r0) (Layout.oFidx + 4 * t), 4⟩] u.mem u₉.mem := by
    rw [v₉.mem, hr4, hm8]; exact frame_writeW32 _ _ _
  refine ⟨fun r h0 h1 => ?_, hu.keep.trans (hk8.trans (mupd_keep v₉)), fun i hi => ?_, ?_⟩
  · rw [v₉.gpr, v₈.other _ h0, v₇.other _ h0, v₆.other _ h0, v₅.other _ h1, v₄.other _ h0, v₃.other _ h0,
      v₂.other _ h1, v₁.other _ h0, hu.gpr r h0 h1]
  · by_cases hit : i = t
    · subst hit
      rw [v₉.mem, hr4, Mem.readW_writeW_self32, hval]
    · rw [readW_keep hfw fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact disj_scr _ (by omega) (by simp only [Layout.oFidx]; omega) (by simp only [Layout.oFidx]; omega)]
      exact hu.fidx i (by omega)
  · refine (hu.frame.sub fun r hr => ?_).trans (hfw.sub fun r hr => ?_) <;>
      rw [List.mem_singleton.mp hr] <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
    · exact sub_scr _ (Nat.le_refl _) (by omega)
    · exact sub_scr _ (by omega) (by omega)

/-- The prologue: the saves, the arguments to `r4`–`r6`, the indices, and
the first tree. -/
theorem entry_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (hE : Env p σ.mem (σ.gpr .r0) pk a) :
    WP isa (.block (Impl.SlhDsa.Arm.Verify.fpro ++ Impl.SlhDsa.Arm.Fors.indices p.a p.k ++
      ([.mov .r7 (.imm 0), .mov .r10 (.imm 0)] : List Instr))) σ (TI p σ pk a (Ix p σ.mem (σ.gpr .r0)) 0) := by
  have hfit := c.fit
  have hk := hP.k
  refine WP.block_append (WP.block_append ?_)
  unfold Impl.SlhDsa.Arm.Verify.fpro Impl.SlhDsa.Arm.saveRegs
  refine WP.block_append (WP.mono (saveRegsAt_ok (b := .r0) (o := Layout.oSave 2 0) (rs := fsaved) (by decide)
    (by rw [show fsaved.length = 8 from rfl]; simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]
        omega)
    (in_scr c.scr (by decide))) fun s₀ h₀ => ?_)
  refine wp_movr fun s₁ u₁ => wp_movr fun s₂ u₂ => wp_movr fun s₃ u₃ => WP.block_nil ?_
  have k3 : Keep σ s₃ := h₀.keep.trans ((upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃)))
  have m3 : s₃.mem = s₀.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have g3 : ∀ r, r ≠ .r4 → r ≠ .r6 → r ≠ .r5 → s₃.gpr r = σ.gpr r := fun r h4 h6 h5 => by
    rw [u₃.other _ h5, u₂.other _ h6, u₁.other _ h4, h₀.gpr]
  have r4 : s₃.gpr .r4 = σ.gpr .r0 := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h₀.gpr]
  have r5 : s₃.gpr .r5 = σ.gpr .r2 := by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h₀.gpr]
  have r6 : s₃.gpr .r6 = σ.gpr .r1 := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h₀.gpr]
  have hdg : ∀ j < 64, s₃.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) =
      σ.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) := fun j hj => by
    rw [m3]
    exact frame_byte h₀.frame fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr _ (.inr (by rw [show 4 * fsaved.length = 32 from rfl]; simp only [Layout.oSave, Layout.oFrame,
        Layout.oVars, Layout.frameLen, Layout.oDigest]; omega)) (by simp only [Layout.oDigest]; omega) (by decide)
  unfold Impl.SlhDsa.Arm.Fors.indices
  refine WP.mono (wp_range_flatMap (P := IP p σ s₃) p.k ⟨fun _ _ _ => rfl, Keep.refl _, fun _ h => absurd h
    (Nat.not_lt_zero _), Frame.refl _ _⟩ fun j hj u hu =>
      index_ok hP c r4 (k3.wr) hdg hj u hu) fun u hu => ?_
  refine wp_mov (eval_imm (by decide)) fun u₁ v₁ => wp_mov (eval_imm (by decide)) fun u₂ v₂ => WP.block_nil ?_
  have k2 : Keep σ u₂ := k3.trans (hu.keep.trans ((upd_keep v₁).trans (upd_keep v₂)))
  have m2 : u₂.mem = u.mem := by rw [v₂.mem, v₁.mem]
  have g2 : ∀ r, r ≠ .r7 → r ≠ .r10 → r ≠ .r0 → r ≠ .r1 → u₂.gpr r = s₃.gpr r := fun r h7 h10 h0 h1 => by
    rw [v₂.other _ h10, v₁.other _ h7, hu.gpr _ h0 h1]
  have f1 : Frame (changes p (σ.gpr .r0)) σ.mem s₀.mem := frame_ch h₀.frame fun r hr => by
    rw [List.mem_singleton.mp hr]
    refine ⟨⟨at' (σ.gpr .r0) Layout.oVars, 4 * Layout.frameLen⟩,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
    exact sub_scr _ (by decide) (by decide)
  have f2 : Frame (changes p (σ.gpr .r0)) s₃.mem u.mem := frame_ch hu.frame fun r hr => by
    rw [List.mem_singleton.mp hr]
    refine ⟨⟨at' (σ.gpr .r0) Layout.oFidx, 160⟩, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), ?_⟩
    exact sub_scr _ (Nat.le_refl _) (by omega)
  rw [m3] at f2
  have fr : Frame (changes p (σ.gpr .r0)) σ.mem u₂.mem := by rw [m2]; exact f1.trans f2
  have e7 : u₂.gpr .r7 = 0 := by rw [v₂.other _ (by decide), v₁.gpr]
  refine ⟨⟨by rw [g2 _ (by decide) (by decide) (by decide) (by decide), r4],
    by rw [g2 _ (by decide) (by decide) (by decide) (by decide), r5],
    by rw [g2 _ (by decide) (by decide) (by decide) (by decide), g3 _ (by decide) (by decide) (by decide)],
    k2.sp, k2.rd, k2.wr, env_changes hP hE fr, fun i hi => ?_, fun i hi => by rw [m2]; exact hu.fidx i hi, fr⟩,
    Nat.zero_le _, e7, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · have hi8 : i < 8 := hi
    have hd : ∀ r ∈ [(⟨at' (σ.gpr .r0) Layout.oFidx, 4 * p.k⟩ : Region)],
        Region.Disjoint ⟨at' (σ.gpr .r0) (Layout.oSave 2 0) + BitVec.ofNat 64 (4 * i), 4⟩ r := fun r hr => by
      have e1 : Layout.oSave 2 0 = 1152 := rfl
      have e2 : Layout.oFidx = 1728 := rfl
      rw [List.mem_singleton.mp hr, ← at'_add, e1, e2]
      exact disj_scr _ (.inl (by omega)) (by omega) (by omega)
    rw [m2, readW_keep hu.frame hd, m3]
    exact h₀.words i hi
  · rw [g2 _ (by decide) (by decide) (by decide) (by decide), r6, Nat.zero_mul, Nat.zero_mul, BitVec.add_zero]
  · rw [v₂.gpr, Nat.zero_mul]; rfl


/-! ## Steps that keep the invariants -/

/-- The part of `scratch` between `work` and the lanes: the frames, the keys,
the digest and the indices. -/
abbrev low (S : BitVec 32) : Region := ⟨at' S 1024, 1728⟩

theorem low_sub (S : BitVec 32) {x l : Nat} (h₁ : 1024 ≤ x) (h₂ : x + l ≤ 2752) : Region.Sub ⟨at' S x, l⟩ (low S) :=
  sub_scr S h₁ (by omega)

/-- A part of `scratch` from the lanes on, or in `work`, is outside `low`. -/
theorem low_disj (S : BitVec 32) {x l : Nat} (h : 2752 ≤ x ∨ x + l ≤ 1024) (hx : x + l ≤ 65536) :
    Region.Disjoint (low S) ⟨at' S x, l⟩ :=
  disj_scr S (by omega) (by omega) hx

theorem tch_low {n : Nat} (S : BitVec 32) {o st : Nat} (ho : 2752 ≤ o) (hol : o + 4 * st ≤ 65536)
    (hno : n + 32 + n ≤ st) : ∀ r ∈ tch n S o st, Region.Disjoint (low S) r := by
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · have hks : k * st + st ≤ 4 * st := by
      have := Nat.mul_le_mul_right st (show k + 1 ≤ 4 by omega); rw [Nat.succ_mul] at this; exact this
    exact low_disj S (.inl (by omega)) (by omega)
  · exact low_disj S (.inr (by simp only [workUsed]; omega)) (by simp only [workUsed]; omega)

theorem FB.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} (h : FB p σ pk a I u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4) (g5 : u'.gpr .r5 = u.gpr .r5) (g11 : u'.gpr .r11 = u.gpr .r11)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r) : FB p σ pk a I u' := by
  have hk := hP.k
  have fc := frame_ch hf hin
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g11, h.r11], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi8 : i < 8 := hi
    rw [readW_keep hf fun r hr => (hd r hr).sub_left (by
      rw [← at'_add]; exact low_sub _ (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars]; omega)
        (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]; omega))]
    exact h.saved i hi
  · rw [readW_keep hf fun r hr => (hd r hr).sub_left (low_sub _ (by simp only [Layout.oFidx]; omega)
      (by simp only [Layout.oFidx]; omega))]
    exact h.fidx i hi

/-- `FB` across a write of the public key's place, `oMsg`. -/
theorem FB.monoMsg (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} (h : FB p σ pk a I u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4)
    (g5 : u'.gpr .r5 = u.gpr .r5) (g11 : u'.gpr .r11 = u.gpr .r11)
    (hf : Frame [⟨at' (σ.gpr .r0) Layout.oMsg, p.n⟩] u.mem u'.mem) : FB p σ pk a I u' := by
  have hk := hP.k
  have hn := hP.n32
  have fc : Frame (changes p (σ.gpr .r0)) u.mem u'.mem := frame_ch hf fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨⟨at' (σ.gpr .r0) Layout.oMsg, 64⟩, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), sub_scr _ (Nat.le_refl _) (by omega)⟩
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g11, h.r11], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi8 : i < 8 := hi
    rw [readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr, ← at'_add]
      exact disj_scr _ (.inl (by lay)) (by lay) (by lay)]
    exact h.saved i hi
  · rw [readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr _ (.inr (by lay)) (by lay) (by lay)]
    exact h.fidx i hi

/-- The roots so far, in lane 0 of `B`. -/
abbrev rootsR (p : Params) (S : BitVec 32) : Region := ⟨at' S (rB p 0), p.k * p.n⟩

theorem TI.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} {t : Nat}
    (h : TI p σ pk a I t u) (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (g : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r10 ∨ r = .r11 → u'.gpr r = u.gpr r)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r)
    (hr : ∀ r ∈ W, Region.Disjoint (rootsR p (σ.gpr .r0)) r) : TI p σ pk a I t u' := by
  have hn := hP.n32
  have hk := hP.k
  refine ⟨h.fb.mono hP hsp hrd hwr (g _ (by simp)) (g _ (by simp)) (g _ (by simp)) hf hin hd, h.tk,
    by rw [g _ (by simp), h.r7], by rw [g _ (by simp), h.r6], by rw [g _ (by simp), h.r10], fun i hi => ?_⟩
  have hik : i < p.k := Nat.lt_of_lt_of_le hi h.tk
  have hsub : Region.Sub ⟨at' (σ.gpr .r0) (rB p i), p.n⟩ (rootsR p (σ.gpr .r0)) := by
    have : i * p.n + p.n ≤ p.k * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this; exact this
    exact sub_scr _ (by simp only [rB, Nat.zero_mul]; omega) (by simp only [rB, Nat.zero_mul]; omega)
  rw [bytesAt_keep hf (fun r hr' => (hr r hr').sub_left hsub) (by omega)]
  exact h.roots i hi

end VG.Proof.SlhDsa.Arm.VerifyFors
