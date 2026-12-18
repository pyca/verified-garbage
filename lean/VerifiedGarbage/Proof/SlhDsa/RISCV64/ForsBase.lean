module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsMain
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fors
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `forsSign`, its entry and what holds throughout

The facts of `forsSign`'s entry state (`Entry`), the parameter sets
(`As`), what the prologue leaves (`Front`: frame 2's saves, the indices
`base_2b(md, a, k)` at `oFidx`, the counters), and what holds at every
later point (`Base`: the registers that hold `scratch` and `kp`, the
callee-saved registers `forsSign` never writes, and a frame, from the
state after the prologue, of the parts of `scratch` and of the signature
the rest may change, `allw`), so that `Env`, `SK.seed`, the digest, the
saves and the indices last (`Base.env`, `Base.skat`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-! ## The parameter sets -/

/-- The FORS parameters `a` and `k` of the parameter sets. -/
def As (p : Params) : Prop :=
  (p.a = 12 ∧ p.k = 14) ∨ (p.a = 6 ∧ p.k = 33) ∨ (p.a = 14 ∧ p.k = 17) ∨ (p.a = 8 ∧ p.k = 33) ∨
    (p.a = 14 ∧ p.k = 22) ∨ (p.a = 9 ∧ p.k = 35)

theorem As.facts {p : Params} (h : As p) :
    6 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧ p.k * p.a ≤ 315 ∧ p.k * 2 ^ p.a ≤ 2 ^ 19 := by
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := h <;> (rw [h₁, h₂]; decide)

/-! ## The layout, as numbers -/

theorem oSave2_eq (i : Nat) : Layout.oSave 2 i = 256 + 8 * i := rfl
theorem oFidx_eq : Layout.oFidx = 1536 := rfl
theorem oDigest_eq : Layout.oDigest = 768 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 640 := rfl
theorem oMsg_eq : Layout.oMsg = 960 := rfl
theorem oRoots_eq : Layout.oRoots = 28960 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29984 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem workUsed_eq : workUsed = 1392 := rfl

theorem s_le (a : Nat) : Fors.s a ≤ a := Nat.min_le_left _ _
theorem s_le9 (a : Nat) : Fors.s a ≤ 9 := Nat.min_le_right _ _
theorem s_ge {a : Nat} (h : 6 ≤ a) : 6 ≤ Fors.s a := Nat.le_min.mpr ⟨h, by decide⟩
theorem pow_s_le (a : Nat) : 2 ^ Fors.s a ≤ 512 := Nat.pow_le_pow_right (by decide) (s_le9 a)

/-! ## The entry state -/

variable (p : Params)

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- What the proof uses of the entry state `σ`: `scratch` `S`, the signature
`SIG`, the key pair `kp`, `PK.seed`, the tree's address `a16` and `SK.seed`. -/
structure Entry (σ : State) (S SIG : Addr) (kp : Nat) (pkSeed a16 skSeed : List Byte) : Prop where
  hz : Sz p
  as : As p
  a0 : σ.gpr .a0 = S
  a1 : σ.gpr .a1 = SIG
  a2 : σ.gpr .a2 = BitVec.ofNat 64 kp
  reg : Regions σ S [] ⟨SIG, p.forsSigLen⟩
  env : Env p σ.mem S pkSeed a16
  skat : SkAt p σ.mem S skSeed
  kp32 : kp < 2 ^ 32

/-- The callee-saved registers `forsSign` never writes. -/
abbrev KR : List Reg := [.s0, .s1, .s10, .s11]

/-- What the code after the prologue may change: `thash`'s work, frame 3,
the lanes `A` and lane 0 of `B` but their `PK.seed` and `a16`, the nodes,
the subtree roots, the message, the signature and the stack. -/
abbrev allw (S SIG sp : Addr) : List Region :=
  [⟨at' S Layout.oW, workUsed⟩, ⟨at' S 384, 128⟩] ++
    (List.range 4).map (fun k => (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region)) ++
    [⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩,
      ⟨at' S Layout.oRoots, 1024⟩, ⟨at' S Layout.oMsg, 64⟩, ⟨SIG, p.forsSigLen⟩, below sp t4Stack]

/-- The parts of `scratch` that the code after the prologue keeps: frame 2's
saves, `SK.seed`, the digest, the indices, what `Env` reads. -/
def KeepR (o l : Nat) : Prop :=
  (o + l ≤ 384 ∨ (512 ≤ o ∧ o + l ≤ 960)) ∨ (∃ k < 4, o = Layout.laneA k ∧ l = p.n + 16) ∨
    (1536 ≤ o ∧ o + l ≤ 2048) ∨ (3440 ≤ o ∧ o + l ≤ 3488) ∨ (∃ k < 4, o = Layout.laneB k ∧ l = p.n + 16)

variable {p}

theorem keepR_disj (hz : Sz p) {S SIG sp : Addr} (hout : Region.Disjoint ⟨SIG, p.forsSigLen⟩ ⟨S, Layout.oSigTmp⟩)
    (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat} (hk : KeepR p o l) :
    ∀ r ∈ allw p S SIG sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hz.n32
  have hn16 := hz.n16
  have hb : o + l ≤ 3488 ∨ (∃ k < 4, o = Layout.laneB k ∧ l = p.n + 16) := by
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | h
    · exact .inl (by omega_using [h])
    · exact .inl (by omega_using [h])
    · exact .inl (by rw [laneA_eq]; omega_using [hk, hn])
    · exact .inl (by omega_using [h])
    · exact .inl (by omega_using [h])
    · exact .inr h
  have hfit : o + l ≤ 12320 := by
    rcases hb with h | ⟨k, hk4, rfl, rfl⟩
    · omega_using [h]
    · rw [laneB_eq]; omega_using [hk4, hn]
  intro r hr
  simp only [allw, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | ⟨k', hk', rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · refine disj_scr S ?_ (by omega_using [hfit]) (by rw [oW_eq, workUsed_eq]; decide)
    rw [oW_eq, workUsed_eq]
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | ⟨k, hk, rfl, rfl⟩
    · exact .inl (by omega_using [h])
    · exact .inl (by omega_using [h])
    · exact .inl (by rw [laneA_eq]; omega_using [hk, hn])
    · exact .inl (by omega_using [h])
    · exact .inr (by omega_using [h])
    · exact .inr (by rw [laneB_eq]; omega_using [hk])
  · refine disj_scr S ?_ (by omega_using [hfit]) (by decide)
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | ⟨k, hk, rfl, rfl⟩
    · exact .inl (by omega_using [h])
    · exact .inr (by omega_using [h])
    · exact .inr (by rw [laneA_eq]; omega_using [hk, hn])
    · exact .inr (by omega_using [h])
    · exact .inr (by omega_using [h])
    · exact .inr (by rw [laneB_eq]; omega_using [hk])
  · refine disj_scr S ?_ (by omega_using [hfit]) (by rw [laneA_eq, Layout.strideA]; omega_using [hk', hn])
    rw [laneA_eq, Layout.strideA]
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | ⟨k, hk, rfl, rfl⟩
    · exact .inl (by omega_using [h])
    · exact .inl (by omega_using [h])
    · rw [laneA_eq]
      rcases Nat.lt_or_ge k k' with e | e
      · exact .inl (by omega_using [e, hn])
      · rcases Nat.lt_or_ge k' k with e' | e'
        · exact .inr (by omega_using [e', hn])
        · exact .inl (by omega_using [e, e'])
    · exact .inr (by omega_using [h, hk', hn])
    · exact .inr (by omega_using [h, hk', hn])
    · exact .inr (by rw [laneB_eq]; omega_using [hk', hn])
  · refine disj_scr S ?_ (by omega_using [hfit]) (by rw [laneB_eq, strideB_eq]; omega_using [hn])
    rw [laneB_eq, strideB_eq]
    rcases hb with h | ⟨k, hk, rfl, rfl⟩
    · exact .inl (by omega_using [h])
    · rw [laneB_eq]
      rcases Nat.eq_zero_or_pos k with e | e
      · subst e; exact .inl (by omega_using [])
      · exact .inr (by omega_using [e, hn])
  · exact disj_scr S (.inl (by rw [oN_eq]; omega_using [hfit])) (by omega_using [hfit])
      (by rw [oN_eq, show Layout.nodeSlots = 520 from rfl]; decide)
  · exact disj_scr S (.inl (by rw [oRoots_eq]; omega_using [hfit])) (by omega_using [hfit]) (by rw [oRoots_eq]; decide)
  · refine disj_scr S ?_ (by omega_using [hfit]) (by rw [oMsg_eq]; decide)
    rw [oMsg_eq]
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | ⟨k, hk, rfl, rfl⟩
    · exact .inl (by omega_using [h])
    · exact .inl (by omega_using [h])
    · exact .inr (by rw [laneA_eq]; omega_using [hk, hn])
    · exact .inr (by omega_using [h])
    · exact .inr (by omega_using [h])
    · exact .inr (by rw [laneB_eq]; omega_using [hk])
  · exact (hout.sub_right (Offset.sub_base S (by rw [oSigTmp_eq]; omega_using [hfit]))).symm
  · exact (hstk.sub_right (Offset.sub_base S (by omega_using [hfit]))).symm

/-- Every region of `allw` is one `forsContract` lets change, and the stack. -/
theorem allw_sub (hz : Sz p) (S SIG sp : Addr) :
    ∀ r ∈ allw p S SIG sp, ∃ R ∈ changes p S ++ [⟨SIG, p.forsSigLen⟩, below sp t4Stack], Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [allw, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | ⟨k, hk, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
      Offset.sub S (by decide) (by show 384 + 128 ≤ 0 + 4 * 128; decide)⟩
  · exact ⟨_, by
      simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact .inl (.inl (.inr ⟨k, hk, .inl rfl⟩)), fun _ h => h⟩
  · exact ⟨_, by
      simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact .inl (.inl (.inr ⟨0, by decide, .inr rfl⟩)), fun _ h => h⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩

theorem envR_keep {o l : Nat} (h : EnvRange p o l) : KeepR p o l := by
  rcases h with h | h | ⟨rfl, rfl⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl ⟨by rw [oW_eq, oMid_eq]; decide, by rw [oW_eq, oMid_eq]⟩)))

namespace Entry

variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
variable (hE : Entry p σ S SIG kp pkSeed a16 skSeed)
include hE

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw]; exact regions_scr hE.reg

theorem sig_mem {s : State} (hw : s.wr = σ.wr) : (⟨SIG, p.forsSigLen⟩ : Region) ∈ s.wr := by
  rw [hw]; exact regions_out hE.reg

theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  in_scr (hE.scr_mem hw) h

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n :=
  in_scr' (hE.scr_mem hw) h

theorem al {o : Nat} (ho : o < 65536) (h8 : o % 8 = 0) : (at' S o).toNat % 8 = 0 :=
  al_at hE.reg.scr_al (by have := hE.scr_fit; omega_using [this, ho]) h8

theorem al4 {o : Nat} (ho : o < 65536) (h4 : o % 4 = 0) : (at' S o).toNat % 4 = 0 :=
  al4_at hE.reg.scr_al (by have := hE.scr_fit; omega_using [this, ho]) h4

theorem stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := hE.reg.stk_scr

theorem sig_fit : SIG.toNat + p.forsSigLen ≤ 2 ^ 64 := hE.reg.out_fit

/-- A range of the signature is writable. -/
theorem inSig {s : State} (hw : s.wr = σ.wr) {o n : Nat} (hl : o + n ≤ p.forsSigLen) (hn : 0 < n) :
    InRegions s.wr (SIG + BitVec.ofNat 64 o) n :=
  ⟨_, hE.sig_mem hw, Offset.contains_base SIG hl (by have := hE.sig_fit; omega_using [this, hl, hn])⟩

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dSig {o l a m : Nat} (hl : o + l ≤ p.forsSigLen) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨SIG + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base SIG hl)).sub_right (Offset.sub_base S ha)

theorem keep {o l : Nat} (hk : KeepR p o l) : ∀ r ∈ allw p S SIG σ.sp, Region.Disjoint ⟨at' S o, l⟩ r :=
  keepR_disj hE.hz hE.reg.out_scr hE.stk hk

end Entry

/-! ## The prologue -/

/-- What the prologue leaves, from the entry state `σ`. -/
structure Front (p : Params) (σ : State) (S SIG : Addr) (kp : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  s2 : t.gpr .s2 = S
  s3 : t.gpr .s3 = BitVec.ofNat 64 kp
  s5 : t.gpr .s5 = 0
  s6 : t.gpr .s6 = SIG
  s9 : t.gpr .s9 = 0
  keep : ∀ r ∈ KR, t.gpr r = σ.gpr r
  saved : ∀ i (hi : i < Fors.saved.length), t.mem.readW (at' S (Layout.oSave 2 i)) 64 = σ.gpr Fors.saved[i]
  ix : ∀ i < p.k, t.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv σ.mem S p.a i)
  frame : Frame [⟨at' S 256, 72⟩, ⟨at' S Layout.oFidx, 8 * p.k⟩] σ.mem t.mem

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a ≤ 14) :
    ((((x₀.setWidth 64 <<< 16) ||| (x₁.setWidth 64 <<< 8)) ||| x₂.setWidth 64) >>> sh) &&&
        BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega_using []
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₀]
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₁]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega_using [h₀]),
    Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega_using [h₁]),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega_using [h₂]), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega_using [hm]), Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      omega_using [this, hm])]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}

/-- Index `t`: its value to `oFidx + 8t`; only `t0` and `t2` change. -/
theorem index_ok (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {t : Nat} (ht : t < p.k) {u : State}
    (h2 : u.gpr .s2 = S) (hw : u.wr = σ.wr) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Keep [.t0, .t2] u u' →
      u'.mem = u.mem.writeW (at' S (Layout.oFidx + 8 * t)) (BitVec.ofNat 64 (ixv u.mem S p.a t)) →
      WP isa (.block is) u' Q) :
    WP isa (.block (Fors.index p.a t ++ is)) u Q := by
  obtain ⟨-, ha14, -, hk35, hka, -⟩ := hE.as.facts
  have hta : t * p.a / 8 + 3 ≤ 64 := by
    have := Nat.mul_le_mul_right p.a (show t ≤ p.k by omega_using [ht]); omega_using [this, hka]
  have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
  have h2a : 2 ^ p.a - 1 < 2 ^ 31 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha14; omega_using [this]
  have hin : ∀ {v : State}, v.gpr .s2 = S → v.wr = σ.wr → ∀ e < 3,
      v.gpr .s2 + BitVec.ofNat 64 (Layout.oDigest + t * p.a / 8 + e) = at' S (Layout.oDigest + t * p.a / 8 + e) ∧
        InRegions (v.rd ++ v.wr) (at' S (Layout.oDigest + t * p.a / 8 + e)) 1 := fun g w e he =>
    ⟨by rw [g], hE.inScr' w (by rw [oDigest_eq]; omega_using [hta, he])⟩
  simp only [Fors.index, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨a₁, i₁⟩ := hin h2 hw 0 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₁ i₁ fun u₁ e₁ => wp_sll (by decide) fun u₂ e₂ => ?_
  obtain ⟨a₂, i₂⟩ := hin (v := u₂) (by rw [e₂.other _ (by decide), e₁.other _ (by decide), h2])
    (by rw [e₂.wr, e₁.wr, hw]) 1 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₂ i₂ fun u₃ e₃ => ?_
  refine wp_sll (by decide) fun u₄ e₄ => wp_or fun u₅ e₅ => ?_
  obtain ⟨a₃, i₃⟩ := hin (v := u₅) (by
      rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
        e₁.other _ (by decide), h2])
    (by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, hw]) 2 (by decide)
  refine wp_lbu (by rw [oDigest_eq]; omega_using [hta]) a₃ i₃ fun u₆ e₆ => ?_
  refine wp_or fun u₇ e₇ => wp_srl (by omega_using []) fun u₈ e₈ => movV_ok h2a fun u₉ o₉ e₉ => ?_
  refine wp_and fun u₁₀ e₁₀ => ?_
  have O : Only [.t0, .t2] u u₁₀ :=
    ((upd_only e₁).trans ((upd_only e₂).trans ((upd_only e₃).trans ((upd_only e₄).trans ((upd_only e₅).trans
      ((upd_only e₆).trans ((upd_only e₇).trans ((upd_only e₈).trans (o₉.trans (upd_only e₁₀)))))))))).mono
      (by decide)
  have hm : u₁₀.mem = u.mem := O.mem
  have hv : u₁₀.gpr .t0 = BitVec.ofNat 64 (ixv u.mem S p.a t) := by
    have m₅ : u₅.mem = u.mem := by rw [e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
    have m₂ : u₂.mem = u.mem := by rw [e₂.mem, e₁.mem]
    rw [e₁₀.gpr, e₉, o₉.get _ (by decide), e₈.gpr, e₇.gpr, e₆.gpr, e₆.other .t0 (by decide), e₅.gpr, e₄.gpr,
      e₄.other .t0 (by decide), e₃.gpr, e₃.other .t0 (by decide), e₂.gpr, e₁.gpr, m₅, m₂, Nat.add_zero,
      idx_val _ _ _ ha14]
  refine wp_sd (a := at' S (Layout.oFidx + 8 * t)) (by rw [oFidx_eq]; omega_using [ht, hk35])
    (by rw [O.get _ (by decide), h2]) (hE.al (by rw [oFidx_eq]; omega_using [ht, hk35])
      (by rw [oFidx_eq]; omega_using []))
    (hE.inScr (by rw [O.wr, hw]) (by rw [oFidx_eq]; omega_using [ht, hk35])) fun u' m' => ?_
  exact k u' ((O.keep.trans (mupd_keep m')).mono (by simp)) (by rw [m'.mem, hv, hm])

/-- `ixv` reads only the digest. -/
theorem ixv_frame {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m') (a t : Nat)
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S Layout.oDigest, 64⟩ r) (ht : t * a / 8 + 3 ≤ 64) :
    ixv m' S a t = ixv m S a t := by
  have e : ∀ e < 3, m' (at' S (Layout.oDigest + t * a / 8 + e)) = m (at' S (Layout.oDigest + t * a / 8 + e)) :=
    fun e he => by
      have := hf.bytes (R := ⟨at' S Layout.oDigest, 64⟩) hd (by show 64 ≤ 2 ^ 64; decide) (i := t * a / 8 + e)
        (by show _ < 64; omega_using [ht, he])
      rwa [at_add, ← Nat.add_assoc] at this
  simp only [ixv]
  have e₀ := e 0 (by decide)
  rw [Nat.add_zero] at e₀
  rw [e₀, e 1 (by decide), e 2 (by decide)]

theorem ixa {t : Nat} (hA : As p) (ht : t < p.k) : t * p.a / 8 + 3 ≤ 64 := by
  obtain ⟨-, -, -, -, hka, -⟩ := hA.facts
  have := Nat.mul_le_mul_right p.a (show t ≤ p.k by omega_using [ht]); omega_using [this, hka]

/-- The block of the indices: all `k`. -/
theorem indices_ok (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {u : State}
    (h2 : u.gpr .s2 = S) (hw : u.wr = σ.wr) {is : List Instr} {Q : State → Prop}
    (K : ∀ v, Keep [.t0, .t2] u v →
      (∀ i < p.k, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S p.a i)) →
      Frame [⟨at' S Layout.oFidx, 8 * p.k⟩] u.mem v.mem → WP isa (.block is) v Q) :
    WP isa (.block (Fors.indices p.a p.k ++ is)) u Q := by
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  refine WP.block_append (WP.mono (wp_range_flatMap p.k (P := fun c v => Keep [.t0, .t2] u v ∧
      (∀ i < c, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S p.a i)) ∧
      Frame [⟨at' S Layout.oFidx, 8 * c⟩] u.mem v.mem)
    ⟨Keep.refl _ _, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩ fun c hc v ⟨kv, iv, fv⟩ => ?_)
    fun v ⟨kv, iv, fv⟩ => K v kv iv fv)
  rw [← List.append_nil (Fors.index p.a c)]
  refine index_ok hE hc (by rw [kv.get _ (by decide), h2]) (by rw [kv.wr, hw]) fun v' kv' mv' => WP.block_nil ?_
  have hfv' : Frame [⟨at' S (Layout.oFidx + 8 * c), 8⟩] v.mem v'.mem := by
    rw [mv']; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hix : ixv v.mem S p.a c = ixv u.mem S p.a c :=
    ixv_frame fv p.a c (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inl (by rw [oDigest_eq, oFidx_eq]; decide)) (by rw [oDigest_eq]; decide)
        (by rw [oFidx_eq]; omega_using [hc, hk35])) (ixa hE.as hc)
  refine ⟨(kv.trans kv').mono (by simp), fun i hi => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [← iv i hi']
      exact readW_frame hfv' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (.inl (by omega_using [hi'])) (by rw [oFidx_eq]; omega_using [hi', hc, hk35])
          (by rw [oFidx_eq]; omega_using [hc, hk35])
    · rw [mv', Mem.readW_writeW_self64, hix]
  · refine (fv.sub fun r hr => ?_).trans (hfv'.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega_using []) (by omega_using [])⟩

theorem pro_eq : Fors.pro = saveRegsAt 256 .a0 Fors.saved ++
    ([.addi .s2 .a0 0, .addi .s6 .a1 0, .addi .s3 .a2 0] : List Instr) := rfl

/-- The prologue: frame 2's saves, the indices, the trees' counters. -/
theorem front_ok (hE : Entry p σ S SIG kp pkSeed a16 skSeed) :
    WP isa (.block (Fors.pro ++ Fors.indices p.a p.k ++ ([.li .s5 0, .li .s9 0] : List Instr))) σ (Front p σ S SIG kp) := by
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  rw [pro_eq, List.append_assoc, List.append_assoc]
  refine saveRegsAt_ok (by decide) (by rw [hE.a0]; exact hE.al (o := 256) (by decide) (by decide))
    (by rw [hE.a0]; exact hE.inScr (o := 256) rfl (by decide)) fun s₁ k₁ hs₁ hf₁ => ?_
  rw [hE.a0, show 8 * Fors.saved.length = 72 from rfl] at hf₁
  rw [hE.a0] at hs₁
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => ?_
  have O₄ : Only [.s2, .s6, .s3] s₁ s₄ := ((upd_only u₂).trans ((upd_only u₃).trans (upd_only u₄))).mono (by decide)
  have g₁ : ∀ r, s₁.gpr r = σ.gpr r := fun r => k₁.gpr r (by simp)
  have h2 : s₄.gpr .s2 = S := by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁, hE.a0]
  refine indices_ok hE h2 (by rw [O₄.wr, k₁.wr]) fun v kv iv fv => ?_
  refine wp_li (imm := 0) (by decide) fun v₁ w₁ => wp_li (imm := 0) (by decide) fun v₂ w₂ => WP.block_nil ?_
  have O : Only [.s5, .s9] v v₂ := ((upd_only w₁).trans (upd_only w₂)).mono (by decide)
  have K : Keep [.s2, .s6, .s3, .t0, .t2, .s5, .s9] s₁ v₂ := ((O₄.keep.trans kv).trans O.keep).mono (by decide)
  have hm₄ : s₄.mem = s₁.mem := O₄.mem
  have hfr : Frame [⟨at' S 256, 72⟩] σ.mem s₁.mem := hf₁
  have hix : ∀ i < p.k, ixv s₄.mem S p.a i = ixv σ.mem S p.a i := fun i hi => by
    rw [hm₄]
    exact ixv_frame hfr p.a i (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inr (by rw [oDigest_eq]; decide)) (by rw [oDigest_eq]; decide) (by decide)) (ixa hE.as hi)
  have gv : ∀ r, r ≠ .t0 → r ≠ .t2 → r ≠ .s5 → r ≠ .s9 → v₂.gpr r = s₄.gpr r := fun r a b c d => by
    rw [O.gpr r (by simp [c, d]), kv.gpr r (by simp [a, b])]
  refine ⟨by rw [O.rd, kv.rd, O₄.rd, k₁.rd], by rw [O.wr, kv.wr, O₄.wr, k₁.wr], by rw [O.sp, kv.sp, O₄.sp, k₁.sp],
    by rw [gv _ (by decide) (by decide) (by decide) (by decide), h2], ?_, by rw [w₂.other _ (by decide), w₁.gpr]; rfl, ?_, by rw [w₂.gpr]; rfl,
    fun r hr => by rw [K.gpr r (by revert hr; revert r; decide), g₁], fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [gv _ (by decide) (by decide) (by decide) (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁, hE.a2]
  · rw [gv _ (by decide) (by decide) (by decide) (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁, hE.a1]
  · have hi' : i < 9 := hi
    rw [O.mem, oSave2_eq, ← hs₁ i hi, ← hm₄]
    exact readW_frame fv fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inl (by rw [oFidx_eq]; omega_using [hi'])) (by omega_using [hi'])
        (by rw [oFidx_eq]; omega_using [hk35])
  · rw [O.mem, iv i hi, hix i hi]
  · rw [O.mem]
    exact (hfr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, fun _ h => h⟩).trans (by
      rw [← hm₄]
      exact fv.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩)

end

/-! ## What holds after the prologue -/

/-- The callee-saved registers `Base` fixes: `scratch`, `kp`, and `KR`. -/
abbrev LR : List Reg := [.s2, .s3, .s0, .s1, .s10, .s11]

/-- What holds at every point after the prologue, from the entry state `σ`
and the state `t₀` the prologue leaves. -/
structure Base {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
    (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  s2 : s.gpr .s2 = S
  s3 : s.gpr .s3 = BitVec.ofNat 64 kp
  keep : ∀ r ∈ KR, s.gpr r = σ.gpr r
  frame : Frame (allw p S SIG σ.sp) t₀.mem s.mem

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

theorem lr_kr {r : Reg} (h : r ∈ KR) : r ∈ LR := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem Base.of_front (hF : Front p σ S SIG kp t₀) : Base hE t₀ t₀ :=
  ⟨hF.rd, hF.wr, hF.sp, hF.s2, hF.s3, hF.keep, Frame.refl _ _⟩

/-- `Base` through a block that changes only registers apart from `LR`. -/
theorem Base.only {t t' : State} (hb : Base hE t₀ t) {rs : List Reg} (ho : Only rs t t') (hrs : ∀ r ∈ LR, r ∉ rs) :
    Base hE t₀ t' :=
  ⟨by rw [ho.rd, hb.rd], by rw [ho.wr, hb.wr], by rw [ho.sp, hb.sp], by rw [ho.gpr _ (hrs _ (by simp)), hb.s2],
    by rw [ho.gpr _ (hrs _ (by simp)), hb.s3], fun r hr => by rw [ho.gpr _ (hrs _ (lr_kr hr)), hb.keep r hr],
    by rw [ho.mem]; exact hb.frame⟩

/-- `Base` through a change of memory in the regions of `allw`. -/
theorem Base.ofFrame' {t t' : State} (hb : Base hE t₀ t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ LR, t'.gpr r = t.gpr r)
    {fs : List Region} (hf : Frame fs t.mem t'.mem) (hs : ∀ r ∈ fs, ∃ R ∈ allw p S SIG σ.sp, Region.Sub r R) :
    Base hE t₀ t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.s2],
    by rw [hg _ (by simp), hb.s3], fun r hr => by rw [hg _ (lr_kr hr), hb.keep r hr], hb.frame.trans (hf.sub hs)⟩

theorem Base.ofFrame {t t' : State} (hb : Base hE t₀ t) {rs : List Reg} (hk : Keep rs t t') (hrs : ∀ r ∈ LR, r ∉ rs)
    {fs : List Region} (hf : Frame fs t.mem t'.mem) (hs : ∀ r ∈ fs, ∃ R ∈ allw p S SIG σ.sp, Region.Sub r R) :
    Base hE t₀ t' :=
  hb.ofFrame' hk.rd hk.wr hk.sp (fun r hr => hk.gpr r (hrs r hr)) hf hs

/-- The bytes of a part of `scratch` the code keeps, from `t₀`. -/
theorem Base.bytes {t : State} (hb : Base hE t₀ t) {o l : Nat} (hk : KeepR p o l) :
    bytesAt t.mem (at' S o) l = bytesAt t₀.mem (at' S o) l := by
  have hl : l ≤ 12320 := by
    rcases hk with (h | h) | ⟨k, hk, rfl, rfl⟩ | h | h | ⟨k, hk, rfl, rfl⟩
    all_goals first | omega_using [h] | (have := hE.hz.n32; omega_using [this])
  exact bytesAt_frame hb.frame (hE.keep hk) (by omega_using [hl])

theorem Base.readW {t : State} (hb : Base hE t₀ t) {o : Nat} (hk : KeepR p o 8) :
    t.mem.readW (at' S o) 64 = t₀.mem.readW (at' S o) 64 :=
  readW_frame hb.frame (hE.keep hk)

/-- `Env` at the state after the prologue. -/
theorem Front.env (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (hF : Front p σ S SIG kp t₀) : Env p t₀.mem S pkSeed a16 := by
  have hn := hE.hz.n32
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  refine env_frame hn hE.env hF.frame fun {o l} he r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl
  · exact disj_scr S (.inr (by rw [laneA_eq]; omega_using [])) (by rw [laneA_eq]; omega_using [hk, hn]) (by decide)
  · exact disj_scr S (.inl (by rw [laneA_eq, oFidx_eq]; omega_using [hk, hn])) (by rw [laneA_eq]; omega_using [hk, hn])
      (by rw [oFidx_eq]; omega_using [hk35])
  · exact disj_scr S (.inr (by rw [laneB_eq]; omega_using [])) (by rw [laneB_eq]; omega_using [hk, hn]) (by decide)
  · exact disj_scr S (.inr (by rw [laneB_eq, oFidx_eq]; omega_using [hk35])) (by rw [laneB_eq]; omega_using [hk, hn])
      (by rw [oFidx_eq]; omega_using [hk35])
  · exact disj_scr S (.inr (by rw [oW_eq, oMid_eq]; decide)) (by rw [oW_eq, oMid_eq]; decide) (by decide)
  · exact disj_scr S (.inr (by rw [oW_eq, oMid_eq, oFidx_eq]; omega_using [hk35])) (by rw [oW_eq, oMid_eq]; decide)
      (by rw [oFidx_eq]; omega_using [hk35])

theorem Base.env (hF : Front p σ S SIG kp t₀) {t : State} (hb : Base hE t₀ t) : Env p t.mem S pkSeed a16 :=
  env_frame hE.hz.n32 (Front.env hE hF) hb.frame fun he => hE.keep (envR_keep he)

theorem Front.skat (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (hF : Front p σ S SIG kp t₀) : SkAt p t₀.mem S skSeed := by
  have hn := hE.hz.n32
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  unfold SkAt
  rw [← hE.skat]
  refine bytesAt_frame hF.frame (fun r hr => ?_) (by omega_using [hn])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact disj_scr S (.inr (by rw [oSkSeed_eq]; decide)) (by rw [oSkSeed_eq]; omega_using [hn]) (by decide)
  · exact disj_scr S (.inl (by rw [oSkSeed_eq, oFidx_eq]; omega_using [hn])) (by rw [oSkSeed_eq]; omega_using [hn])
      (by rw [oFidx_eq]; omega_using [hk35])

theorem Base.skat (hF : Front p σ S SIG kp t₀) {t : State} (hb : Base hE t₀ t) : SkAt p t.mem S skSeed := by
  have hn := hE.hz.n32
  unfold SkAt
  rw [hb.bytes (o := Layout.oSkSeed) (.inl (.inr ⟨by rw [oSkSeed_eq]; decide, by rw [oSkSeed_eq]; omega_using [hn]⟩))]
  exact Front.skat hE hF

theorem mdLen_le (hA : As p) : p.mdLen ≤ 40 := by
  obtain ⟨-, -, -, -, hka, -⟩ := hA.facts
  simp only [Params.mdLen]; omega_using [hka]

/-- The digest's 64 bytes. -/
theorem Base.dig (hF : Front p σ S SIG kp t₀) {t : State} (hb : Base hE t₀ t) :
    bytesAt t.mem (at' S Layout.oDigest) 64 = bytesAt σ.mem (at' S Layout.oDigest) 64 := by
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  rw [hb.bytes (o := Layout.oDigest) (.inl (.inr ⟨by rw [oDigest_eq]; decide, by rw [oDigest_eq]; decide⟩))]
  refine bytesAt_frame hF.frame (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact disj_scr S (.inr (by rw [oDigest_eq]; decide)) (by rw [oDigest_eq]; decide) (by decide)
  · exact disj_scr S (.inl (by rw [oDigest_eq, oFidx_eq]; decide)) (by rw [oDigest_eq]; decide)
      (by rw [oFidx_eq]; omega_using [hk35])

/-- Index `i` at `oFidx`. -/
theorem Base.ix (hF : Front p σ S SIG kp t₀) {t : State} (hb : Base hE t₀ t) {i : Nat} (hi : i < p.k) :
    t.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv σ.mem S p.a i) := by
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  rw [hb.readW (.inr (.inr (.inl ⟨by rw [oFidx_eq]; omega_using [], by rw [oFidx_eq]; omega_using [hi, hk35]⟩))),
    hF.ix i hi]

/-- Frame 2's saves. -/
theorem Base.saved (hF : Front p σ S SIG kp t₀) {t : State} (hb : Base hE t₀ t) (i : Nat)
    (hi : i < Fors.saved.length) : t.mem.readW (at' S (Layout.oSave 2 i)) 64 = σ.gpr Fors.saved[i] := by
  have hi' : i < 9 := hi
  rw [hb.readW (.inl (.inl (by rw [oSave2_eq]; omega_using [hi']))), hF.saved i hi]

end

/-! ## The call of `thash4` on the lanes `A`, messages of `2n + 32` bytes -/

/-- What a call of `thash4` on the lanes `A` changes, from a state whose
stack pointer is `sp`. -/
abbrev t4ch (p : Params) (S : Addr) (sp : Addr) : List Region :=
  (List.range 4).map (fun j => (⟨at' S (Layout.laneA j + p.n + 32), p.n⟩ : Region)) ++
    [⟨at' S Layout.oW, workUsed⟩, below sp t4Stack]

theorem thashArgsA_eq (L : Layout) : thashArgs L Layout.oA Layout.strideA (2 * L.n + 32) =
    lea .a0 .s2 1024 ++ (movV .a1 128 ++ (movV .a2 (2 * L.n + 32) ++
      ((.addi .a3 .a0 ((L.n + 32 : Nat) : Int) : Instr) :: lea .a4 .s2 2048))) := by
  simp only [thashArgs, Layout.msgOff, Layout.oA, Layout.strideA, Layout.oW, List.append_assoc, List.cons_append,
    List.nil_append]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- What the arguments of a call of `thash4` on `A` leave. -/
structure AArgs (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ u : State) : Prop where
  base : Base hE t₀ u
  a0 : u.gpr .a0 = at' S 1024
  a1 : u.gpr .a1 = BitVec.ofNat 64 128
  a2 : u.gpr .a2 = BitVec.ofNat 64 (2 * p.n + 32)
  a3 : u.gpr .a3 = at' S (1024 + p.n + 32)
  a4 : u.gpr .a4 = at' S Layout.oW

theorem aargs_ok {t : State} (hb : Base hE t₀ t) :
    WP isa (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (2 * p.n + 32))) t
      fun u => AArgs hE t₀ u ∧ Only [.a0, .a1, .a2, .a3, .a4] t u := by
  have hn := hE.hz.n32
  rw [thashArgsA_eq, ← List.append_nil (lea .a4 .s2 2048)]
  refine lea_ok (Or.inl (by decide)) (by decide) fun t₁ o₁ e₁ => movV_ok (by decide) fun t₂ o₂ e₂ =>
    movV_ok (by show 2 * p.n + 32 < 2 ^ 31; omega_using [hn]) fun t₃ o₃ e₃ =>
    wp_addi (by show p.n + 32 < 2048; omega_using [hn]) fun t₄ u₄ =>
    lea_ok (Or.inr (by decide)) (by decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  have O : Only [.a0, .a1, .a2, .a3, .a4] t t₅ :=
    (o₁.trans (o₂.trans (o₃.trans ((upd_only u₄).trans o₅)))).mono (by decide)
  have h0 : t₃.gpr .a0 = at' S 1024 := by rw [o₃.get _ (by decide), o₂.get _ (by decide), e₁, hb.s2]
  refine ⟨⟨hb.only O (by decide), ?_, ?_, ?_, ?_, ?_⟩, O⟩
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), h0]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), e₃]
  · rw [o₅.get _ (by decide), u₄.gpr, h0, at_add, Nat.add_assoc]
  · rw [e₅, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), o₁.get _ (by decide), hb.s2]; rfl

theorem aargs_pre (hF : Front p σ S SIG kp t₀) {u : State} (ha : AArgs hE t₀ u) :
    (thash4Contract (famOf p) 4 p.n).pre (u.callEntry.withRegions [] (Levels.t4wr S)) ∧
      Covers ([] ++ Levels.t4wr S) (u.rd ++ u.wr) ∧ Covers (Levels.t4wr S) u.wr := by
  have hn := hE.hz.n32
  have h8 := hE.hz.n8
  have hfit := hE.scr_fit
  have g0 : (u.callEntry.withRegions [] (Levels.t4wr S)).gpr .a0 = at' S 1024 := by
    rw [Levels.ce_gpr _ _ (by decide), ha.a0]
  have g1 : (u.callEntry.withRegions [] (Levels.t4wr S)).gpr .a1 = BitVec.ofNat 64 128 := by
    rw [Levels.ce_gpr _ _ (by decide), ha.a1]
  have g2 : (u.callEntry.withRegions [] (Levels.t4wr S)).gpr .a2 = BitVec.ofNat 64 (2 * p.n + 32) := by
    rw [Levels.ce_gpr _ _ (by decide), ha.a2]
  have g3 : (u.callEntry.withRegions [] (Levels.t4wr S)).gpr .a3 = at' S (1024 + p.n + 32) := by
    rw [Levels.ce_gpr _ _ (by decide), ha.a3]
  have g4 : (u.callEntry.withRegions [] (Levels.t4wr S)).gpr .a4 = at' S Layout.oW := by
    rw [Levels.ce_gpr _ _ (by decide), ha.a4]
  have h128 : (BitVec.ofNat 64 128).toNat = 128 := rfl
  have hlen : (BitVec.ofNat 64 (2 * p.n + 32)).toNat = 2 * p.n + 32 := by
    rw [BitVec.toNat_ofNat]; omega_using [hn]
  have henv := ha.base.env hF
  have hseed : bytesAt u.mem (at' S 1024) p.n = pkSeed := henv.seedA 0 (by decide)
  have hsp := ha.base.sp
  have hscr := hE.scr_mem ha.base.wr
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try simp only [g0, g1, g2, g3, g4, h128, hlen, State.withRegions_sp, State.callEntry_sp,
    State.withRegions_mem, State.callEntry_mem, State.withRegions_wr, hsp]
  · exact disj_scr S (Or.inl (by decide)) (by decide) (by decide)
  · rw [toNat_at (by omega_using [hfit])]; omega_using [hfit]
  · rw [toNat_at (by rw [oW_eq]; omega_using [hfit]), oW_eq]; simp only [workLen]; omega_using [hfit]
  · exact hE.al (by decide) (by decide)
  · exact hE.al (by decide) (by decide)
  · omega_using []
  · omega_using [h8]
  · omega_using [hn]
  · rw [at_add, Nat.add_assoc]
  · omega_using [hn]
  · exact hE.reg.sp_al
  · exact hE.reg.sp_le
  · exact hE.stk.sub_right (sub_scr S (by decide))
  · exact hE.stk.sub_right (sub_scr S (by decide))
  · exact (FamOk.of_fam7 hE.hz.fam).lenF
  · rw [hseed]; exact henv.ready
  · exact Covers.of_sub fun r hr => by
      simp only [Levels.t4wr, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_append_right _ hscr, 1024, rfl, by show (1024 + 4 * 128 : Nat) ≤ 65536; decide⟩
      · exact ⟨_, List.mem_append_right _ hscr, 2048, rfl, by show (2048 + workLen : Nat) ≤ 65536; decide⟩
  · exact Covers.of_sub fun r hr => by
      simp only [Levels.t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, hscr, 1024, rfl, by show (1024 + 4 * 128 : Nat) ≤ 65536; decide⟩
      · exact ⟨_, hscr, 2048, rfl, by show (2048 + workLen : Nat) ≤ 65536; decide⟩

/-- What a call of `thash4` on `A` changes is in `allw`. -/
theorem t4ch_ok (hz : Sz p) (S SIG sp : Addr) : ∀ r ∈ t4ch p S sp, ∃ R ∈ allw p S SIG sp, Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact ⟨_, by simp only [allw, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨j, hj, rfl⟩),
      Offset.sub S (by omega_using []) (by rw [Layout.strideA]; omega_using [hn])⟩
  · exact ⟨_, by simp [allw], fun _ h => h⟩
  · exact ⟨_, by simp [allw], fun _ h => h⟩

theorem lr_pres : ∀ r ∈ LR, r ∈ preserved := by decide

/-- A call of `thash4` (any code `t4` meeting its contract with at most
`t4Stack` bytes of stack) on the lanes `A`, messages of `2n + 32` bytes. -/
theorem acall_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {t : State} (hb : Base hE t₀ t) {Q : State → Prop}
    (k : ∀ t', Base hE t₀ t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
        (famOf p).th pkSeed (bytesAt t.mem (at' S (Layout.laneA j)) (2 * p.n + 32)) p.n) →
      Frame (t4ch p S σ.sp) t.mem t'.mem → Q t') :
    WP isa (thashCall ⟨p.n, p.len⟩ name t4 Layout.oA Layout.strideA (2 * p.n + 32)) t Q := by
  have hn := hE.hz.n32
  refine WP.seq (WP.mono (aargs_ok hb) fun u ⟨ha, O⟩ => ?_)
  obtain ⟨hpre, hc, hw⟩ := aargs_pre hF ha
  refine WP.callAny hv.1 hpre hc hw (fun t' hrd hwr hsp _ hpres hpost => ?_)
    (by have : t4Stack = 608 := rfl; omega_using [hd, this])
  obtain ⟨hout, hfr⟩ := hpost
  have hm : u.mem = t.mem := O.mem
  have hseed : bytesAt t.mem (at' S 1024) p.n = pkSeed := by rw [← hm]; exact (ha.base.env hF).seedA 0 (by decide)
  have h128 : (BitVec.ofNat 64 128).toNat = 128 := rfl
  have hlen : (BitVec.ofNat 64 (2 * p.n + 32)).toNat = 2 * p.n + 32 := by
    rw [BitVec.toNat_ofNat]; omega_using [hn]
  have hl : ∀ j, 1024 + p.n + 32 + j * 128 = Layout.laneA j + p.n + 32 := fun j => by
    rw [laneA_eq]; omega_using []
  have hl' : ∀ j, 1024 + j * 128 = Layout.laneA j := fun j => by rw [laneA_eq]; omega_using []
  simp only [outAt, msg, key, thash4Changes, Levels.ce_gpr _ _ (show Reg.a0 ∉ linkRegs by decide),
    Levels.ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), Levels.ce_gpr _ _ (show Reg.a2 ∉ linkRegs by decide),
    Levels.ce_gpr _ _ (show Reg.a3 ∉ linkRegs by decide), Levels.ce_gpr _ _ (show Reg.a4 ∉ linkRegs by decide),
    ha.a0, ha.a1, ha.a2, ha.a3, ha.a4, h128, hlen, State.withRegions_mem, State.callEntry_mem,
    State.withRegions_sp, State.callEntry_sp, at_add, hl, hl', hseed, hm] at hout hfr
  have hfr' : Frame (t4ch p S σ.sp) t.mem t'.mem := by rw [ha.base.sp] at hfr; exact hfr
  exact k t' (ha.base.ofFrame' hrd hwr hsp (fun r hr => hpres r (lr_pres r hr)) (by rw [hm]; exact hfr')
      (t4ch_ok hE.hz S SIG σ.sp))
    (fun r hr => by rw [hpres r hr, O.gpr r (by revert hr; revert r; decide)]) hout hfr'

end

/-! ## A lane of the leaves -/

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, height `z`, index `x`, message `M` of `n` bytes. -/
structure LaneF (p : Params) (m : Mem) (S : Addr) (k ty κ z x : Nat) (M : List Byte) : Prop where
  f16 : Levels.la p m S k 16 4 = toByte ty 4
  f20 : Levels.la p m S k 20 4 = toByte κ 4
  f24 : Levels.la p m S k 24 4 = toByte z 4
  f28 : Levels.la p m S k 28 4 = toByte x 4
  msg : Levels.la p m S k 32 p.n = M

/-- The message of lane `k` of `A` to `thash4`. -/
theorem laneF_msg {m : Mem} {S : Addr} {pkSeed a16 : List Byte} (henv : Env p m S pkSeed a16) {k ty κ z x : Nat}
    {M : List Byte} (hk : k < 4) (hl : LaneF p m S k ty κ z x M) :
    bytesAt m (at' S (Layout.laneA k)) (2 * p.n + 32) = pkSeed ++ VG.Proof.SlhDsa.fld a16 ty κ z x ++ M := by
  rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], Levels.lane_msg, henv.seedA k hk, henv.adrsA k hk]
  obtain ⟨f16, f20, f24, f28, fm⟩ := hl
  simp only [Levels.la] at f16 f20 f24 f28 fm
  rw [f16, f20, f24, f28, fm]
  simp only [VG.Proof.SlhDsa.fld, List.append_assoc]

/-- A range of lane `k`'s fields and message is in `allw`. -/
theorem lane_allw (hz : Sz p) (S SIG sp : Addr) {k o l : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) :
    ∃ R ∈ allw p S SIG sp, Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ R := by
  have hn := hz.n32
  exact ⟨_, by simp only [allw, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨k, hk, rfl⟩),
    Offset.sub S (by omega_using [h₁]) (by rw [Layout.strideA]; omega_using [hn, h₂])⟩

theorem lR_allw (hz : Sz p) (S SIG sp : Addr) {k : Nat} (hk : k < 4) :
    ∃ R ∈ allw p S SIG sp, Region.Sub (Levels.lR p S k) R :=
  lane_allw hz S SIG sp hk (by decide) (by omega_using [])

theorem leafAdrs_eq (L : Layout) (ty k : Nat) : Fors.leafAdrs L ty k =
    setField .s2 (Layout.laneA k + L.n + 16) ty ++ setFieldR .s2 (Layout.laneA k + L.n + 20) .s3 ++
      setField .s2 (Layout.laneA k + L.n + 24) 0 ++ ([.addi .t3 .t2 k] : List Instr) ++
      setFieldR .s2 (Layout.laneA k + L.n + 28) .t3 := rfl

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- A field of lane `k` set from a register other than `t0`, with `Base`. -/
theorem fieldR_ok {t : State} (hb : Base hE t₀ t)
    {k o : Nat} (hk : k < 4) (ho : 16 ≤ o ∧ o ≤ 28) {r : Reg} (hr0 : r ≠ .t0)
    {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base hE t₀ t' → Keep [.t0] t t' →
      Levels.la p t'.mem S k o 4 = toByte (t.gpr r).toNat 4 →
      Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR .s2 (Layout.laneA k + p.n + o) r ++ is)) t Q := by
  have hn := hE.hz.n32
  have hlt : Layout.laneA k + p.n + o + 4 ≤ 2048 := by rw [laneA_eq]; omega_using [hk, hn, ho]
  refine setFieldR_ok (by decide) hr0 hlt (by rw [hb.s2]; exact hE.inScr hb.wr (by omega_using [hlt])) fun t' f => ?_
  rw [hb.s2] at f
  exact kk t' (hb.ofFrame f.keep (by decide) f.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact lane_allw hE.hz S SIG σ.sp hk ho.1 (by omega_using [ho, hn])))
    f.keep f.bytes f.frame

/-- A field of lane `k` set to a constant, with `Base`. -/
theorem fieldC_ok {t : State} (hb : Base hE t₀ t)
    {k o v : Nat} (hk : k < 4) (ho : o = 16 ∨ o = 20 ∨ o = 24 ∨ o = 28)
    {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base hE t₀ t' → Keep [.t0] t t' → Levels.la p t'.mem S k o 4 = toByte v 4 →
      Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (setField .s2 (Layout.laneA k + p.n + o) v ++ is)) t Q := by
  have hn := hE.hz.n32
  have h8 := hE.hz.n8
  have hoo : 16 ≤ o ∧ o ≤ 28 ∧ o % 4 = 0 := by rcases ho with rfl | rfl | rfl | rfl <;> decide
  have hlt : Layout.laneA k + p.n + o + 4 ≤ 2048 := by rw [laneA_eq]; omega_using [hk, hn, hoo]
  refine setField_ok (by decide) (by omega_using [hlt])
    (by rw [hb.s2]; exact hE.al4 (by omega_using [hlt]) (by rw [laneA_eq]; omega_using [h8, hoo]))
    (by rw [hb.s2]; exact hE.inScr hb.wr (by omega_using [hlt])) fun t' f => ?_
  rw [hb.s2] at f
  exact kk t' (hb.ofFrame f.keep (by decide) f.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact lane_allw hE.hz S SIG σ.sp hk hoo.1 (by omega_using [hoo, hn])))
    f.keep f.bytes f.frame

/-- Lane `k` for the private key value of leaf `X + k` (`X` in `t2`): its
address (type `FORS_PRF`), its message `SK.seed`. -/
theorem skLane_ok (hF : Front p σ S SIG kp t₀) {k X : Nat} {t : State} (hk : k < 4) (hb : Base hE t₀ t)
    (h2 : t.gpr .t2 = BitVec.ofNat 64 X) (hX : X + k < 2 ^ 32) :
    WP isa (.block (Fors.leafAdrs ⟨p.n, p.len⟩ 6 k ++
        copyWords .s2 (Layout.laneA k + (⟨p.n, p.len⟩ : Layout).msgOff) .s2 Layout.oSkSeed (p.n / 8))) t
      fun t' => Base hE t₀ t' ∧ Keep [.t0, .t3, .t6] t t' ∧ LaneF p t'.mem S k 6 kp 0 (X + k) skSeed ∧
        Frame [Levels.lR p S k] t.mem t'.mem := by
  have hn := hE.hz.n32
  have h8 := hE.hz.n8
  rw [leafAdrs_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine fieldC_ok hb hk (o := 16) (v := 6) (by decide) fun t₂ b₂ g₂ y₂ f₂ => ?_
  have hkp : (t₂.gpr .s3).toNat = kp := by rw [b₂.s3, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by
    have := hE.kp32; omega_using [this])
  refine fieldR_ok b₂ hk (o := 20) (by decide) (by decide) fun t₄ b₄ g₄ y₄ f₄ => ?_
  rw [hkp] at y₄
  refine fieldC_ok b₄ hk (o := 24) (v := 0) (by decide) fun t₅ b₅ g₅ y₅ f₅ => ?_
  refine wp_addi (imm := k) (by omega_using [hk]) fun t₆ u₆ => ?_
  have o₆ := upd_only u₆
  have hb₆ : Base hE t₀ t₆ := b₅.only o₆ (by decide)
  have hxv : (t₆.gpr .t3).toNat = X + k := by
    rw [u₆.gpr, g₅.gpr _ (by decide), g₄.gpr _ (by decide), g₂.gpr _ (by decide), h2, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat]
    omega_using [hX]
  refine fieldR_ok hb₆ hk (o := 28) (by decide) (by decide) fun t₇ b₇ g₇ y₇ f₇ => ?_
  rw [hxv] at y₇
  have K₇ : Keep [.t0, .t3] t t₇ := ((g₂.trans (g₄.trans (g₅.trans (o₆.keep.trans g₇))))).mono (by decide)
  have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  have hsrc : t₇.gpr .s2 + BitVec.ofNat 64 Layout.oSkSeed = at' S Layout.oSkSeed := by rw [b₇.s2]
  have hdst : t₇.gpr .s2 + BitVec.ofNat 64 (Layout.laneA k + (⟨p.n, p.len⟩ : Layout).msgOff) =
      at' S (Layout.laneA k + p.n + 32) := by rw [b₇.s2]; rfl
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine copyWords_ok (s := t₇) (by decide) (by decide) (by rw [oSkSeed_eq]; omega_using [hw8, hn])
    (by show Layout.laneA k + (p.n + 32) + 8 * (p.n / 8) ≤ 2048; rw [laneA_eq]; omega_using [hw8, hk, hn])
    (by rw [hsrc]; exact hE.al (by rw [oSkSeed_eq]; decide) (by rw [oSkSeed_eq]))
    (by rw [hdst]; exact hE.al (by rw [laneA_eq]; omega_using [hk, hn]) (by rw [laneA_eq]; omega_using [h8]))
    ⟨by rw [hsrc, hw8]; exact hE.inScr' b₇.wr (by rw [oSkSeed_eq]; omega_using [hn]),
      by rw [hdst, hw8]; exact hE.inScr b₇.wr (by rw [laneA_eq]; omega_using [hk, hn]),
      by rw [hsrc, hdst, hw8]
         exact disj_scr S (Or.inr (by rw [laneA_eq, oSkSeed_eq]; omega_using [hn]))
           (by rw [laneA_eq]; omega_using [hk, hn]) (by rw [oSkSeed_eq]; omega_using [hn]),
      by omega_using [hw8, hn]⟩ fun t' k' fm cp => WP.block_nil ?_
  rw [hdst, hw8] at fm cp
  rw [hsrc] at cp
  have hb' : Base hE t₀ t' := b₇.ofFrame k' (by decide) fm (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact lane_allw hE.hz S SIG σ.sp hk (by decide) (by omega_using []))
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ 2 * p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ 2 * p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => Levels.ll_keep hE.hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  refine ⟨hb', (K₇.trans k').mono (by decide), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), o₆.mem,
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₄ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₂
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), o₆.mem,
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₄
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), o₆.mem]
    exact y₅
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₇
  · show bytesAt t'.mem (at' S (Layout.laneA k + p.n + 32)) p.n = skSeed
    rw [cp]; exact b₇.skat hF
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ 2 * p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [Levels.lR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, Levels.lR_sub h₁ h₂⟩
    rw [o₆.mem] at f₇
    exact ((((f₂.sub (s (by decide) (by omega_using [hn]))).trans (f₄.sub (s (by decide) (by omega_using [hn])))).trans
      (f₅.sub (s (by decide) (by omega_using [hn])))).trans (f₇.sub (s (by decide) (by omega_using [hn])))).trans
      (fm.sub (s (by decide) (by omega_using [hn])))

end

end VG.Proof.SlhDsa.RISCV64.ForsSign
