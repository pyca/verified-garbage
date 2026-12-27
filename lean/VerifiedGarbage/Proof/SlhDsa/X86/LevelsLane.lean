module

public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsScan
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), `levels`: the lanes of a group

`levelLanes`: lane `k` of the lanes `A` set up for node `4g + k` of height
`Z0 + k' + 1`: its address's type, key pair, height and index (`fld`), and
its message, the two nodes below it (`lanes_piece`, with the invariant `GA`).
-/

-- separate module: the lanes' fields, rebuilt without the groups' proofs.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Tree
open VG.Proof.MlKem.X86 (Piece P0 E0)

/-! ## Bytes -/

theorem toByte_mod32 (x : Nat) : toByte (x % 2 ^ 32) 4 = toByte x 4 := by
  simp only [toByte]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 4 := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e : (2 : Nat) ^ 32 = 256 ^ (4 - 1 - i) * 256 ^ (i + 1) := by
    rw [← Nat.pow_add, show 4 - 1 - i + (i + 1) = 4 by omega_using [hi]]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
    (by rw [show (2 : Nat) ^ 8 = 256 ^ 1 from rfl]; exact Nat.pow_dvd_pow 256 (by omega_using []))]

/-- The bytes of a 32-bit field after `bswap`. -/
theorem field_bytes (m : Mem) (A : Addr) (v : BitVec 32) :
    bytesAt (m.writeW A (bswap v)) A 4 = toByte v.toNat 4 := by
  refine bytesAt_eq (Proof.SlhDsa.length_toByte _ _) fun j hj => ?_
  rw [VG.X86.writeW_byte _ _ _ (by omega_using [hj]) (by decide), bswap_byte _ hj]
  simp only [toByte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, show 4 - 1 - j = 3 - j from rfl]

/-- `bytesAt` through a frame apart from it. -/
theorem bytes_keep {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {A : Addr} {l : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨A, l⟩ r) (hl : l ≤ 2 ^ 64) : bytesAt m' A l = bytesAt m A l :=
  bytesAt_congr fun _ hi => hf.bytes hd hl hi

/-- A lane: `PK.seed`, the address's 16 bytes and four fields, and the message. -/
theorem lane_bytes {m : Mem} {A : Addr} {n : Nat} {pk a M : List Byte} {ty kp c h : Nat}
    (hpk : bytesAt m A n = pk) (ha : bytesAt m (A + BitVec.ofNat 64 n) 16 = a)
    (hty : bytesAt m (A + BitVec.ofNat 64 (n + 16)) 4 = toByte ty 4)
    (hkp : bytesAt m (A + BitVec.ofNat 64 (n + 20)) 4 = toByte kp 4)
    (hc : bytesAt m (A + BitVec.ofNat 64 (n + 24)) 4 = toByte c 4)
    (hh : bytesAt m (A + BitVec.ofNat 64 (n + 28)) 4 = toByte h 4)
    (hM : bytesAt m (A + BitVec.ofNat 64 (n + 32)) (2 * n) = M) :
    bytesAt m A (3 * n + 32) = pk ++ Proof.SlhDsa.fld a ty kp c h ++ M := by
  rw [show 3 * n + 32 = n + (16 + (4 + (4 + (4 + (4 + 2 * n))))) by omega_using [], bytesAt_add, bytesAt_add,
    bytesAt_add, bytesAt_add, bytesAt_add, bytesAt_add, add_add, add_add, add_add, add_add, add_add,
    show n + 16 + 4 = n + 20 by omega_using [], show n + 20 + 4 = n + 24 by omega_using [],
    show n + 24 + 4 = n + 28 by omega_using [], show n + 28 + 4 = n + 32 by omega_using [],
    hpk, ha, hty, hkp, hc, hh, hM, Proof.SlhDsa.fld]
  simp only [List.append_assoc]

/-! ## A field -/

section
variable {p : Params} {stack : Nat} {s₀ : State}

/-- `bswap eax`, then the field at `ebx + d`. -/
theorem bswapStore_ok (hp : Pre p stack s₀) {t : State} (hb : t.gpr .ebx = s₀.gpr .ebx)
    (hw : (⟨SA s₀, scratchLen⟩ : Region) ∈ t.wr) {d : Nat} (hd : d + 4 ≤ 65536)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ t', (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) → t'.rd = t.rd → t'.wr = t.wr →
      bytesAt t'.mem (at' (SA s₀) d) 4 = toByte (t.gpr .eax).toNat 4 →
      Frame [⟨at' (SA s₀) d, 4⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (.bswap .eax :: .store (Impl.MlKem.X86.at_ .ebx d) .eax :: is)) t Q := by
  refine wp_bswap fun t₁ u₁ => ?_
  have ha : addr (s₀.gpr .ebx) d = at' (SA s₀) d := scr_addr hp.scr_fit (by omega_using [hd])
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := d) (by rw [u₁.other _ (by decide), hb])
    (by rw [u₁.wr, ha]; exact ⟨_, hw, Offset.contains_base _ (by simp only [scratchLen]; omega_using [hd])
      (by omega_using [hd])⟩) fun t₂ u₂ => k t₂ (fun g hg => by rw [u₂.gpr, u₁.other _ hg])
      (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) ?_ ?_
  · rw [u₂.mem, u₁.gpr, u₁.mem, ha, field_bytes]
  · rw [u₂.mem, u₁.mem, ha]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

/-- `bytesAt` at two places, byte by byte. -/
theorem bytesAt_eq_of {m m' : Mem} {A B : Addr} {l : Nat}
    (h : ∀ i < l, m (A + BitVec.ofNat 64 i) = m' (B + BitVec.ofNat 64 i)) : bytesAt m A l = bytesAt m' B l := by
  simp only [bytesAt]
  exact List.ext_getElem (by simp) fun i h₁ _ => by
    simp only [List.getElem_map, List.getElem_range]
    exact h i (by simpa using h₁)

theorem scrIn' {rd wr : List Region} {S : Addr} (hw : (⟨S, scratchLen⟩ : Region) ∈ wr) {o l : Nat}
    (h : o + l ≤ 65536) : InRegions (rd ++ wr) (at' S o) l :=
  ⟨_, List.mem_append_right _ hw, Offset.contains_base _ (by simp only [scratchLen]; omega_using [h]) (by omega_using [h])⟩

set_option linter.unusedSimpArgs false in
/-- Lane `kk` for node `j₀ + kk` of the height `z + 1`, its message the `2n`
bytes at `src + 2n·kk` in `scratch` (from `edx`). -/
theorem nodeLane_wp (hp : Pre p stack s₀) {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) {kk : Nat}
    (hkk : kk < 4) {src z j₀ : Nat} {W6 W7 W8 : BitVec 32} {t : State}
    (hb : t.gpr .ebx = s₀.gpr .ebx) (hw : (⟨SA s₀, scratchLen⟩ : Region) ∈ t.wr)
    (hedx : t.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 src) (hsrc₀ : 3808 ≤ src)
    (hsrc : src + 2 * p.n * kk + 2 * p.n ≤ 65536)
    (h1 : vr s₀ t.mem 1 = BitVec.ofNat 32 z) (hz : z + 1 < 2 ^ 32) (hedi : t.gpr .edi = BitVec.ofNat 32 j₀)
    (h6 : vr s₀ t.mem 6 = W6) (h7 : vr s₀ t.mem 7 = W7) (h8 : vr s₀ t.mem 8 = W8) :
    WP isa (.block (nodeLane L kk)) t fun t' =>
      (∀ g, g ≠ .eax → g ≠ .ecx → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      bytesAt t'.mem (at' (SA s₀) (Layout.laneA kk + p.n + 16)) 4 = toByte W7.toNat 4 ∧
      bytesAt t'.mem (at' (SA s₀) (Layout.laneA kk + p.n + 20)) 4 = toByte W8.toNat 4 ∧
      bytesAt t'.mem (at' (SA s₀) (Layout.laneA kk + p.n + 24)) 4 = toByte (z + 1) 4 ∧
      bytesAt t'.mem (at' (SA s₀) (Layout.laneA kk + p.n + 28)) 4 =
        toByte (W6 + BitVec.ofNat 32 j₀ + BitVec.ofNat 32 kk).toNat 4 ∧
      bytesAt t'.mem (at' (SA s₀) (Layout.laneA kk + p.n + 32)) (2 * p.n) =
        bytesAt t.mem (at' (SA s₀) (src + 2 * p.n * kk)) (2 * p.n) ∧
      Frame [⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩] t.mem t'.mem := by
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hla : Layout.laneA kk + 128 ≤ 3808 := by
    simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [hkk]
  have hla0 : 3296 ≤ Layout.laneA kk := by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using []
  have e8 : 4 * (2 * p.n / 4) = 2 * p.n := by omega_using [hn]
  simp only [nodeLane, Impl.SlhDsa.X86.setFieldM, Impl.SlhDsa.X86.setFieldR, var, Layout.adrsOff, Layout.msgOff, hL,
    List.cons_append, List.nil_append, List.append_assoc]
  -- the type
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 7) hb
    (by rw [scr_addr hfit (by decide)]; exact scrIn' hw (by decide)) fun t₁ u₁ => ?_
  refine bswapStore_ok hp (d := Layout.laneA kk + p.n + 16) (by rw [u₁.other _ (by decide), hb]) (by rw [u₁.wr]; exact hw)
    (by omega_using [hla, hn32]) fun t₂ g₂ r₂ w₂ b₂ f₂ => ?_
  -- the key pair
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 8) (by rw [g₂ _ (by decide), u₁.other _ (by decide), hb])
    (by rw [r₂, w₂, u₁.rd, u₁.wr, scr_addr hfit (by decide)]; exact scrIn' hw (by decide)) fun t₃ u₃ => ?_
  refine bswapStore_ok hp (d := Layout.laneA kk + p.n + 20)
    (by rw [u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide), hb]) (by rw [u₃.wr, w₂, u₁.wr]; exact hw)
    (by omega_using [hla, hn32]) fun t₄ g₄ r₄ w₄ b₄ f₄ => ?_
  -- the height
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 1) (by rw [g₄ _ (by decide), u₃.other _ (by decide),
      g₂ _ (by decide), u₁.other _ (by decide), hb])
    (by rw [r₄, w₄, u₃.rd, u₃.wr, r₂, w₂, u₁.rd, u₁.wr, scr_addr hfit (by decide)]; exact scrIn' hw (by decide))
    fun t₅ u₅ => wp_addi fun t₆ u₆ => wp_mov fun t₇ u₇ => ?_
  refine bswapStore_ok hp (d := Layout.laneA kk + p.n + 24)
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), g₄ _ (by decide),
      u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide), hb])
    (by rw [u₇.wr, u₆.wr, u₅.wr, w₄, u₃.wr, w₂, u₁.wr]; exact hw)
    (by omega_using [hla, hn32]) fun t₈ g₈ r₈ w₈ b₈ f₈ => ?_
  -- the index
  have hb₈ : t₈.gpr .ebx = s₀.gpr .ebx := by
    rw [g₈ _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), g₄ _ (by decide),
      u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide), hb]
  have hw₈ : (⟨SA s₀, scratchLen⟩ : Region) ∈ t₈.wr := by
    rw [w₈, u₇.wr, u₆.wr, u₅.wr, w₄, u₃.wr, w₂, u₁.wr]; exact hw
  have hrd₈ : t₈.rd = t.rd := by rw [r₈, u₇.rd, u₆.rd, u₅.rd, r₄, u₃.rd, r₂, u₁.rd]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 6) hb₈
    (by rw [scr_addr hfit (by decide)]; exact scrIn' hw₈ (by decide)) fun t₉ u₉ => ?_
  refine wp_add fun t₁₀ u₁₀ _ => wp_addi fun t₁₁ u₁₁ => wp_mov fun t₁₂ u₁₂ => ?_
  refine bswapStore_ok hp (d := Layout.laneA kk + p.n + 28)
    (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), hb₈])
    (by rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr]; exact hw₈)
    (by omega_using [hla, hn32]) fun t₁₃ g₁₃ r₁₃ w₁₃ b₁₃ f₁₃ => ?_
  -- the message
  have hb₁₃ : t₁₃.gpr .ebx = s₀.gpr .ebx := by
    rw [g₁₃ _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      u₉.other _ (by decide), hb₈]
  have hreg₁₃ : ∀ g, g ≠ .eax → g ≠ .ecx → t₁₃.gpr g = t.gpr g := fun g h₁ h₂ => by
    rw [g₁₃ _ h₁, u₁₂.other _ h₁, u₁₁.other _ h₂, u₁₀.other _ h₂, u₉.other _ h₂, g₈ _ h₁, u₇.other _ h₁,
      u₆.other _ h₂, u₅.other _ h₂, g₄ _ h₁, u₃.other _ h₁, g₂ _ h₁, u₁.other _ h₁]
  have hw₁₃ : (⟨SA s₀, scratchLen⟩ : Region) ∈ t₁₃.wr := by rw [w₁₃, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr]; exact hw₈
  have hrd₁₃ : t₁₃.rd = t.rd := by rw [r₁₃, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, hrd₈]
  have hS64 : (s₀.gpr .ebx + BitVec.ofNat 32 src).setWidth 64 = at' (SA s₀) src := scr64 hfit (by omega_using [hsrc, hn])
  refine WP.mono (copy_ok (t := .ebx) (sr := .edx) (T := s₀.gpr .ebx) (Sr := s₀.gpr .ebx + BitVec.ofNat 32 src)
    (by decide) (by decide) (2 * p.n / 4) t₁₃ hb₁₃ (by rw [hreg₁₃ _ (by decide) (by decide), hedx])
    (by rw [e8]; omega_using [hfit, hla, hn32])
    (by rw [scr_toNat hfit (by omega_using [hsrc, hn]), e8]; omega_using [hfit, hsrc])
    (by rw [hS64, add_add, e8]; exact scrIn' hw₁₃ (by omega_using [hsrc]))
    (by
      rw [e8]
      exact ⟨_, hw₁₃, Offset.contains_base _ (by simp only [scratchLen]; omega_using [hla, hn32]) (by omega_using [hla, hn32])⟩)
    (by
      rw [hS64, add_add, e8]
      exact Offset.disjoint _ (by omega_using [hla, hsrc₀, hn32]) (by omega_using [hsrc]) (by omega_using [hla, hn32])))
    fun t' ⟨g', r', w', c', f'⟩ => ?_
  rw [e8, hS64, add_add] at c'
  rw [e8] at f'
  -- the regions written
  have R16 : Region.Sub ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 4⟩ ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩ :=
    Region.sub_prefix (by omega_using [])
  have R20 : Region.Sub ⟨at' (SA s₀) (Layout.laneA kk + p.n + 20), 4⟩ ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [])
  have R24 : Region.Sub ⟨at' (SA s₀) (Layout.laneA kk + p.n + 24), 4⟩ ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [])
  have R28 : Region.Sub ⟨at' (SA s₀) (Layout.laneA kk + p.n + 28), 4⟩ ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [])
  have RM : Region.Sub ⟨(s₀.gpr .ebx).setWidth 64 + BitVec.ofNat 64 (Layout.laneA kk + (p.n + 32)), 2 * p.n⟩
      ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [])
  have dj : ∀ a b : Nat, a + 4 ≤ b ∨ b + 4 ≤ a → b + 4 ≤ 65536 → a + 4 ≤ 65536 →
      ∀ r ∈ [(⟨at' (SA s₀) b, 4⟩ : Region)], Region.Disjoint ⟨at' (SA s₀) a, 4⟩ r := fun a b h h₁ h₂ r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ h (by omega_using [h₂]) (by omega_using [h₁])
  have djM : ∀ a : Nat, a + 4 ≤ Layout.laneA kk + p.n + 32 →
      ∀ r ∈ [(⟨(s₀.gpr .ebx).setWidth 64 + BitVec.ofNat 64 (Layout.laneA kk + (p.n + 32)), 2 * p.n⟩ : Region)],
        Region.Disjoint ⟨at' (SA s₀) a, 4⟩ r := fun a h r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (by omega_using [h]) (by omega_using [h, hla, hn32]) (by omega_using [hla, hn32])
  have hm₃ : t₃.mem = t₂.mem := u₃.mem
  have hm₇ : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have hm₁₂ : t₁₂.mem = t₈.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
  refine ⟨fun g h₁ h₂ => by rw [g' _ h₁, hreg₁₃ _ h₁ h₂], by rw [r', hrd₁₃], by rw [w', w₁₃, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr,
    w₈, u₇.wr, u₆.wr, u₅.wr, w₄, u₃.wr, w₂, u₁.wr], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the type
    rw [bytes_keep f' (djM _ (by omega_using [])) (by decide), bytes_keep f₁₃ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₁₂, bytes_keep f₈ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₇, bytes_keep f₄ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₃, b₂, u₁.gpr, scr_addr hfit (by decide)]
    exact congrArg (fun v : BitVec 32 => toByte v.toNat 4) h7
  · -- the key pair
    rw [bytes_keep f' (djM _ (by omega_using [])) (by decide), bytes_keep f₁₃ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₁₂, bytes_keep f₈ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₇, b₄, u₃.gpr, scr_addr hfit (by decide),
      readW_off f₂ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), u₁.mem]
    exact congrArg (fun v : BitVec 32 => toByte v.toNat 4) h8
  · -- the height
    rw [bytes_keep f' (djM _ (by omega_using [])) (by decide), bytes_keep f₁₃ (dj _ _ (by omega_using []) (by omega_using [hla, hn32])
      (by omega_using [hla, hn32])) (by decide), hm₁₂, b₈, u₇.gpr, u₆.gpr, u₅.gpr, scr_addr hfit (by decide),
      readW_off f₄ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), hm₃,
      readW_off f₂ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), u₁.mem,
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 1)) 32 = _ from h1, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
  · -- the index
    have hv6 : t₈.mem.readW (at' (SA s₀) (Layout.oVar 4 6)) 32 = W6 := by
      rw [readW_off f₈ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), hm₇,
        readW_off f₄ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), hm₃,
        readW_off f₂ (dj _ _ (by rw [oVar4]; omega_using [hla0]) (by omega_using [hla, hn32]) (by decide)), u₁.mem]
      exact h6
    rw [bytes_keep f' (djM _ (by omega_using [])) (by decide), b₁₃, u₁₂.gpr, u₁₁.gpr, u₁₀.gpr, u₉.gpr, u₉.other .edi (by decide),
      g₈ _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), g₄ _ (by decide),
      u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide), hedi, scr_addr hfit (by decide), hv6]
  · -- the message
    have hsr : ∀ q, src ≤ q → q < src + 2 * p.n * kk + 2 * p.n → t₁₃.mem (at' (SA s₀) q) = t.mem (at' (SA s₀) q) := by
      intro q h₁ h₂
      have dq : ∀ a, a + 4 ≤ Layout.laneA kk + 128 → ∀ r ∈ [(⟨at' (SA s₀) a, 4⟩ : Region)],
          Region.Disjoint ⟨at' (SA s₀) q, 1⟩ r := fun a ha r hr => by
        rw [List.mem_singleton.mp hr]
        exact Offset.disjoint _ (by omega_using [ha, hla, h₁, hsrc₀]) (by omega_using [h₂, hsrc]) (by omega_using [ha, hla])
      rw [byte_off f₁₃ (dq _ (by omega_using [hn32])), hm₁₂, byte_off f₈ (dq _ (by omega_using [hn32])), hm₇,
        byte_off f₄ (dq _ (by omega_using [hn32])), hm₃, byte_off f₂ (dq _ (by omega_using [hn32])), u₁.mem]
    refine bytesAt_eq_of fun i hi => ?_
    rw [Nat.add_assoc (Layout.laneA kk) p.n 32]
    refine (c' i hi).trans ?_
    simp only [add_add]
    exact hsr _ (by omega_using []) (by omega_using [hi])
  · -- the frame
    have F : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, Region.Sub r ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩) →
        Frame [⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩] m m' :=
      fun f h => f.sub fun r hr => ⟨_, List.mem_singleton_self _, h r hr⟩
    have one : ∀ {a : Region} {b : Region}, Region.Sub a b → ∀ r ∈ [a], Region.Sub r b := fun h r hr => by
      rw [List.mem_singleton.mp hr]; exact h
    rw [u₁.mem] at f₂
    rw [hm₃] at f₄
    rw [hm₇] at f₈
    rw [hm₁₂] at f₁₃
    exact (F f₂ (one R16)).trans ((F f₄ (one R20)).trans ((F f₈ (one R24)).trans ((F f₁₃ (one R28)).trans
      (F f' (one RM)))))
end

variable (p : Params) (stack : Nat)

/-- Lane `kk`'s fields and message. -/
abbrev laneR (s₀ : State) (kk : Nat) : Region := ⟨at' (SA s₀) (Layout.laneA kk + p.n + 16), 16 + 2 * p.n⟩

/-- What lane `kk` holds after its setting up, for node `j₀ + kk` of height
`z + 1`, its message from `src` in the memory `m₀`. -/
structure LaneOk (s₀ : State) (m₀ m : Mem) (W6 W7 W8 : BitVec 32) (z j₀ src kk : Nat) : Prop where
  ty : bytesAt m (at' (SA s₀) (Layout.laneA kk + p.n + 16)) 4 = toByte W7.toNat 4
  kp : bytesAt m (at' (SA s₀) (Layout.laneA kk + p.n + 20)) 4 = toByte W8.toNat 4
  z : bytesAt m (at' (SA s₀) (Layout.laneA kk + p.n + 24)) 4 = toByte (z + 1) 4
  x : bytesAt m (at' (SA s₀) (Layout.laneA kk + p.n + 28)) 4 = toByte (W6 + BitVec.ofNat 32 j₀ + BitVec.ofNat 32 kk).toNat 4
  msg : bytesAt m (at' (SA s₀) (Layout.laneA kk + p.n + 32)) (2 * p.n) =
    bytesAt m₀ (at' (SA s₀) (src + 2 * p.n * kk)) (2 * p.n)

/-- After the lanes of group `g` of the level above height `Z0 + k`. -/
structure GA (k g : Nat) (s₀ s : State) : Prop where
  core : Core p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 (cnt s₀ k / 2)
  edi : s.gpr .edi = BitVec.ofNat 32 (4 * g)
  vars : VarsAt s₀ s.mem k
  auth : AuthAt p s₀ s.mem (k + 1)
  fresh : NodesAt p s₀ s.mem (k + 1) 0 (min (4 * g) (cnt s₀ k / 2))
  old : NodesAt p s₀ s.mem k (8 * g) (cnt s₀ k)
  lane : ∀ kk < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA kk)) (3 * p.n + 32) =
    pk0 p s₀ ++ Proof.SlhDsa.fld (a0 p s₀) (V s₀ 7) (V s₀ 8) (Z0 s₀ + k + 1) (V s₀ 6 / 2 ^ k + 4 * g + kk) ++
      bytesAt s.mem (ND s₀ + BitVec.ofNat 64 (2 * (4 * g + kk) * p.n)) (2 * p.n)

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem laneA_eq (kk : Nat) : Layout.laneA kk = 3296 + 128 * kk := rfl

/-- The four lanes, for nodes `j₀` to `j₀ + 3`. -/
theorem lanes4_wp (hp : Pre p stack s₀) {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32)
    {src z j₀ : Nat} {W6 W7 W8 : BitVec 32} {t : State}
    (hb : t.gpr .ebx = s₀.gpr .ebx) (hw : (⟨SA s₀, scratchLen⟩ : Region) ∈ t.wr)
    (hedx : t.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 src) (hsrc₀ : 12640 ≤ src) (hsrc : src + 8 * p.n ≤ 65536)
    (h1 : vr s₀ t.mem 1 = BitVec.ofNat 32 z) (hz : z + 1 < 2 ^ 32) (hedi : t.gpr .edi = BitVec.ofNat 32 j₀)
    (h6 : vr s₀ t.mem 6 = W6) (h7 : vr s₀ t.mem 7 = W7) (h8 : vr s₀ t.mem 8 = W8) :
    WP isa (.block ((List.range 4).flatMap (nodeLane L))) t fun t' =>
      (∀ g, g ≠ .eax → g ≠ .ecx → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      Frame ((List.range 4).map (laneR p s₀)) t.mem t'.mem ∧
      ∀ kk < 4, LaneOk p s₀ t.mem t'.mem W6 W7 W8 z j₀ src kk := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hmem : ∀ kk < 4, laneR p s₀ kk ∈ (List.range 4).map (laneR p s₀) := fun kk hk =>
    List.mem_map.mpr ⟨kk, List.mem_range.mpr hk, rfl⟩
  -- a lane's write is apart from what the others hold, and from the variables and the nodes
  have dl : ∀ kk < 4, ∀ a l, (a + l ≤ Layout.laneA kk + p.n + 16 ∨ Layout.laneA kk + 3 * p.n + 32 ≤ a) → a + l ≤ 65536 →
      ∀ r ∈ [laneR p s₀ kk], Region.Disjoint ⟨at' (SA s₀) a, l⟩ r := fun kk hk a l h h₁ r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (by omega_using [h]) (by omega_using [h₁])
      (by rw [laneA_eq]; omega_using [hk, hn32])
  have dls : ∀ a l, (∀ kk < 4, a + l ≤ Layout.laneA kk + p.n + 16 ∨ Layout.laneA kk + 3 * p.n + 32 ≤ a) →
      a + l ≤ 65536 → ∀ r ∈ (List.range 4).map (laneR p s₀), Region.Disjoint ⟨at' (SA s₀) a, l⟩ r := by
    intro a l h h₁ r hr
    obtain ⟨kk, hk, rfl⟩ := List.mem_map.mp hr
    exact dl kk (List.mem_range.mp hk) a l (h kk (List.mem_range.mp hk)) h₁ _ (List.mem_singleton_self _)
  refine WP.mono (wp_range_flatMap (M := isa) (N := 4) (fun kk (u : State) => (∀ g, g ≠ .eax → g ≠ .ecx → u.gpr g = t.gpr g) ∧
      u.rd = t.rd ∧ u.wr = t.wr ∧ Frame ((List.range 4).map (laneR p s₀)) t.mem u.mem ∧
      ∀ kk' < kk, LaneOk p s₀ t.mem u.mem W6 W7 W8 z j₀ src kk')
    (fun kk u hk ⟨gu, ru, wu, fu, lu⟩ => ?_) 4 (Nat.le_refl _) t
    ⟨fun _ _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩)
    fun t' ⟨g', r', w', f', l'⟩ => ⟨g', r', w', f', l'⟩
  have hvar : ∀ i ∈ [6, 7, 8, 1], vr s₀ u.mem i = vr s₀ t.mem i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact readW_off fu (dls _ _ (fun kk _ => .inl (by rw [laneA_eq, oVar4]; omega_using [hi])) (by rw [oVar4]; omega_using [hi]))
  refine WP.mono (nodeLane_wp hp hL hn hk (src := src) (z := z) (j₀ := j₀) (W6 := W6) (W7 := W7) (W8 := W8)
    (by rw [gu _ (by decide) (by decide), hb]) (by rw [wu]; exact hw) (by rw [gu _ (by decide) (by decide), hedx]) (by omega_using [hsrc₀])
    (by have : 2 * p.n * kk + 2 * p.n ≤ 8 * p.n := by
          have := Nat.mul_le_mul_left (2 * p.n) (show kk + 1 ≤ 4 by omega_using [hk])
          rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
        omega_using [this, hsrc])
    (by rw [hvar 1 (by simp), h1]) hz (by rw [gu _ (by decide) (by decide), hedi])
    (by rw [hvar 6 (by simp), h6]) (by rw [hvar 7 (by simp), h7]) (by rw [hvar 8 (by simp), h8]))
    fun u' ⟨g₁, r₁, w₁, ty, kp, z₁, x₁, msg, f₁⟩ => ?_
  have hkk : 2 * p.n * kk + 2 * p.n ≤ 8 * p.n := by
    have := Nat.mul_le_mul_left (2 * p.n) (show kk + 1 ≤ 4 by omega_using [hk])
    rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
  refine ⟨fun g h₁ h₂ => by rw [g₁ _ h₁ h₂, gu _ h₁ h₂], by rw [r₁, ru], by rw [w₁, wu],
    fu.trans (f₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact hmem kk hk), fun kk' hk' => ?_⟩
  rcases Nat.lt_or_ge kk' kk with h | h
  · -- an earlier lane: kept
    have lo := lu kk' h
    have d4 : ∀ o, o + 4 ≤ 16 → ∀ r ∈ [laneR p s₀ kk],
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA kk' + p.n + 16 + o), 4⟩ r := fun o ho =>
      dl kk hk _ _ (.inl (by rw [laneA_eq, laneA_eq]; omega_using [h, ho, hn32])) (by rw [laneA_eq]; omega_using [hk, h, ho, hn32])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [bytes_keep f₁ (d4 0 (by decide)) (by decide)]; exact lo.ty
    · rw [bytes_keep f₁ (d4 4 (by decide)) (by decide)]; exact lo.kp
    · rw [bytes_keep f₁ (d4 8 (by decide)) (by decide)]; exact lo.z
    · rw [bytes_keep f₁ (d4 12 (by decide)) (by decide)]; exact lo.x
    · rw [bytes_keep f₁ (dl kk hk _ _ (.inl (by rw [laneA_eq, laneA_eq]; omega_using [h, hn32]))
        (by rw [laneA_eq]; omega_using [hk, h, hn32])) (by omega_using [hn32])]; exact lo.msg
  · obtain rfl : kk' = kk := by omega_using [h, hk']
    refine ⟨ty, kp, z₁, x₁, ?_⟩
    rw [msg]
    exact bytes_keep fu (dls _ _ (fun k₂ hk₂ => .inr (by rw [laneA_eq]; omega_using [hk₂, hsrc₀, hn32]))
      (by omega_using [hkk, hsrc])) (by omega_using [hn32])

/-- The lanes of group `g`. -/
theorem lanes_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k g : Nat}
    (hk : k < H) (hg : 4 * g < 2 ^ (H - k) / 2) :
    Piece (PreH p stack H) (Pub p stack) (LI p stack k g) (GA p stack k g) (.block (levelLanes L)) := by
  rw [levelLanes_eq]
  refine Piece.taint2 [.esp] [.ebx, .edx]
    (fun s₀ s => s.gpr .ebx = s₀.gpr .ebx ∧ s.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + 4 * g * (2 * p.n)))
    (fun s₀ t ⟨hp, hH⟩ ht => ?_)
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [a.core.esp, a'.core.esp, pub_E1 hpub])
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.1, a'.1, pub_ebx hpub]
      · rw [a.2, a'.2, pub_ebx hpub, pub_noOf hpub])
    (lanesA_ct (by rw [hL]; exact hn)) (lanesB_ct (by rw [hL]; exact hn))
  have hc := ht.core
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  obtain ⟨hno, hno₁, hno₂⟩ := hp.no
  have hcn : 2 ^ (H - k) ≤ Cn s₀ := by rw [hp.cnt, hH]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hsrc : noOf s₀ + 4 * g * (2 * p.n) + 8 * p.n ≤ 30304 := by
    have := Nat.mul_le_mul_right p.n (show 8 * g + 8 ≤ Cn s₀ + 8 by omega_using [hg, hcn])
    have e : (8 * g + 8) * p.n = 4 * g * (2 * p.n) + 8 * p.n := by grind
    rw [e] at this; omega_using [this, hno₂]
  have hz14 : Z0 s₀ + k + 1 < 2 ^ 32 := by have := hp.hz; omega_using [this, hH, hk]
  simp only [lanesA, aNodes, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.mulN, List.cons_append, List.nil_append]
  refine wp_mov fun t₁ u₁ => wp_imul3 fun t₂ u₂ => ?_
  refine wp_addm (b := .esp) (B := t.gpr .esp) (o := 20 + 4 * 0) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hc.argIn hp (by decide)) fun t₃ u₃ => WP.block_nil ?_
  have hA : arg s₀ 0 = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀) :=
    scr_ptr hfit (by omega_using [hno₂]) (by rw [← hno])
  have hreg : ∀ r, r ≠ .edx → t₃.gpr r = t.gpr r := fun r h => by rw [u₃.other _ h, u₂.other _ h, u₁.other _ h]
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hedx : t₃.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + 4 * g * (2 * p.n)) := by
    rw [u₃.gpr, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, hc.arg hp hn32 hs (by decide), ht.edi, hL]
    exact mul_add_ptr hA
  refine ⟨⟨by rw [hreg _ (by decide), hc.ebx], hedx⟩, ?_⟩
  simp only [lanesB]
  refine WP.mono (lanes4_wp hp hL hn (src := noOf s₀ + 4 * g * (2 * p.n)) (z := Z0 s₀ + k) (j₀ := 4 * g)
    (W6 := BitVec.ofNat 32 (V s₀ 6 / 2 ^ k)) (W7 := VW s₀ 7) (W8 := VW s₀ 8)
    (by rw [hreg _ (by decide), hc.ebx]) (by rw [u₃.wr, u₂.wr, u₁.wr]; exact hc.scr_wr hp) hedx
    (by omega_using [hno₁]) (by omega_using [hsrc]) (by rw [hm₃]; exact ht.vars.2.2.2.2.2) hz14
    (by rw [hreg _ (by decide), ht.edi])
    (by rw [hm₃]; exact ht.vars.2.2.1) (by rw [hm₃]; exact ht.vars.2.2.2.1) (by rw [hm₃]; exact ht.vars.2.2.2.2.1))
    fun t' ⟨g', r', w', f', l'⟩ => ?_
  rw [hm₃] at f' l'
  have hreg' : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t'.gpr r = t.gpr r := fun r h₁ h₂ h₃ => by
    rw [g' _ h₁ h₂, hreg _ h₃]
  have dls : ∀ a l, (∀ kk < 4, a + l ≤ Layout.laneA kk + p.n + 16 ∨ Layout.laneA kk + 3 * p.n + 32 ≤ a) →
      a + l ≤ 65536 → ∀ r ∈ (List.range 4).map (laneR p s₀), Region.Disjoint ⟨at' (SA s₀) a, l⟩ r := by
    intro a l h h₁ r hr
    obtain ⟨kk, hk', rfl⟩ := List.mem_map.mp hr
    have := h kk (List.mem_range.mp hk')
    exact Offset.disjoint _ (by omega_using [this]) (by omega_using [h₁])
      (by rw [laneA_eq]; omega_using [List.mem_range.mp hk', hn32])
  have hc' : Core p stack s₀ t' := hc.next (by rw [hreg' _ (by decide) (by decide) (by decide)])
    (by rw [hreg' _ (by decide) (by decide) (by decide)]) (by rw [r', u₃.rd, u₂.rd, u₁.rd])
    (by rw [w', u₃.wr, u₂.wr, u₁.wr]) f' fun r hr => ⟨r, by
      obtain ⟨kk, hk', rfl⟩ := List.mem_map.mp hr
      simp only [Wr, levelsChanges, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨kk, hk', rfl⟩), fun _ h => h⟩
  have hHk : k + 1 ≤ heightsOf s₀ := by rw [hH]; exact hk
  have hhi : cnt s₀ k ≤ Cn s₀ + 8 := by simp only [cnt, hH]; omega_using [hcn]
  have hnr : ∀ r ∈ (List.range 4).map (laneR p s₀), Region.Disjoint (NR s₀) r :=
    dls _ _ (fun kk hk' => .inr (by rw [laneA_eq]; omega_using [hk', hn32])) (by decide)
  refine ⟨hc', by rw [hreg' _ (by decide) (by decide) (by decide)]; exact ht.esi,
    by rw [hreg' _ (by decide) (by decide) (by decide)]; exact ht.edi,
    ht.vars.frame f' fun i hi => dls _ _ (fun kk _ => .inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rw [laneA_eq, oVar4]; omega_using [hi])) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi]),
    ht.auth.frame hp hHk f' fun r hr => by
      obtain ⟨kk, hk', rfl⟩ := List.mem_map.mp hr
      exact (hp.scr_disj hs (by rw [laneA_eq, show Layout.oSigTmp = 32160 from rfl]; omega_using [List.mem_range.mp hk', hn32])).1.symm,
    ht.fresh.frame hp (by omega_using [hhi]) f' hnr, ht.old.frame hp hhi f' hnr, fun kk hk' => ?_⟩
  obtain ⟨lt, lk, lz, lx, lm⟩ := l' kk hk'
  have hE := hc'.env hp hn32 hs
  have hk4 : Layout.laneA kk + 128 ≤ 3808 := by rw [laneA_eq]; omega_using [hk']
  refine lane_bytes (hE.seedA kk hk') (by rw [at'_add]; exact hE.adrsA kk hk') (by rw [at'_add, ← Nat.add_assoc]; exact lt)
    (by rw [at'_add, ← Nat.add_assoc]; exact lk) (by rw [at'_add, ← Nat.add_assoc]; exact lz) ?_ ?_
  · rw [at'_add, ← Nat.add_assoc, lx, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, toByte_mod32]
  · rw [at'_add, ← Nat.add_assoc, lm, hno, at'_add]
    rw [show noOf s₀ + 4 * g * (2 * p.n) + 2 * p.n * kk = noOf s₀ + 2 * (4 * g + kk) * p.n by grind]
    have hle : 2 * (4 * g + kk) * p.n + 2 * p.n ≤ (Cn s₀ + 8) * p.n := by
      have := Nat.mul_le_mul_right p.n (show 2 * (4 * g + kk) + 2 ≤ Cn s₀ + 8 by omega_using [hg, hcn, hk'])
      rwa [Nat.add_mul] at this
    exact (bytes_keep f' (dls _ _ (fun k₂ hk₂ => .inr (by rw [laneA_eq]; omega_using [hk₂, hno₁, hn32]))
      (by omega_using [hle, hno₂])) (by omega_using [hn32])).symm

end

end VG.Proof.SlhDsa.X86.Levels
