module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopHash
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopHash

-- separate module: the indices' and addresses' symbolic execution, the slowest part of verify's proof; apart so that editing the calls and the layers does not rerun it

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `verify`: the indices and the lanes' addresses

`idx_tree`, up to 63 bits, in two words (variables 0 and 1 of frame 3, the
low word first) and `idx_leaf` (variable 2), as `parseIdx` reads them from
the digest's big-endian bytes (`parse_wp`) and `nextIdx` shifts them for the
next layer (`next_wp`); and each lane's layer and tree address
(`treeLanes`, `tlanes_wp`), the first 16 bytes of `layerTree`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa.X86.XmssT (eLA eLB eVar)

/-! ## Bytes, big-endian -/

theorem toNat_cat4 (b0 b1 b2 b3 : BitVec 8) :
    (b0 ++ b1 ++ b2 ++ b3 : BitVec 32).toNat = ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
  simp only [BitVec.toNat_append]
  have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt h3, ← Nat.shiftLeft_add_eq_or_of_lt h2, ← Nat.shiftLeft_add_eq_or_of_lt h1]
  simp only [Nat.shiftLeft_eq]

set_option linter.unusedSimpArgs false in
/-- A byte-reversed word load reads four bytes big-endian. -/
theorem bswap_read (m : Mem) (a : Addr) : (bswap (m.readW a 32)).toNat = Spec.Rsa.os2ip (bytesAt m a 4) := by
  rw [bswap_readW, toNat_cat4]
  have e1 : a + 1 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 1 + 1 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 1 + 1 + 1 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e3, e2, e1]
  simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append, List.cons_append, Spec.Rsa.os2ip, List.foldl_cons, List.foldl_nil,
    show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  omega

theorem bytesAt_len (m : Mem) (a : Addr) (k : Nat) : (bytesAt m a k).length = k := Proof.MlKem.bytesAt_length m a k

theorem bytesAt_take' (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := Proof.MlKem.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (bytesAt_len _ _ _)]

theorem bytesAt_drop_take (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := Proof.MlKem.bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega)] at e
  rw [e, List.drop_left' (bytesAt_len _ _ _), bytesAt_take' _ _ (by omega)]

/-! ## `toByte` -/

theorem toByte_getElem (x n : Nat) {i : Nat} (hi : i < n) :
    (toByte x n)[i]'(by simp [toByte, hi]) = BitVec.ofNat 8 (x / 256 ^ (n - 1 - i)) := by
  simp [toByte]

theorem toByte_length (x n : Nat) : (toByte x n).length = n := by simp [toByte]

/-- `toByte` reads `x` modulo `256ⁿ`. -/
theorem toByte_mod (x n : Nat) : toByte x n = toByte (x % 256 ^ n) n := by
  apply List.ext_getElem (by simp [toByte_length])
  intro i h₁ _
  rw [toByte_length] at h₁
  rw [toByte_getElem _ _ h₁, toByte_getElem _ _ h₁]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have e : 256 ^ n = 256 ^ (n - 1 - i) * 256 ^ (i + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hd : 2 ^ 8 ∣ 256 ^ (i + 1) := by
    have := Nat.pow_dvd_pow 256 (show 1 ≤ i + 1 by omega); simpa using this
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- `toByte` of `a + b` bytes: the high `a` and the low `b`. -/
theorem toByte_add (x a b : Nat) : toByte x (a + b) = toByte (x / 256 ^ b) a ++ toByte x b := by
  apply List.ext_getElem (by simp [toByte_length])
  intro i h₁ _
  rw [toByte_length] at h₁
  rw [toByte_getElem _ _ h₁]
  by_cases hi : i < a
  · rw [List.getElem_append_left (by rw [toByte_length]; exact hi), toByte_getElem _ _ hi, Nat.div_div_eq_div_mul,
      ← Nat.pow_add]
    congr 3; omega
  · rw [List.getElem_append_right (by rw [toByte_length]; omega)]
    simp only [toByte_length]
    rw [toByte_getElem _ _ (by omega)]
    congr 3; omega

/-- The 12 bytes of a tree address below `2⁶⁴`: 0, then the two words. -/
theorem toByte12 {t : Nat} (ht : t < 2 ^ 64) :
    toByte t 12 = toByte 0 4 ++ toByte (t / 2 ^ 32) 4 ++ toByte (t % 2 ^ 32) 4 := by
  rw [show (12 : Nat) = 4 + (4 + 4) from rfl, toByte_add, toByte_add, show t / 256 ^ (4 + 4) = 0 by
    rw [Nat.div_eq_of_lt (by simpa using ht)], show t / 256 ^ 4 = t / 2 ^ 32 from rfl, List.append_assoc]
  congr 2
  rw [toByte_mod t 4]


/-! ## A lane's layer and tree address -/

section Lane
variable {p : Params} {s₀ : State} (he : Ent p s₀)

/-- The variables of frame 3. -/
abbrev vA (s₀ : State) (i : Nat) : Addr := at' (SA s₀) (Layout.oVar 3 i)

/-- What setting a lane's address at `o` does. -/
structure LanePost (p : Params) (s₀ s : State) (o j : Nat) (s' : State) : Prop where
  ctx : Ctx p s₀ s'
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  frame : Frame [⟨at' (SA s₀) o, 16⟩] s.mem s'.mem
  bytes : bytesAt s'.mem (at' (SA s₀) o) 16 = toByte j 4 ++ toByte 0 4 ++
    toByte (s.mem.readW (vA s₀ 1) 32).toNat 4 ++ toByte (s.mem.readW (vA s₀ 0) 32).toNat 4

theorem bytes16 (m : Mem) (a : Addr) :
    bytesAt m a 16 = bytesAt m a 4 ++ bytesAt m (a + BitVec.ofNat 64 4) 4 ++ bytesAt m (a + BitVec.ofNat 64 8) 4 ++
      bytesAt m (a + BitVec.ofNat 64 12) 4 := by
  rw [show (16 : Nat) = 4 + 4 + 4 + 4 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add]

include he in
theorem lane_wp {s : State} (hc : Ctx p s₀ s) (hb : s.gpr .ebx = arg s₀ 7) {r : Reg} {o : Nat} (ho : o + 16 ≤ 65536)
    (hv : o + 16 ≤ 2784 ∨ 2796 ≤ o) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldR .ebx o r ++ (Impl.SlhDsa.X86.setField .ebx (o + 4) 0 ++
      (Impl.SlhDsa.X86.setFieldM .ebx (o + 8) .ebx (Layout.oVar 3 1) ++
        Impl.SlhDsa.X86.setFieldM .ebx (o + 12) .ebx (Layout.oVar 3 0))))) s
      (LanePost p s₀ s o (s.gpr r).toNat) := by
  have eV1 : Layout.oVar 3 1 = 2792 := rfl
  have eV0 : Layout.oVar 3 0 = 2784 := rfl
  have ea : ∀ {t : State} {d : Nat}, t.gpr .ebx = arg s₀ 7 → d < 65536 → addr (t.gpr .ebx) d = at' (SA s₀) d :=
    fun h hd => by rw [h]; exact addr_scr he hd
  have fsub : ∀ {d : Nat}, d + 4 ≤ o + 16 → o ≤ d →
      Region.Sub (⟨at' (SA s₀) d, 4⟩ : Region) ⟨at' (SA s₀) o, 16⟩ := fun {d} h₁ h₂ => by
    exact Offset.sub (SA s₀) h₂ (by omega)
  refine setFieldR_ok (by decide) (ea hb (by omega)) (in_scr he hc (by omega)) fun s₁ f₁ => ?_
  have hc₁ : Ctx p s₀ s₁ := hc.step (f₁.gpr _ (by decide)) f₁.rd f₁.wr f₁.frame fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  have hb₁ : s₁.gpr .ebx = arg s₀ 7 := by rw [f₁.gpr _ (by decide), hb]
  refine setField_ok (by decide) (v := 0) (by decide) (ea hb₁ (by omega)) (in_scr he hc₁ (by omega)) fun s₂ f₂ => ?_
  have hc₂ : Ctx p s₀ s₂ := hc₁.step (f₂.gpr _ (by decide)) f₂.rd f₂.wr f₂.frame fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  have hb₂ : s₂.gpr .ebx = arg s₀ 7 := by rw [f₂.gpr _ (by decide), hb₁]
  refine setFieldM_ok (by decide) (ea hb₂ (by omega)) (in_scr he hc₂ (by omega))
    (by rw [ea hb₂ (by rw [eV1]; omega)]; exact in_scr' he hc₂ (by rw [eV1]; omega)) fun s₃ f₃ => ?_
  have hc₃ : Ctx p s₀ s₃ := hc₂.step (f₃.gpr _ (by decide)) f₃.rd f₃.wr f₃.frame fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  have hb₃ : s₃.gpr .ebx = arg s₀ 7 := by rw [f₃.gpr _ (by decide), hb₂]
  refine setFieldM_ok (by decide) (ea hb₃ (by omega)) (in_scr he hc₃ (by omega))
    (by rw [ea hb₃ (by rw [eV0]; omega)]; exact in_scr' he hc₃ (by rw [eV0]; omega)) fun s₄ f₄ => WP.block_nil ?_
  have hc₄ : Ctx p s₀ s₄ := hc₃.step (f₄.gpr _ (by decide)) f₄.rd f₄.wr f₄.frame fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  -- the variables, through the fields
  have dvar : ∀ {d e : Nat}, d + 4 ≤ e ∨ e + 4 ≤ d → d + 4 ≤ 65536 → e + 4 ≤ 65536 →
      ∀ q ∈ [(⟨at' (SA s₀) e, 4⟩ : Region)], Region.Disjoint ⟨at' (SA s₀) d, 4⟩ q := fun {d e} h h₁ h₂ q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact Offset.disjoint _ h (by omega) (by omega)
  have v1 : s₂.mem.readW (vA s₀ 1) 32 = s.mem.readW (vA s₀ 1) 32 := by
    rw [readW_frame f₂.frame (dvar (by rw [eV1]; omega) (by rw [eV1]; omega) (by omega)),
      readW_frame f₁.frame (dvar (by rw [eV1]; omega) (by rw [eV1]; omega) (by omega))]
  have v0 : s₃.mem.readW (vA s₀ 0) 32 = s.mem.readW (vA s₀ 0) 32 := by
    rw [readW_frame f₃.frame (dvar (by rw [eV0]; omega) (by rw [eV0]; omega) (by omega)),
      readW_frame f₂.frame (dvar (by rw [eV0]; omega) (by rw [eV0]; omega) (by omega)),
      readW_frame f₁.frame (dvar (by rw [eV0]; omega) (by rw [eV0]; omega) (by omega))]
  have b₃ := f₃.bytes
  have b₄ := f₄.bytes
  rw [ea hb₂ (by rw [eV1]; omega)] at b₃
  rw [ea hb₃ (by rw [eV0]; omega)] at b₄
  rw [show Layout.oVar 3 1 = Layout.oVar 3 1 from rfl, v1] at b₃
  have bk : ∀ {d e : Nat} {m m' : Mem}, Frame [⟨at' (SA s₀) e, 4⟩] m m' → d + 4 ≤ e ∨ e + 4 ≤ d → d + 4 ≤ 65536 →
      e + 4 ≤ 65536 → bytesAt m' (at' (SA s₀) d) 4 = bytesAt m (at' (SA s₀) d) 4 := fun {d e _ _} hf h h₁ h₂ =>
    Proof.MlKem.bytesAt_frame hf (dvar h h₁ h₂) (by decide)
  have e4 : ∀ d, at' (SA s₀) o + BitVec.ofNat 64 d = at' (SA s₀) (o + d) := fun d => by
    show SA s₀ + BitVec.ofNat 64 o + BitVec.ofNat 64 d = SA s₀ + BitVec.ofNat 64 (o + d)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨hc₄, fun r hr => by rw [f₄.gpr _ hr, f₃.gpr _ hr, f₂.gpr _ hr, f₁.gpr _ hr], ?_, ?_⟩
  · have fm : ∀ {d : Nat} {m m' : Mem}, Frame [⟨at' (SA s₀) d, 4⟩] m m' → d + 4 ≤ o + 16 → o ≤ d →
        Frame [⟨at' (SA s₀) o, 16⟩] m m' := fun {d _ _} hf h₁ h₂ => hf.sub fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, List.mem_singleton_self _, fsub h₁ h₂⟩
    exact (((fm f₁.frame (by omega) (by omega)).trans (fm f₂.frame (by omega) (by omega))).trans
      (fm f₃.frame (by omega) (by omega))).trans (fm f₄.frame (by omega) (by omega))
  · have p12 : bytesAt s₄.mem (at' (SA s₀) (o + 12)) 4 = toByte (s.mem.readW (vA s₀ 0) 32).toNat 4 := by
      rw [b₄, v0]
    have p8 : bytesAt s₄.mem (at' (SA s₀) (o + 8)) 4 = toByte (s.mem.readW (vA s₀ 1) 32).toNat 4 := by
      rw [bk f₄.frame (by omega) (by omega) (by omega), b₃]
    have p4 : bytesAt s₄.mem (at' (SA s₀) (o + 4)) 4 = toByte 0 4 := by
      rw [bk f₄.frame (by omega) (by omega) (by omega), bk f₃.frame (by omega) (by omega) (by omega), f₂.bytes]
    have p0 : bytesAt s₄.mem (at' (SA s₀) o) 4 = toByte (s.gpr r).toNat 4 := by
      rw [bk (d := o) f₄.frame (by omega) (by omega) (by omega), bk (d := o) f₃.frame (by omega) (by omega) (by omega),
        bk (d := o) f₂.frame (by omega) (by omega) (by omega), f₁.bytes]
    rw [bytes16, e4, e4, e4, p0, p4, p8, p12]

end Lane


/-! ## Every lane's address -/

/-- The fields of a lane's address at `o`. -/
abbrev laneI (o : Nat) (r : Reg) : List Instr :=
  Impl.SlhDsa.X86.setFieldR .ebx o r ++ (Impl.SlhDsa.X86.setField .ebx (o + 4) 0 ++
    (Impl.SlhDsa.X86.setFieldM .ebx (o + 8) .ebx (Layout.oVar 3 1) ++
      Impl.SlhDsa.X86.setFieldM .ebx (o + 12) .ebx (Layout.oVar 3 0)))

theorem treeLanes_eq (p : Params) (r : Reg) : Impl.SlhDsa.X86.Shake.treeLanes p r =
    (List.range 4).flatMap fun k => laneI (Layout.laneA k + p.n) r ++ laneI (Layout.laneB k + p.n) r := by
  simp [Impl.SlhDsa.X86.Shake.treeLanes, List.range_succ, Impl.SlhDsa.X86.Shake.layout, Layout.adrsOff]

/-- The lanes' addresses, for the first `K` lanes of `A` and `B`. -/
def adrsR (n : Nat) (S : Addr) (K : Nat) : List Region :=
  (List.range K).flatMap fun k => [⟨at' S (Layout.laneA k + n), 16⟩, ⟨at' S (Layout.laneB k + n), 16⟩]

/-- The 16 bytes of a lane's address for layer `j` and the tree in the words `v₁ : v₀`. -/
abbrev a16 (j v₁ v₀ : Nat) : List Byte := toByte j 4 ++ toByte 0 4 ++ toByte v₁ 4 ++ toByte v₀ 4

/-- What setting the first `K` lanes' addresses does. -/
structure TLPost (p : Params) (s₀ s : State) (j K : Nat) (s' : State) : Prop where
  ctx : Ctx p s₀ s'
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  frame : Frame (adrsR p.n (SA s₀) K) s.mem s'.mem
  lA : ∀ k < K, bytesAt s'.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 =
    a16 j (s.mem.readW (vA s₀ 1) 32).toNat (s.mem.readW (vA s₀ 0) 32).toNat
  lB : ∀ k < K, bytesAt s'.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 =
    a16 j (s.mem.readW (vA s₀ 1) 32).toNat (s.mem.readW (vA s₀ 0) 32).toNat

section TL
variable {p : Params} {s₀ : State} (he : Ent p s₀)
include he

omit he in
theorem adrsR_mem {n : Nat} {S : Addr} {K : Nat} {r : Region} (hr : r ∈ adrsR n S K) :
    ∃ k < K, r = ⟨at' S (Layout.laneA k + n), 16⟩ ∨ r = ⟨at' S (Layout.laneB k + n), 16⟩ := by
  simp only [adrsR, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  exact hr

omit he in
/-- A lane's address is apart from the variables of frame 3. -/
theorem adrs_var {n : Nat} (hn : n ≤ 32) {k : Nat} (hk : k < 4) {i : Nat} (hi : i < 4) (S : Addr) :
    Region.Disjoint ⟨at' S (Layout.laneA k + n), 16⟩ ⟨at' S (Layout.oVar 3 i), 4⟩ ∧
      Region.Disjoint ⟨at' S (Layout.laneB k + n), 16⟩ ⟨at' S (Layout.oVar 3 i), 4⟩ := by
  rw [eLA, eLB, eVar]
  exact ⟨Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega)⟩

theorem tlanes_wp {r : Reg} (hr : r ≠ .eax) : ∀ K ≤ 4, ∀ {s : State}, Ctx p s₀ s → s.gpr .ebx = arg s₀ 7 →
    WP isa (.block ((List.range K).flatMap fun k =>
      laneI (Layout.laneA k + p.n) r ++ laneI (Layout.laneB k + p.n) r)) s (TLPost p s₀ s (s.gpr r).toNat K)
  | 0, _, s, hc, _ => WP.block_nil ⟨hc, fun _ _ => rfl, by simpa [adrsR] using Frame.refl ([] : List Region) s.mem,
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | K + 1, hK, s, hc, hb => by
    have hn := he.ps.n32
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (tlanes_wp hr K (by omega) hc hb) fun s₁ h₁ => ?_)
    have hb₁ : s₁.gpr .ebx = arg s₀ 7 := by rw [h₁.gpr _ (by decide), hb]
    have hr₁ : s₁.gpr r = s.gpr r := h₁.gpr _ hr
    refine WP.block_append (WP.mono (lane_wp he h₁.ctx hb₁ (r := r) (o := Layout.laneA K + p.n)
      (by rw [eLA]; omega) (by rw [eLA]; omega)) fun s₂ h₂ => ?_)
    have hb₂ : s₂.gpr .ebx = arg s₀ 7 := by rw [h₂.gpr _ (by decide), hb₁]
    refine WP.mono (lane_wp he h₂.ctx hb₂ (r := r) (o := Layout.laneB K + p.n)
      (by rw [eLB]; omega) (by rw [eLB]; omega)) fun s₃ h₃ => ?_
    -- the variables stay
    have dv : ∀ {i : Nat}, i < 4 → ∀ {q : Region}, (∃ k < K + 1, q = ⟨at' (SA s₀) (Layout.laneA k + p.n), 16⟩ ∨
        q = ⟨at' (SA s₀) (Layout.laneB k + p.n), 16⟩) → Region.Disjoint ⟨vA s₀ i, 4⟩ q := fun {i} hi {q} hq => by
      obtain ⟨k, hk, rfl | rfl⟩ := hq
      · exact (adrs_var hn (k := k) (by omega) hi _).1.symm
      · exact (adrs_var hn (k := k) (by omega) hi _).2.symm
    have vv : ∀ i < 4, s₃.mem.readW (vA s₀ i) 32 = s.mem.readW (vA s₀ i) 32 := fun i hi => by
      rw [readW_frame h₃.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dv hi ⟨K, by omega, .inr rfl⟩),
        readW_frame h₂.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dv hi ⟨K, by omega, .inl rfl⟩),
        readW_frame h₁.frame (fun q hq => dv hi (by obtain ⟨k, hk, h⟩ := adrsR_mem hq; exact ⟨k, by omega, h⟩))]
    have v₁ := vv 1 (by decide)
    have v₀ := vv 0 (by decide)
    have v₁' : s₂.mem.readW (vA s₀ 1) 32 = s.mem.readW (vA s₀ 1) 32 := by
      rw [readW_frame h₂.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dv (by decide) ⟨K, by omega, .inl rfl⟩),
        readW_frame h₁.frame (fun q hq => dv (by decide) (by obtain ⟨k, hk, h⟩ := adrsR_mem hq; exact ⟨k, by omega, h⟩))]
    have v₀' : s₂.mem.readW (vA s₀ 0) 32 = s.mem.readW (vA s₀ 0) 32 := by
      rw [readW_frame h₂.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dv (by decide) ⟨K, by omega, .inl rfl⟩),
        readW_frame h₁.frame (fun q hq => dv (by decide) (by obtain ⟨k, hk, h⟩ := adrsR_mem hq; exact ⟨k, by omega, h⟩))]
    have u₁ : s₁.mem.readW (vA s₀ 1) 32 = s.mem.readW (vA s₀ 1) 32 :=
      readW_frame h₁.frame (fun q hq => dv (by decide) (by obtain ⟨k, hk, h⟩ := adrsR_mem hq; exact ⟨k, by omega, h⟩))
    have u₀ : s₁.mem.readW (vA s₀ 0) 32 = s.mem.readW (vA s₀ 0) 32 :=
      readW_frame h₁.frame (fun q hq => dv (by decide) (by obtain ⟨k, hk, h⟩ := adrsR_mem hq; exact ⟨k, by omega, h⟩))
    have eR : adrsR p.n (SA s₀) (K + 1) = adrsR p.n (SA s₀) K ++
        [⟨at' (SA s₀) (Layout.laneA K + p.n), 16⟩, ⟨at' (SA s₀) (Layout.laneB K + p.n), 16⟩] := by
      simp [adrsR, List.range_succ, List.flatMap_append]
    have dl : ∀ {k k' : Nat}, k < 4 → k' < 4 →
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k + p.n), 16⟩ ⟨at' (SA s₀) (Layout.laneB k' + p.n), 16⟩ := fun {k k'} _ _ => by
      rw [eLA, eLB]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    have dAA : ∀ {k k' : Nat}, k ≠ k' → k < 4 → k' < 4 →
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k + p.n), 16⟩ ⟨at' (SA s₀) (Layout.laneA k' + p.n), 16⟩ := fun {k k'} h _ _ => by
      rw [eLA, eLA]; exact Offset.disjoint _ (by rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> omega) (by omega) (by omega)
    have dBB : ∀ {k k' : Nat}, k ≠ k' → k < 4 → k' < 4 →
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneB k + p.n), 16⟩ ⟨at' (SA s₀) (Layout.laneB k' + p.n), 16⟩ := fun {k k'} h _ _ => by
      rw [eLB, eLB]; exact Offset.disjoint _ (by rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> omega) (by omega) (by omega)
    refine ⟨h₃.ctx, fun r' hr' => by rw [h₃.gpr _ hr', h₂.gpr _ hr', h₁.gpr _ hr'], ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [eR]
      exact ((h₁.frame.mono fun q hq => List.mem_append_left _ hq).trans
        (h₂.frame.mono fun q hq => by simp at hq; subst hq; simp)).trans (h₃.frame.mono fun q hq => by simp at hq; subst hq; simp)
    · rcases (show k < K ∨ k = K by omega) with h | rfl
      · rw [Proof.MlKem.bytesAt_frame h₃.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dl (by omega) (by omega)) (by decide),
          Proof.MlKem.bytesAt_frame h₂.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dAA (by omega) (by omega) (by omega)) (by decide),
          h₁.lA k h]
      · rw [Proof.MlKem.bytesAt_frame h₃.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dl (by omega) (by omega)) (by decide),
          h₂.bytes, hr₁, u₁, u₀]
    · rcases (show k < K ∨ k = K by omega) with h | rfl
      · rw [Proof.MlKem.bytesAt_frame h₃.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dBB (by omega) (by omega) (by omega)) (by decide),
          Proof.MlKem.bytesAt_frame h₂.frame (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact (dl (by omega) (by omega)).symm) (by decide),
          h₁.lB k h]
      · rw [h₃.bytes, h₂.gpr _ hr, hr₁, v₁', v₀']

end TL


/-! ## Word arithmetic -/

theorem shr_or_toNat (W1 W2 : BitVec 32) :
    ((W2 >>> 8) ||| (W1 * BitVec.ofNat 32 (2 ^ 24))).toNat = W2.toNat / 256 + (W1.toNat % 256) * 2 ^ 24 := by
  have h1 : (W1 * BitVec.ofNat 32 (2 ^ 24)).toNat = (W1.toNat % 256) <<< 24 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 24 % 2 ^ 32 = 2 ^ 24 by decide]
    rw [show (2 : Nat) ^ 32 = 256 * 2 ^ 24 by decide, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by have := W2.isLt; omega), Nat.shiftLeft_eq]
  omega

theorem and_mask_toNat (x : BitVec 32) {k : Nat} (hk : k ≤ 32) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; omega),
    Nat.and_two_pow_sub_one_eq_mod]

/-- The general shift of `nextIdx`: `(hi : lo) >> k`'s low word. -/
theorem shr_or_toNat' (lo hi : BitVec 32) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 31) :
    ((lo >>> k) ||| (hi * BitVec.ofNat 32 (2 ^ (32 - k)))).toNat = lo.toNat / 2 ^ k + (hi.toNat % 2 ^ k) * 2 ^ (32 - k) := by
  have e32 : (2 : Nat) ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have h1' : (hi * BitVec.ofNat 32 (2 ^ (32 - k))).toNat = (hi.toNat % 2 ^ k) <<< (32 - k) := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := 2 ^ (32 - k))
      (Nat.pow_lt_pow_right (by decide) (by omega)), e32, Nat.mul_mod_mul_right]
  have hl : lo.toNat / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← e32]; exact lo.isLt
  rw [BitVec.toNat_or, h1', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]
  omega


/-! ## The parameter sets' indices -/

/-- What `parseIdx` and `nextIdx` need of a parameter set. -/
structure IP (p : Params) : Prop where
  tl : p.treeIdxLen = 7 ∨ p.treeIdxLen = 8
  tl8 : p.treeIdxLen = 8 → p.h - p.h / p.d = 63
  tb32 : 32 ≤ p.h - p.h / p.d
  tb63 : p.h - p.h / p.d ≤ 63
  ll : p.leafIdxLen = 1 ∨ p.leafIdxLen = 2
  hp3 : 3 ≤ p.hp
  hp9 : p.hp ≤ 9
  hd : p.h / p.d = p.hp
  m : p.m = p.mdLen + p.treeIdxLen + p.leafIdxLen
  md8 : p.mdLen + 8 ≤ 64
  mdl : p.mdLen + p.treeIdxLen + 4 ≤ 64

theorem PSV.ip {p : Params} (hP : PSV p) : IP p := by
  rcases hP with (rfl | rfl | rfl) | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩

open VG.Proof.SlhDsa.X86_64.VerifyTop (os2ip_append os2ip_take toInt_eq os2ip_lt)

theorem split_mod (Q B e : Nat) (hB : B < 2 ^ 32) :
    (Q * 2 ^ 32 + B) % (2 ^ e * 2 ^ 32) = (Q % 2 ^ e) * 2 ^ 32 + B := by
  have hq := Nat.div_add_mod Q (2 ^ e)
  have hr := Nat.mod_lt Q (Nat.pow_pos (n := e) (show 0 < 2 by decide))
  have e1 : Q * 2 ^ 32 + B = 2 ^ e * 2 ^ 32 * (Q / 2 ^ e) + ((Q % 2 ^ e) * 2 ^ 32 + B) := by
    generalize Q / 2 ^ e = a at hq ⊢
    generalize Q % 2 ^ e = b at hq ⊢
    generalize 2 ^ e = N at hq ⊢
    subst hq
    grind
  rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  have : (Q % 2 ^ e + 1) * 2 ^ 32 ≤ 2 ^ e * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem hi_lo (A B : Nat) (hB : B < 2 ^ 32) : (A * 2 ^ 32 + B) / 2 ^ 32 = A ∧ (A * 2 ^ 32 + B) % 2 ^ 32 = B := by
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hB, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hB]


/-! ## `parseIdx` -/

section Parse
variable (p : Params)

/-- Its parts: the two words, the shift, and the rest. -/
abbrev pA : List Instr :=
  [.mov .eax (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oDigest + p.mdLen))), .bswap .eax,
    .mov .ecx (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oDigest + p.mdLen + 4))), .bswap .ecx]
abbrev pIf : List Instr :=
  if p.treeIdxLen < 8 then
    [.shift .shr .ecx 8, .mov .edx (.reg .eax), .imul3 .edx .edx (BitVec.ofNat 32 (2 ^ 24)), .alu .or .ecx (.reg .edx),
      .shift .shr .eax 8]
  else []
abbrev pB : List Instr :=
  [.alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ (p.h - p.h / p.d - 32) - 1))),
    .store (Impl.SlhDsa.X86.Shake.var 1) .eax, .store (Impl.SlhDsa.X86.Shake.var 0) .ecx,
    .mov .eax (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oDigest + p.mdLen + p.treeIdxLen))), .bswap .eax,
    .shift .shr .eax (32 - 8 * p.leafIdxLen), .alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ p.hp - 1))),
    .store (Impl.SlhDsa.X86.Shake.var 2) .eax]

theorem parse_eq : Impl.SlhDsa.X86.Shake.parseIdx p = pA p ++ (pIf p ++ pB p) := rfl

end Parse

/-- The variables' region of frame 3: variables 0 to 2. -/
abbrev varsR (s₀ : State) : Region := ⟨at' (SA s₀) 2784, 20⟩

theorem vA_eq (s₀ : State) (i : Nat) : vA s₀ i = at' (SA s₀) (2784 + 8 * i) := rfl

section ParseB
variable {p : Params} {s₀ : State} (he : Ent p s₀) (hI : IP p)
include he hI

theorem parseB_wp {t : State} (hc : Ctx p s₀ t) (hb : t.gpr .ebx = arg s₀ 7) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t', Ctx p s₀ t' → (∀ r, r ≠ .eax → t'.gpr r = t.gpr r) → Frame [varsR s₀] t.mem t'.mem →
      t'.mem.readW (vA s₀ 1) 32 = t.gpr .eax &&& BitVec.ofNat 32 (2 ^ (p.h - p.h / p.d - 32) - 1) →
      t'.mem.readW (vA s₀ 0) 32 = t.gpr .ecx →
      t'.mem.readW (vA s₀ 2) 32 = (bswap (t.mem.readW (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 32) >>>
        (32 - 8 * p.leafIdxLen)) &&& BitVec.ofNat 32 (2 ^ p.hp - 1) → WP isa (.block rest) t' Q) :
    WP isa (.block (pB p ++ rest)) t Q := by
  have eD : Layout.oDigest = 30304 := rfl
  have hmdl := hI.mdl
  have hll := hI.ll
  have ea : ∀ {u : State} {d : Nat}, u.gpr .ebx = arg s₀ 7 → d < 65536 → addr (u.gpr .ebx) d = at' (SA s₀) d :=
    fun h hd => by rw [h]; exact addr_scr he hd
  have vin : ∀ {u : State}, Ctx p s₀ u → ∀ i < 3, InRegions u.wr (vA s₀ i) 4 := fun h i hi => by
    rw [vA_eq]; exact in_scr he h (by omega)
  have vsub : ∀ i < 3, Region.Contains (varsR s₀) (vA s₀ i) 4 := fun i hi => by
    rw [vA_eq]; exact Offset.contains _ (by omega) (by omega) (by omega)
  simp only [List.cons_append, List.nil_append]
  refine wp_andi fun t₁ u₁ => ?_
  have hb₁ : t₁.gpr .ebx = arg s₀ 7 := by rw [u₁.other _ (by decide), hb]
  refine wp_stm (B := t₁.gpr .ebx) rfl (by rw [ea hb₁ (by decide), u₁.wr]; exact vin hc 1 (by decide)) fun t₂ u₂ => ?_
  refine wp_stm (B := t₂.gpr .ebx) rfl (by rw [u₂.gpr, ea hb₁ (by decide), u₂.wr, u₁.wr]; exact vin hc 0 (by decide))
    fun t₃ u₃ => ?_
  have hb₃ : t₃.gpr .ebx = arg s₀ 7 := by rw [u₃.gpr, u₂.gpr, hb₁]
  have hc₃ : Ctx p s₀ t₃ := by
    refine hc.step (rs := [varsR s₀]) (by rw [u₃.gpr, u₂.gpr, u₁.other _ (by decide)]) (by rw [u₃.rd, u₂.rd, u₁.rd])
      (by rw [u₃.wr, u₂.wr, u₁.wr]) ?_ fun q hq => ?_
    · rw [u₃.mem, u₂.gpr, ea hb₁ (by decide), u₂.mem, ea hb₁ (by decide), u₁.mem]
      exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (vsub 1 (by decide))).writeW
        (List.mem_singleton_self _) _ (vsub 0 (by decide))
    · simp only [List.mem_singleton] at hq; subst hq
      exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  have ed : addr (t₃.gpr .ebx) (Layout.oDigest + p.mdLen + p.treeIdxLen) =
      at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen) := ea hb₃ (by rw [eD]; omega)
  refine wp_ldm (B := t₃.gpr .ebx) rfl (by rw [ed]; exact in_scr' he hc₃ (by rw [eD]; omega)) fun t₄ u₄ => ?_
  refine wp_bswap fun t₅ u₅ => wp_shr (by rcases hll with h | h <;> rw [h] <;> decide) fun t₆ u₆ _ => ?_
  refine wp_andi fun t₇ u₇ => ?_
  have hb₇ : t₇.gpr .ebx = arg s₀ 7 := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), hb₃]
  refine wp_stm (B := t₇.gpr .ebx) rfl (by
      rw [ea hb₇ (by decide), u₇.wr, u₆.wr, u₅.wr, u₄.wr]; exact vin hc₃ 2 (by decide)) fun t₈ u₈ => ?_
  -- the digest's word is as at the start
  have dg : t₃.mem.readW (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 32 =
      t.mem.readW (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 32 := by
    rw [u₃.mem, u₂.gpr, ea hb₁ (by decide), u₂.mem, ea hb₁ (by decide), u₁.mem,
      Mem.readW_writeW_sep (Offset.sep _ (by rw [eD, eVar]; omega) (by rw [eD]; omega) (by rw [eVar]; omega)) (by decide),
      Mem.readW_writeW_sep (Offset.sep _ (by rw [eD, eVar]; omega) (by rw [eD]; omega) (by rw [eVar]; omega)) (by decide)]
  have hm₈ : t₈.mem = t₃.mem.writeW (vA s₀ 2) (t₇.gpr .eax) := by
    rw [u₈.mem, ea hb₇ (by decide), u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have hm₃ : t₃.mem = (t.mem.writeW (vA s₀ 1) (t₁.gpr .eax)).writeW (vA s₀ 0) (t₂.gpr .ecx) := by
    rw [u₃.mem, u₂.gpr, ea hb₁ (by decide), u₂.mem, ea hb₁ (by decide), u₁.mem]
  have sep : ∀ {i j : Nat}, i < 3 → j < 3 → i ≠ j → Mem.Sep (vA s₀ i) (32 / 8) (vA s₀ j) (32 / 8) :=
    fun {i j} hi hj h => by
      rw [vA_eq, vA_eq]
      exact Offset.sep _ (by rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> omega) (by omega) (by omega)
  refine k t₈ ?_ (fun r hr => ?_) ?_ ?_ ?_ ?_
  · refine hc₃.step (rs := [varsR s₀]) (by rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide)]) (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd])
      (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr]) ?_ fun q hq => ?_
    · rw [hm₈]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (vsub 2 (by decide))
    · simp only [List.mem_singleton] at hq; subst hq
      exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  · by_cases hx : r = .eax
    · exact absurd hx hr
    · rw [u₈.gpr, u₇.other _ hr, u₆.other _ hr, u₅.other _ hr, u₄.other _ hr, u₃.gpr, u₂.gpr, u₁.other _ hr]
  · rw [hm₈, hm₃]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (vsub 1 (by decide))).writeW
      (List.mem_singleton_self _) _ (vsub 0 (by decide))).writeW (List.mem_singleton_self _) _ (vsub 2 (by decide))
  · rw [hm₈, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), hm₃,
      Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32, u₁.gpr]
  · rw [hm₈, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), hm₃,
      Mem.readW_writeW_self32, u₂.gpr, u₁.other _ (by decide)]
  · rw [hm₈, Mem.readW_writeW_self32, u₇.gpr, u₆.gpr, u₅.gpr, u₄.gpr, ed, dg]

end ParseB


/-! ## `idx_tree` and `idx_leaf` -/

section
variable (p : Params) (s₀ : State)

/-- `idx_tree` and `idx_leaf` of the digest. -/
def tOf : Nat := (splitDigest p (digOf p s₀)).2.1
def lOf : Nat := (splitDigest p (digOf p s₀)).2.2

end

section ParseV
variable {p : Params} {s₀ : State} (he : Ent p s₀)

theorem bswap_at (m : Mem) (S : Addr) (o : Nat) :
    (bswap (m.readW (at' S o) 32)).toNat = Spec.Rsa.os2ip (bytesAt m (at' S o) 4) := bswap_read m _

theorem at_add (S : Addr) (o d : Nat) : at' S o + BitVec.ofNat 64 d = at' S (o + d) := by
  show S + BitVec.ofNat 64 o + BitVec.ofNat 64 d = S + BitVec.ofNat 64 (o + d)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The digest's eight bytes after `md`, as two big-endian words. -/
theorem os8 (m : Mem) (S : Addr) (o : Nat) :
    Spec.Rsa.os2ip (bytesAt m (at' S o) 8) = Spec.Rsa.os2ip (bytesAt m (at' S o) 4) * 2 ^ 32 +
      Spec.Rsa.os2ip (bytesAt m (at' S (o + 4)) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, Proof.MlKem.bytesAt_add, os2ip_append, bytesAt_len, at_add]

include he in
/-- Stores to frame 3's variables keep `KC`. -/
theorem parse_kc {s t' : State} (hk : KC p s₀ s) (hc' : Ctx p s₀ t') (hb : t'.gpr .ebx = s.gpr .ebx)
    (hs : t'.gpr .esp = s.gpr .esp) (hf : Frame [varsR s₀] s.mem t'.mem) : KC p s₀ t' := by
  have hn := he.ps.n32
  refine hk.step hn hb hs (by rw [hc'.rd, hk.ctx.rd]) (by rw [hc'.wr, hk.ctx.wr]) hf (fun r hr => ?_) fun r hr o l h => ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
  · simp only [List.mem_singleton] at hr; subst hr
    have hl := h.le hn
    rcases h with h | h
    · rcases h with h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;> exact Offset.disjoint _ (by omega) (by omega) (by omega)
    · exact Offset.disjoint _ (by omega) (by omega) (by omega)

include he in
theorem parse_wp (hP : PSV p) {s : State} (hk : KC p s₀ s)
    (hd : bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t', KC p s₀ t' → (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t'.gpr r = s.gpr r) →
      Frame [varsR s₀] s.mem t'.mem →
      t'.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (tOf p s₀ % 2 ^ 32) →
      t'.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (tOf p s₀ / 2 ^ 32) →
      t'.mem.readW (vA s₀ 2) 32 = BitVec.ofNat 32 (lOf p s₀) → WP isa (.block rest) t' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Shake.parseIdx p ++ rest)) s Q := by
  have hI := hP.ip
  have eD : Layout.oDigest = 30304 := rfl
  have hmdl := hI.mdl
  have hm8 := hI.md8
  have hmm := hI.m
  have htb := hI.tb32
  have htb' := hI.tb63
  have hn := hP.n32
  have hb := hk.bx
  have hc := hk.ctx
  rw [parse_eq, List.append_assoc, List.append_assoc]
  have ea : ∀ {u : State} {d : Nat}, u.gpr .ebx = arg s₀ 7 → d < 65536 → addr (u.gpr .ebx) d = at' (SA s₀) d :=
    fun h hd => by rw [h]; exact addr_scr he hd
  simp only [pA, List.cons_append, List.nil_append]
  refine wp_ldm (B := s.gpr .ebx) rfl (by rw [ea hb (by rw [eD]; omega)]; exact in_scr' he hc (by rw [eD]; omega))
    fun t₁ u₁ => wp_bswap fun t₂ u₂ => ?_
  have hb₂ : t₂.gpr .ebx = arg s₀ 7 := by rw [u₂.other _ (by decide), u₁.other _ (by decide), hb]
  refine wp_ldm (B := t₂.gpr .ebx) rfl (by
      rw [ea hb₂ (by rw [eD]; omega), u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact in_scr' he hc (by rw [eD]; omega))
    fun t₃ u₃ => wp_bswap fun t₄ u₄ => ?_
  have hm₄ : t₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hc₄ : Ctx p s₀ t₄ := hc.regs (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
    u₁.other _ (by decide)]) (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]) hm₄
  have hb₄ : t₄.gpr .ebx = arg s₀ 7 := by rw [u₄.other _ (by decide), u₃.other _ (by decide), hb₂]
  -- the words
  obtain W1 : (t₄.gpr .eax).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 4) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, ea hb (by rw [eD]; omega), bswap_at]
  obtain W2 : (t₄.gpr .ecx).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen + 4)) 4) := by
    rw [u₄.gpr, u₃.gpr, ea hb₂ (by rw [eD]; omega), u₂.mem, u₁.mem, bswap_at]
  -- the spec's values
  have D1 : (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 8).take p.treeIdxLen =
      ((digOf p s₀).drop p.mdLen).take p.treeIdxLen := by
    rw [← hd, bytesAt_drop_take _ _ (by omega), at_add, bytesAt_take' _ _ (by rcases hI.tl with h | h <;> omega)]
  have D2 : (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 4).take p.leafIdxLen =
      ((digOf p s₀).drop (p.mdLen + p.treeIdxLen)).take p.leafIdxLen := by
    rw [← hd, bytesAt_drop_take _ _ (by omega), at_add, bytesAt_take' _ _ (by rcases hI.ll with h | h <;> omega),
      Nat.add_assoc]
  have eT : tOf p s₀ = Spec.Rsa.os2ip ((bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 8).take p.treeIdxLen) %
      2 ^ (p.h - p.h / p.d) := by
    simp only [tOf, splitDigest, toInt_eq, List.take_take, Nat.min_self, D1]
  have eL : lOf p s₀ = Spec.Rsa.os2ip ((bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 4).take
      p.leafIdxLen) % 2 ^ p.hp := by
    simp only [lOf, splitDigest, toInt_eq, List.take_take, Nat.min_self, D2, hI.hd]
  have e8 := os8 s.mem (SA s₀) (Layout.oDigest + p.mdLen)
  have l1 := os2ip_lt (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 4)
  have l2 := os2ip_lt (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen + 4)) 4)
  rw [bytesAt_len] at l1 l2
  have p32 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
  rw [p32] at l1 l2
  have etb : 2 ^ (p.h - p.h / p.d) = 2 ^ (p.h - p.h / p.d - 32) * 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  -- the leaf index
  have eW3 : ∀ (u : State), u.mem = s.mem →
      ((bswap (u.mem.readW (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 32) >>> (32 - 8 * p.leafIdxLen)) &&&
        BitVec.ofNat 32 (2 ^ p.hp - 1)) = BitVec.ofNat 32 (lOf p s₀) := fun u hu => by
    apply Proof.MlKem.X86.eq_ofNat_of_toNat
    rw [and_mask_toNat _ (by have := hI.hp9; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hu, bswap_at,
      eL, ← os2ip_take, bytesAt_len]
    congr 2
    rcases hI.ll with h | h <;> rw [h] <;> rfl
  by_cases htl : p.treeIdxLen < 8
  · have h7 : p.treeIdxLen = 7 := by rcases hI.tl with h | h <;> omega
    simp only [pIf, htl, ↓reduceIte, List.cons_append, List.nil_append]
    refine wp_shr (by decide) fun t₅ u₅ _ => wp_mov fun t₆ u₆ => wp_imul3 fun t₇ u₇ => wp_or fun t₈ u₈ => ?_
    refine wp_shr (by decide) fun t₉ u₉ _ => ?_
    have hm₉ : t₉.mem = s.mem := by rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, hm₄]
    have hb₉ : t₉.gpr .ebx = arg s₀ 7 := by
      rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.other _ (by decide), hb₄]
    have hc₉ : Ctx p s₀ t₉ := hc₄.regs (by rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide)]) (by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd])
      (by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr]) (by rw [hm₉, hm₄])
    have eax₉ : t₉.gpr .eax = t₄.gpr .eax >>> 8 := by
      rw [u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide)]
    have ecx₉ : t₉.gpr .ecx = (t₄.gpr .ecx >>> 8) ||| (t₄.gpr .eax * BitVec.ofNat 32 (2 ^ 24)) := by
      rw [u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr,
        u₅.other _ (by decide)]
    -- `idx_tree`, from the eight bytes shifted
    have eT7 : tOf p s₀ = ((t₄.gpr .eax).toNat / 256 % 2 ^ (p.h - p.h / p.d - 32)) * 2 ^ 32 +
        ((t₄.gpr .ecx).toNat / 256 + (t₄.gpr .eax).toNat % 256 * 2 ^ 24) := by
      rw [eT, h7, ← os2ip_take, bytesAt_len, e8, ← W1, ← W2, etb]
      rw [show (256 : Nat) ^ (8 - 7) = 256 from rfl,
        show ((t₄.gpr .eax).toNat * 2 ^ 32 + (t₄.gpr .ecx).toNat) / 256 = (t₄.gpr .eax).toNat / 256 * 2 ^ 32 +
          ((t₄.gpr .ecx).toNat / 256 + (t₄.gpr .eax).toNat % 256 * 2 ^ 24) by
          have := (t₄.gpr .ecx).isLt; omega]
      exact split_mod _ _ _ (by have := (t₄.gpr .ecx).isLt; have := (t₄.gpr .eax).isLt; omega)
    have hB : (t₄.gpr .ecx).toNat / 256 + (t₄.gpr .eax).toNat % 256 * 2 ^ 24 < 2 ^ 32 := by
      have := (t₄.gpr .ecx).isLt; omega
    have g₉ : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t₉.gpr r = s.gpr r := fun r h1 h2 h3 => by
      rw [u₉.other _ h1, u₈.other _ h2, u₇.other _ h3, u₆.other _ h3, u₅.other _ h2, u₄.other _ h2, u₃.other _ h2,
        u₂.other _ h1, u₁.other _ h1]
    refine parseB_wp he hI hc₉ hb₉ fun t' hc' hg' hf' v1 v0 v2 => k t' ?_ (fun r h1 h2 h3 => by rw [hg' r h1, g₉ r h1 h2 h3])
      (by rw [← hm₉]; exact hf') ?_ ?_ ?_
    · exact parse_kc he hk hc' (by rw [hg' _ (by decide), g₉ _ (by decide) (by decide) (by decide)])
        (by rw [hg' _ (by decide), g₉ _ (by decide) (by decide) (by decide)]) (by rw [← hm₉]; exact hf')
    · rw [v0, ecx₉]
      apply Proof.MlKem.X86.eq_ofNat_of_toNat
      rw [shr_or_toNat, eT7, (hi_lo _ _ hB).2]
    · rw [v1, eax₉]
      apply Proof.MlKem.X86.eq_ofNat_of_toNat
      rw [and_mask_toNat _ (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, eT7, (hi_lo _ _ hB).1]
    · rw [v2, eW3 t₉ hm₉]
  · have h8 : p.treeIdxLen = 8 := by rcases hI.tl with h | h <;> omega
    simp only [pIf, htl, ↓reduceIte, List.nil_append]
    have eT8 : tOf p s₀ = ((t₄.gpr .eax).toNat % 2 ^ (p.h - p.h / p.d - 32)) * 2 ^ 32 + (t₄.gpr .ecx).toNat := by
      rw [eT, h8, List.take_of_length_le (by rw [bytesAt_len]), e8, ← W1, ← W2, etb]
      exact split_mod _ _ _ (t₄.gpr .ecx).isLt
    have g₄ : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t₄.gpr r = s.gpr r := fun r h1 h2 _ => by
      rw [u₄.other _ h2, u₃.other _ h2, u₂.other _ h1, u₁.other _ h1]
    refine parseB_wp he hI hc₄ hb₄ fun t' hc' hg' hf' v1 v0 v2 => k t' ?_ (fun r h1 h2 h3 => by rw [hg' r h1, g₄ r h1 h2 h3])
      (by rw [← hm₄]; exact hf') ?_ ?_ ?_
    · exact parse_kc he hk hc' (by rw [hg' _ (by decide), g₄ _ (by decide) (by decide) (by decide)])
        (by rw [hg' _ (by decide), g₄ _ (by decide) (by decide) (by decide)]) (by rw [← hm₄]; exact hf')
    · rw [v0]
      apply Proof.MlKem.X86.eq_ofNat_of_toNat
      rw [eT8, (hi_lo _ _ (t₄.gpr .ecx).isLt).2]
    · rw [v1]
      apply Proof.MlKem.X86.eq_ofNat_of_toNat
      rw [and_mask_toNat _ (by omega), eT8, (hi_lo _ _ (t₄.gpr .ecx).isLt).1]
    · rw [v2, eW3 t₄ hm₄]

end ParseV


/-! ## `nextIdx` -/

theorem PSV.hp {p : Params} (hP : PSV p) : p.hp = 9 ∨ p.hp = 3 ∨ p.hp = 8 := by
  rcases hP with (rfl | rfl | rfl) | rfl <;> decide

theorem next_arith {T hp : Nat} (hT : T < 2 ^ 64) (hh : hp = 9 ∨ hp = 3 ∨ hp = 8) :
    (T % 2 ^ 32) / 2 ^ hp + (T / 2 ^ 32 % 2 ^ hp) * 2 ^ (32 - hp) = (T >>> hp) % 2 ^ 32 ∧
      (T / 2 ^ 32) / 2 ^ hp = (T >>> hp) / 2 ^ 32 ∧ (T % 2 ^ 32) % 2 ^ hp = T % 2 ^ hp := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases hh with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega

section Next
variable {p : Params} {s₀ : State} (he : Ent p s₀)
include he

theorem next_wp (hP : PSV p) {s : State} (hk : KC p s₀ s) {T : Nat} (hT : T < 2 ^ 64)
    (v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (T % 2 ^ 32))
    (v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (T / 2 ^ 32)) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t', KC p s₀ t' → (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t'.gpr r = s.gpr r) →
      Frame [varsR s₀] s.mem t'.mem →
      t'.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 ((T >>> p.hp) % 2 ^ 32) →
      t'.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 ((T >>> p.hp) / 2 ^ 32) →
      t'.mem.readW (vA s₀ 2) 32 = BitVec.ofNat 32 (T % 2 ^ p.hp) → WP isa (.block rest) t' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Shake.nextIdx p ++ rest)) s Q := by
  have hh := hP.hp
  have hp1 : 1 ≤ p.hp ∧ p.hp ≤ 31 := by omega
  have hb := hk.bx
  have hc := hk.ctx
  have ea : ∀ {u : State} {i : Nat}, u.gpr .ebx = arg s₀ 7 → i < 3 → addr (u.gpr .ebx) (Layout.oVar 3 i) = vA s₀ i :=
    fun h hi => by rw [h]; exact addr_scr he (by rw [eVar]; omega)
  have vin : ∀ {u : State}, Ctx p s₀ u → ∀ i < 3, InRegions u.wr (vA s₀ i) 4 := fun h i hi => by
    rw [vA_eq]; exact in_scr he h (by omega)
  have vin' : ∀ {u : State}, Ctx p s₀ u → ∀ i < 3, InRegions (u.rd ++ u.wr) (vA s₀ i) 4 := fun h i hi => by
    rw [vA_eq]; exact in_scr' he h (by omega)
  have vsub : ∀ i < 3, Region.Contains (varsR s₀) (vA s₀ i) 4 := fun i hi => by
    rw [vA_eq]; exact Offset.contains _ (by omega) (by omega) (by omega)
  have sep : ∀ {i j : Nat}, i < 3 → j < 3 → i ≠ j → Mem.Sep (vA s₀ i) (32 / 8) (vA s₀ j) (32 / 8) :=
    fun {i j} hi hj h => by
      rw [vA_eq, vA_eq]
      exact Offset.sep _ (by rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> omega) (by omega) (by omega)
  simp only [Impl.SlhDsa.X86.Shake.nextIdx, Impl.SlhDsa.X86.Shake.var, List.cons_append, List.nil_append]
  refine wp_ldm (B := s.gpr .ebx) rfl (by rw [ea hb (by decide)]; exact vin' hc 0 (by decide)) fun t₁ u₁ => ?_
  refine wp_mov fun t₂ u₂ => wp_andi fun t₃ u₃ => ?_
  have hb₃ : t₃.gpr .ebx = arg s₀ 7 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb]
  have w₃ : t₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  have r₃ : t₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  refine wp_stm (B := t₃.gpr .ebx) rfl (by rw [ea hb₃ (by decide), w₃]; exact vin hc 2 (by decide)) fun t₄ u₄ => ?_
  refine wp_shr hp1 fun t₅ u₅ _ => ?_
  have hb₅ : t₅.gpr .ebx = arg s₀ 7 := by rw [u₅.other _ (by decide), u₄.gpr, hb₃]
  have in1 : InRegions (t₅.rd ++ t₅.wr) (addr (t₅.gpr .ebx) (Layout.oVar 3 1)) 4 := by
    rw [ea hb₅ (by decide), u₅.rd, u₅.wr, u₄.rd, u₄.wr, r₃, w₃]; exact vin' hc 1 (by decide)
  refine wp_ldm (B := t₅.gpr .ebx) rfl in1 fun t₆ u₆ => ?_
  refine wp_mov fun t₇ u₇ => wp_imul3 fun t₈ u₈ => wp_or fun t₉ u₉ => ?_
  have hb₉ : t₉.gpr .ebx = arg s₀ 7 := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), hb₅]
  have w₉ : t₉.wr = s.wr := by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w₃]
  have r₉ : t₉.rd = s.rd := by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, r₃]
  refine wp_stm (B := t₉.gpr .ebx) rfl (by rw [ea hb₉ (by decide), w₉]; exact vin hc 0 (by decide)) fun t₁₀ u₁₀ => ?_
  refine wp_shr hp1 fun t₁₁ u₁₁ _ => ?_
  have hb₁₁ : t₁₁.gpr .ebx = arg s₀ 7 := by rw [u₁₁.other _ (by decide), u₁₀.gpr, hb₉]
  refine wp_stm (B := t₁₁.gpr .ebx) rfl (by rw [ea hb₁₁ (by decide), u₁₁.wr, u₁₀.wr, w₉]; exact vin hc 1 (by decide))
    fun t₁₂ u₁₂ => ?_
  -- memory
  have m₄ : t₄.mem = s.mem.writeW (vA s₀ 2) (t₃.gpr .ecx) := by rw [u₄.mem, ea hb₃ (by decide), u₃.mem, u₂.mem, u₁.mem]
  have m₁₀ : t₁₀.mem = t₄.mem.writeW (vA s₀ 0) (t₉.gpr .eax) := by
    rw [u₁₀.mem, ea hb₉ (by decide), u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem]
  have m₁₂ : t₁₂.mem = t₁₀.mem.writeW (vA s₀ 1) (t₁₁.gpr .ecx) := by rw [u₁₂.mem, ea hb₁₁ (by decide), u₁₁.mem]
  have hv1 : t₆.gpr .ecx = BitVec.ofNat 32 (T / 2 ^ 32) := by
    rw [u₆.gpr, ea hb₅ (by decide), u₅.mem, m₄, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), v1]
  have hv0 : t₁.gpr .eax = BitVec.ofNat 32 (T % 2 ^ 32) := by rw [u₁.gpr, ea hb (by decide), v0]
  obtain ⟨a1, a2, a3⟩ := next_arith hT hh
  have tl : (T % 2 ^ 32) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have th : T / 2 ^ 32 < 2 ^ 32 := by omega
  have fr : Frame [varsR s₀] s.mem t₁₂.mem := by
    rw [m₁₂, m₁₀, m₄]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (vsub 2 (by decide))).writeW
      (List.mem_singleton_self _) _ (vsub 0 (by decide))).writeW (List.mem_singleton_self _) _ (vsub 1 (by decide))
  have g : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t₁₂.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [u₁₂.gpr, u₁₁.other _ h2, u₁₀.gpr, u₉.other _ h1, u₈.other _ h3, u₇.other _ h3, u₆.other _ h2, u₅.other _ h1,
      u₄.gpr, u₃.other _ h2, u₂.other _ h2, u₁.other _ h1]
  refine k t₁₂ (parse_kc he hk ⟨?_, ?_, ?_, ?_⟩ (g _ (by decide) (by decide) (by decide))
      (g _ (by decide) (by decide) (by decide)) fr) g fr ?_ ?_ ?_
  · rw [g _ (by decide) (by decide) (by decide), hc.sp]
  · rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, r₉, hc.rd]
  · rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, w₉, hc.wr]
  · exact hc.fr.trans (fr.sub fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩)
  · rw [m₁₂, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), m₁₀, Mem.readW_writeW_self32,
      u₉.gpr, u₈.gpr, u₇.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr,
      u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), hv0, hv1]
    apply Proof.MlKem.X86.eq_ofNat_of_toNat
    rw [shr_or_toNat' _ _ hp1.1 hp1.2, toNat_ofNat_lt (by omega), toNat_ofNat_lt th, a1]
  · rw [m₁₂, Mem.readW_writeW_self32, u₁₁.gpr, u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), hv1]
    apply Proof.MlKem.X86.eq_ofNat_of_toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt th, a2]
  · rw [m₁₂, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), m₁₀,
      Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), m₄, Mem.readW_writeW_self32,
      u₃.gpr, u₂.gpr, hv0]
    apply Proof.MlKem.X86.eq_ofNat_of_toNat
    rw [and_mask_toNat _ (by omega), toNat_ofNat_lt tl, a3]

end Next


/-! ## The comparison with `PK.root` -/

theorem or_eq_zero (x y : BitVec 32) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (fun z => z.getLsbD i) h <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

theorem xor_eq_zero (x y : BitVec 32) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun z => z.getLsbD i) h; simp at this; exact this
  · rintro rfl; simp

theorem word_ext {x y : BitVec 32} (h : ∀ i < 4, x.extractLsb' (8 * i) 8 = y.extractLsb' (8 * i) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (fun z => z.getLsbD (j % 8)) (h (j / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show j % 8 < 8 by omega, decide_true, Bool.true_and] at this
  rwa [show 8 * (j / 8) + j % 8 = j by omega] at this

/-- `4W` bytes are equal if and only if their words are. -/
theorem words_iff (m : Mem) (A B : Addr) (W : Nat) :
    bytesAt m A (4 * W) = bytesAt m B (4 * W) ↔
      ∀ w < W, m.readW (A + BitVec.ofNat 64 (4 * w)) 32 = m.readW (B + BitVec.ofNat 64 (4 * w)) 32 := by
  have hb : ∀ (X : Addr) q, m (X + BitVec.ofNat 64 q) =
      (m.readW (X + BitVec.ofNat 64 (4 * (q / 4))) 32).extractLsb' (8 * (q % 4)) 8 := fun X q => by
    rw [← Mem.readW_byte _ _ (by omega), BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * (q / 4) + q % 4 = q by omega]
  constructor
  · intro h w hw
    refine word_ext fun i hi => ?_
    have e := congrArg (fun l => l.getD (4 * w + i) 0) h
    simp only [bytesAt_getD m _ (show 4 * w + i < 4 * W by omega)] at e
    rw [hb A, hb B, show (4 * w + i) / 4 = w by omega, show (4 * w + i) % 4 = i by omega] at e
    exact e
  · intro h
    exact bytesAt_ext fun q hq => by rw [hb A, hb B, h _ (by omega)]


/-- The comparison of the root with `PK.root`. -/
abbrev cmpI (p : Params) : List Instr :=
  .mov .eax (.imm 0) :: ((List.range (p.n / 4)).flatMap (fun w =>
    [.mov .ecx (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oMsg + 4 * w))),
      .alu .xor .ecx (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oPkRoot + 4 * w))), .alu .or .eax (.reg .ecx)]) ++
    [.alu .test .eax (.reg .eax)])

section Cmp
variable {p : Params} {s₀ : State} (he : Ent p s₀)
include he

theorem cmp_wp {s : State} (hk : KC p s₀ s) :
    WP isa (.block (cmpI p)) s fun t => KC p s₀ t ∧ t.mem = s.mem ∧
      (∀ r, r ≠ .eax → r ≠ .ecx → t.gpr r = s.gpr r) ∧
      t.zf = some (decide (bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n =
        bytesAt s.mem (at' (SA s₀) Layout.oPkRoot) p.n)) := by
  have hn := he.ps.n32
  have hn4 := he.ps.n4
  have eM : Layout.oMsg = 30496 := rfl
  have eR : Layout.oPkRoot = 3264 := rfl
  have hb := hk.bx
  have hc := hk.ctx
  refine wp_movi fun t₁ u₁ => ?_
  let Inv : Nat → State → Prop := fun k t => (∀ r, r ≠ .eax → r ≠ .ecx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
    t.rd = s.rd ∧ t.wr = s.wr ∧ (t.gpr .eax = 0 ↔ ∀ w < k, s.mem.readW (at' (SA s₀) Layout.oMsg + BitVec.ofNat 64 (4 * w)) 32 =
      s.mem.readW (at' (SA s₀) Layout.oPkRoot + BitVec.ofNat 64 (4 * w)) 32)
  have ea : ∀ {u : State} {d : Nat}, u.gpr .ebx = arg s₀ 7 → d < 65536 → addr (u.gpr .ebx) d = at' (SA s₀) d :=
    fun h hd => by rw [h]; exact addr_scr he hd
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) Inv (fun k t hk' h => ?_) (p.n / 4) (Nat.le_refl _) t₁
    ⟨fun r h1 _ => u₁.other _ h1, u₁.mem, u₁.rd, u₁.wr, by simp [u₁.gpr]⟩) fun t ⟨g, m, rd, wr, z⟩ => ?_
  · obtain ⟨g, m, rd, wr, z⟩ := h
    have hbt : t.gpr .ebx = arg s₀ 7 := by rw [g _ (by decide) (by decide), hb]
    have hct : Ctx p s₀ t := hc.regs (by rw [g _ (by decide) (by decide)]) rd wr m
    refine wp_ldm (B := t.gpr .ebx) rfl (by rw [ea hbt (by rw [eM]; omega)]; exact in_scr' he hct (by rw [eM]; omega))
      fun t₂ u₂ => ?_
    refine wp_xorm (B := t₂.gpr .ebx) rfl (by
      rw [u₂.other _ (by decide), ea hbt (by rw [eR]; omega), u₂.rd, u₂.wr]; exact in_scr' he hct (by rw [eR]; omega))
      fun t₃ u₃ => wp_or fun t₄ u₄ => WP.block_nil ⟨fun r h1 h2 => by
        rw [u₄.other _ h1, u₃.other _ h2, u₂.other _ h2, g r h1 h2], by rw [u₄.mem, u₃.mem, u₂.mem, m],
        by rw [u₄.rd, u₃.rd, u₂.rd, rd], by rw [u₄.wr, u₃.wr, u₂.wr, wr], ?_⟩
    rw [u₄.gpr, u₃.other _ (by decide), u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₂.mem, u₂.other _ (by decide),
      ea hbt (by rw [eM]; omega), ea hbt (by rw [eR]; omega), m, or_eq_zero, xor_eq_zero, z]
    rw [show at' (SA s₀) (Layout.oMsg + 4 * k) = at' (SA s₀) Layout.oMsg + BitVec.ofNat 64 (4 * k) from
      (at_add _ _ _).symm, show at' (SA s₀) (Layout.oPkRoot + 4 * k) = at' (SA s₀) Layout.oPkRoot + BitVec.ofNat 64 (4 * k)
      from (at_add _ _ _).symm]
    constructor
    · rintro ⟨h1, h2⟩ w hw
      rcases (show w < k ∨ w = k by omega) with h | rfl
      · exact h1 w h
      · exact h2
    · intro h; exact ⟨fun w hw => h w (by omega), h k (by omega)⟩
  · refine wp_test fun t' u' hz => WP.block_nil ⟨?_, by rw [u'.mem, m], fun r h1 h2 => by rw [u'.gpr, g r h1 h2], ?_⟩
    · exact hk.regs (by rw [u'.gpr, g _ (by decide) (by decide)]) (by rw [u'.gpr, g _ (by decide) (by decide)])
        (by rw [u'.rd, rd]) (by rw [u'.wr, wr]) (by rw [u'.mem, m])
    · rw [hz, BitVec.and_self]
      congr 1
      have e4 : 4 * (p.n / 4) = p.n := by omega
      have := words_iff s.mem (at' (SA s₀) Layout.oMsg) (at' (SA s₀) Layout.oPkRoot) (p.n / 4)
      rw [e4] at this
      by_cases h0 : t.gpr .eax = 0
      · rw [h0, decide_eq_true (this.mpr (z.mp h0))]; rfl
      · rw [decide_eq_false fun h => h0 (z.mpr (this.mp h))]
        exact beq_eq_false_iff_ne.mpr h0

end Cmp

end VG.Proof.SlhDsa.X86.VerifyTop
