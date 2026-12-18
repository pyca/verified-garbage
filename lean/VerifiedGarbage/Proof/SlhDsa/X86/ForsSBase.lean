module

public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA on x86 (32-bit): `forsSign`, the parameter sets and code fragments

The parameter sets the proof of `forsSign` (`Impl/SlhDsa/X86/Fors.lean`)
covers (`PSet`) and the facts it uses of them (`PF`); the bytes of words
written to memory (`wW_at`, `wW_ne`, `bytes_bswap`); the accesses of
`scratch` at offsets (`in_scr`, `addr_scr`); and the weakest preconditions
of the code fragments `forsSign` is built of, a block followed by any rest
(`setField_wp`, `copy_wp`, `flatMap_wp`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords)

/-! ## The parameter sets -/

/-- The parameter sets `forsSign` is proven for. -/
def PSet (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- What the proof uses of the parameter sets. -/
structure PF (p : Params) : Prop where
  fam : Proof.SlhDsa.Fam7 p
  n : p.n = 16 ∨ p.n = 32
  a6 : 6 ≤ p.a
  a14 : p.a ≤ 14
  k1 : 1 ≤ p.k
  k33 : p.k ≤ 33
  ka : p.k * p.a ≤ 308
  sig : p.k * ((p.a + 1) * p.n) ≤ 10560
  kn : p.k * p.n ≤ 704
  k2a : p.k * 2 ^ p.a ≤ 2 ^ 19
  s : Impl.SlhDsa.X86.Fors.s p.a = p.a ∨ (Impl.SlhDsa.X86.Fors.s p.a = 9 ∧ 12 ≤ p.a)
  top : (2 ^ (p.a - Impl.SlhDsa.X86.Fors.s p.a) + 8) * p.n ≤ 32 * Layout.nodeSlots
  rf : 2 ^ (p.a - Impl.SlhDsa.X86.Fors.s p.a) * p.n ≤ 1024

theorem PSet.pf {p : Params} (h : PSet p) : PF p := by
  rcases h with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩ <;> first | exact .inl rfl | exact .inr rfl

/-! ## Words in memory -/

/-- Byte `i < 4` of a word written at `a`. -/
theorem wW_at (m : Mem) (a : Addr) (v : BitVec 32) {i : Nat} (hi : i < 4) :
    (m.writeW a v) (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  simp only [Mem.writeW, Mem.write, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega_using [hi]), ite_eq_left (by omega_using [hi])]
  rfl

/-- A byte apart from a word written. -/
theorem wW_out (m : Mem) {a x : Addr} (v : BitVec 32) (h : ¬ (x - a).toNat < 4) : (m.writeW a v) x = m x := by
  simp only [Mem.writeW, Mem.write]
  rw [ite_eq_right h]

/-- A byte at an offset of `A` apart from a word written at another. -/
theorem wW_ne (m : Mem) (A : Addr) (v : BitVec 32) {d q : Nat} (h : q < d ∨ d + 4 ≤ q) (hd : d + 4 ≤ 2 ^ 64)
    (hq : q < 2 ^ 64) : (m.writeW (A + BitVec.ofNat 64 d) v) (A + BitVec.ofNat 64 q) = m (A + BitVec.ofNat 64 q) := by
  refine wW_out m v ?_
  rw [Offset.lt_iff _ _ hd, Mem.sub_ofNat_toNat A hq]
  omega_using [h]

theorem bswap_bit (v : BitVec 32) {k j : Nat} (hk : k < 4) (hj : j < 8) :
    (bswap v).getLsbD (8 * k + j) = v.getLsbD (8 * (3 - k) + j) := by
  unfold bswap
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals first | omega_arith | (rw [decide_eq_true (by omega_arith), Bool.true_and]; congr 1; omega_arith)

/-- Byte `i` of `bswap x`, as `toByte` writes byte `i` of `x`. -/
theorem bswap_byte (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (bswap x).extractLsb' (8 * i) 8 = BitVec.ofNat 8 (x.toNat / 256 ^ (3 - i)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [show (256 : Nat) ^ (3 - i) = 2 ^ (8 * (3 - i)) by rw [Nat.pow_mul]]
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, bswap_bit x hi hj, Nat.testBit_div_two_pow, Nat.add_comm j]
  rfl

/-- The four bytes of `bswap x` written at `a`: `toByte x 4`. -/
theorem bytes_bswap (m : Mem) (a : Addr) (x : BitVec 32) :
    bytesAt (m.writeW a (bswap x)) a 4 = toByte x.toNat 4 := by
  simp only [bytesAt, toByte]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [wW_at _ _ _ hi', bswap_byte x hi']

/-- A word copied: byte `i` of the word read at `b`. -/
theorem wW_read (m m' : Mem) (a b : Addr) {i : Nat} (hi : i < 4) :
    (m.writeW a (m'.readW b 32)) (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i) := by
  rw [wW_at _ _ _ hi, ← Mem.readW_byte m' b hi]

/-! ## `scratch` -/

/-- `scratch` and the 32-bit pointers to it. -/
theorem addr_scr {S : BitVec 32} (fit : S.toNat + 65536 ≤ 2 ^ 32) {d : Nat} (hd : d < 65536) :
    addr S d = at' (S.setWidth 64) d :=
  Proof.MlKem.X86.ea_off (by omega_using [fit, hd])

theorem in_scr {wr : List Region} {S : BitVec 32} (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ wr)
    (fit : S.toNat + 65536 ≤ 2 ^ 32) {d n : Nat} (h : d + n ≤ 65536) (hn : 0 < n) : InRegions wr (addr S d) n :=
  ⟨_, hw, by rw [addr_scr fit (by omega_using [h, hn])]; exact Offset.contains_base _ (by simp only [scratchLen]; omega_using [h]) (by omega_using [h])⟩

/-- `[X + k]` of a 32-bit pointer `X`, where nothing wraps. -/
theorem addr_add {X : BitVec 32} {d e : Nat} (h : X.toNat + d + e < 2 ^ 32) :
    addr X (d + e) = addr X d + BitVec.ofNat 64 e := by
  simp only [addr]
  rw [Proof.MlKem.X86.ea_off (by omega_using [h]), Proof.MlKem.X86.ea_off (by omega_using [h]), Offset.add_add]

/-- A pointer `X + k` in a 32-bit register. -/
theorem addr_reg {X : BitVec 32} {k d : Nat} (h : X.toNat + k + d < 2 ^ 32) :
    addr (X + BitVec.ofNat 32 k) d = X.setWidth 64 + BitVec.ofNat 64 (k + d) :=
  Proof.MlKem.X86.addr_add h

/-! ## Code fragments, each followed by any rest -/

section Frag
variable {is : List Instr} {u : State} {Q : State → Prop}

/-- A block that is a `flatMap` over `[0, w)`, from what each part does. -/
theorem flatMap_wp {f : Nat → List Instr} (P : Nat → State → Prop) :
    ∀ (w : Nat), (∀ i < w, ∀ u is Q, P i u → (∀ u', P (i + 1) u' → WP isa (.block is) u' Q) →
      WP isa (.block (f i ++ is)) u Q) →
    ∀ u is Q, P 0 u → (∀ u', P w u' → WP isa (.block is) u' Q) →
      WP isa (.block ((List.range w).flatMap f ++ is)) u Q
  | 0, _, u, is, Q, h₀, k => by simpa using k u h₀
  | w + 1, hs, u, is, Q, h₀, k => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact flatMap_wp P w (fun i hi => hs i (by omega_using [hi])) u _ Q h₀
      fun u' h' => hs w (by omega_using []) u' is Q h' k

/-- `mov eax, v; bswap eax; mov [b + d], eax`. -/
theorem setField_wp {b : Reg} (hb : b ≠ .eax) {B : BitVec 32} {d v : Nat} (hbu : u.gpr b = B)
    (hout : InRegions u.wr (addr B d) 4)
    (k : ∀ u', (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) → u'.mem = u.mem.writeW (addr B d) (bswap (BitVec.ofNat 32 v)) →
      u'.rd = u.rd → u'.wr = u.wr → WP isa (.block is) u' Q) :
    WP isa (.block (setField b d v ++ is)) u Q :=
  wp_movi fun u₁ e₁ => wp_bswap fun u₂ e₂ =>
    wp_stm (b := b) (by rw [e₂.other _ hb, e₁.other _ hb, hbu]) (by rw [e₂.wr, e₁.wr]; exact hout)
      fun u₃ e₃ => k u₃ (fun r hr => by rw [e₃.gpr, e₂.other _ hr, e₁.other _ hr])
        (by rw [e₃.mem, e₂.gpr, e₁.gpr, e₂.mem, e₁.mem]) (by rw [e₃.rd, e₂.rd, e₁.rd]) (by rw [e₃.wr, e₂.wr, e₁.wr])

/-- `mov eax, r; bswap eax; mov [b + d], eax`. -/
theorem setFieldR_wp {b r : Reg} (hb : b ≠ .eax) {B : BitVec 32} {d : Nat} (hbu : u.gpr b = B)
    (hout : InRegions u.wr (addr B d) 4)
    (k : ∀ u', (∀ q, q ≠ .eax → u'.gpr q = u.gpr q) → u'.mem = u.mem.writeW (addr B d) (bswap (u.gpr r)) →
      u'.rd = u.rd → u'.wr = u.wr → WP isa (.block is) u' Q) :
    WP isa (.block (setFieldR b d r ++ is)) u Q :=
  wp_mov fun u₁ e₁ => wp_bswap fun u₂ e₂ =>
    wp_stm (b := b) (by rw [e₂.other _ hb, e₁.other _ hb, hbu]) (by rw [e₂.wr, e₁.wr]; exact hout)
      fun u₃ e₃ => k u₃ (fun q hq => by rw [e₃.gpr, e₂.other _ hq, e₁.other _ hq])
        (by rw [e₃.mem, e₂.gpr, e₁.gpr, e₂.mem, e₁.mem]) (by rw [e₃.rd, e₂.rd, e₁.rd]) (by rw [e₃.wr, e₂.wr, e₁.wr])

/-- `mov eax, [s + e]; bswap eax; mov [b + d], eax`. -/
theorem setFieldM_wp {b s : Reg} (hb : b ≠ .eax) {B X : BitVec 32} {d e : Nat} (hbu : u.gpr b = B)
    (hsu : u.gpr s = X) (hin : InRegions (u.rd ++ u.wr) (addr X e) 4) (hout : InRegions u.wr (addr B d) 4)
    (k : ∀ u', (∀ q, q ≠ .eax → u'.gpr q = u.gpr q) →
      u'.mem = u.mem.writeW (addr B d) (bswap (u.mem.readW (addr X e) 32)) →
      u'.rd = u.rd → u'.wr = u.wr → WP isa (.block is) u' Q) :
    WP isa (.block (setFieldM b d s e ++ is)) u Q :=
  wp_ldm hsu hin fun u₁ e₁ => wp_bswap fun u₂ e₂ =>
    wp_stm (b := b) (by rw [e₂.other _ hb, e₁.other _ hb, hbu]) (by rw [e₂.wr, e₁.wr]; exact hout)
      fun u₃ e₃ => k u₃ (fun q hq => by rw [e₃.gpr, e₂.other _ hq, e₁.other _ hq])
        (by rw [e₃.mem, e₂.gpr, e₁.gpr, e₂.mem, e₁.mem]) (by rw [e₃.rd, e₂.rd, e₁.rd]) (by rw [e₃.wr, e₂.wr, e₁.wr])

end Frag

/-! ## What a piece changes

Every piece of `forsSign` changes memory only in parts of `scratch` below
`oSigTmp`, of the signature, and of the stack its calls use, each a `Pt` of
the run's `Lay`. Bytes apart from them are kept (`keepS`, `keepG`,
`keepA`). -/

/-- A part of memory: `l` bytes at offset `o` of `scratch` (`s`) or of the
signature (`g`), or a region of the stack (`k`). -/
inductive Pt where
  | s (o l : Nat)
  | g (o l : Nat)
  | k (r : Region)

/-- Where a run keeps `scratch`, the signature of `gl` bytes, the stack its
calls use, and its arguments. -/
structure Lay where
  Sa : Addr
  Ga : Addr
  gl : Nat
  K : Region
  A : Region

/-- The facts of a run's `Lay`. -/
structure Lay.Wf (Y : Lay) : Prop where
  sfit : Y.Sa.toNat + 65536 ≤ 2 ^ 64
  gfit : Y.Ga.toNat + Y.gl ≤ 2 ^ 64
  gs : Region.Disjoint ⟨Y.Ga, Y.gl⟩ ⟨Y.Sa, Layout.oSigTmp⟩
  ks : Y.K.Disjoint ⟨Y.Sa, 65536⟩
  kg : Y.K.Disjoint ⟨Y.Ga, Y.gl⟩
  as : Y.A.Disjoint ⟨Y.Sa, 65536⟩
  ag : Y.A.Disjoint ⟨Y.Ga, Y.gl⟩
  ak : Y.A.Disjoint Y.K

namespace Pt

def reg (Y : Lay) : Pt → Region
  | .s o l => ⟨Y.Sa + BitVec.ofNat 64 o, l⟩
  | .g o l => ⟨Y.Ga + BitVec.ofNat 64 o, l⟩
  | .k r => r

/-- Within its own area. -/
def Ok (Y : Lay) : Pt → Prop
  | .s o l => o + l ≤ Layout.oSigTmp
  | .g o l => o + l ≤ Y.gl
  | .k r => Region.Sub r Y.K

/-- Apart from `[o, o + l)` of `scratch`. -/
def apS (o l : Nat) : Pt → Prop
  | .s o' l' => o + l ≤ o' ∨ o' + l' ≤ o
  | _ => True

/-- Apart from `[o, o + l)` of the signature. -/
def apG (o l : Nat) : Pt → Prop
  | .g o' l' => o + l ≤ o' ∨ o' + l' ≤ o
  | _ => True

end Pt

section Keep
variable {Y : Lay} (hY : Y.Wf) {ps : List Pt} {m m' : Mem} (hf : Frame (ps.map (Pt.reg Y)) m m')
  (hok : ∀ x ∈ ps, x.Ok Y)
include hY hf hok

/-- Bytes of `scratch` below `oSigTmp` apart from the parts. -/
theorem keepS {o l : Nat} (hl : o + l ≤ Layout.oSigTmp) (hap : ∀ x ∈ ps, x.apS o l) :
    bytesAt m' (Y.Sa + BitVec.ofNat 64 o) l = bytesAt m (Y.Sa + BitVec.ofNat 64 o) l := by
  have hT : Layout.oSigTmp = 32160 := rfl
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hl, hT])
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hsub : Region.Sub ⟨Y.Sa + BitVec.ofNat 64 o, l⟩ ⟨Y.Sa, Layout.oSigTmp⟩ := Offset.sub_base _ hl
  have h1 := hok x hx
  have h2 := hap x hx
  cases x with
  | s o' l' =>
    simp only [Pt.Ok] at h1; simp only [Pt.apS] at h2
    exact Offset.disjoint _ h2 (by omega_using [hl, hT]) (by omega_using [h1, hT])
  | g o' l' =>
    simp only [Pt.Ok] at h1
    exact (hY.gs.sub_left (Offset.sub_base _ h1)).sub_right hsub |>.symm
  | k r =>
    simp only [Pt.Ok] at h1
    exact ((hY.ks.sub_left h1).sub_right (fun a h => Region.sub_prefix (by omega_using [hT]) a (hsub a h))).symm

/-- Bytes of the signature apart from the parts. -/
theorem keepG {o l : Nat} (hl : o + l ≤ Y.gl) (hap : ∀ x ∈ ps, x.apG o l) :
    bytesAt m' (Y.Ga + BitVec.ofNat 64 o) l = bytesAt m (Y.Ga + BitVec.ofNat 64 o) l := by
  have hg := hY.gfit
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hl, hg])
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hsub : Region.Sub ⟨Y.Ga + BitVec.ofNat 64 o, l⟩ ⟨Y.Ga, Y.gl⟩ := Offset.sub_base _ hl
  have h1 := hok x hx
  have h2 := hap x hx
  cases x with
  | s o' l' =>
    simp only [Pt.Ok] at h1
    exact (hY.gs.sub_left hsub).sub_right (Offset.sub_base _ h1)
  | g o' l' =>
    simp only [Pt.Ok] at h1; simp only [Pt.apG] at h2
    exact Offset.disjoint _ h2 (by omega_using [hl, hg]) (by omega_using [h1, hg])
  | k r =>
    simp only [Pt.Ok] at h1
    exact ((hY.kg.sub_left h1).sub_right hsub).symm

/-- The arguments are kept. -/
theorem keepA {a : Addr} {l : Nat} (ha : Y.A.Contains a l) (hl : l ≤ 2 ^ 64) :
    bytesAt m' a l = bytesAt m a l := by
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hsub : Region.Sub ⟨a, l⟩ Y.A := Proof.MlKem.X86.sub_of_contains ha
  have h1 := hok x hx
  cases x with
  | s o' l' =>
    simp only [Pt.Ok] at h1
    exact (hY.as.sub_left hsub).sub_right (Offset.sub_base _ (by
      have : Layout.oSigTmp = 32160 := rfl; omega_using [h1, this]))
  | g o' l' =>
    simp only [Pt.Ok] at h1
    exact (hY.ag.sub_left hsub).sub_right (Offset.sub_base _ h1)
  | k r =>
    simp only [Pt.Ok] at h1
    exact (hY.ak.sub_left hsub).sub_right h1

end Keep

/-- The bytes of a word, as its read. -/
theorem readW_of_bytes {m m' : Mem} {a b : Addr} (h : bytesAt m a 4 = bytesAt m' b 4) :
    m.readW a 32 = m'.readW b 32 := by
  have e : ∀ i < 4, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i) := fun i hi => by
    have := congrArg (fun L => L.getD i 0) h
    rwa [Proof.MlKem.bytesAt_getD _ _ hi, Proof.MlKem.bytesAt_getD _ _ hi] at this
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 8 < 4 := by omega_using [hj]
  have ej : j = 8 * (j / 8) + j % 8 := by omega_using []
  have hx : (m.readW a 32).extractLsb' (8 * (j / 8)) 8 = (m'.readW b 32).extractLsb' (8 * (j / 8)) 8 := by
    rw [← Mem.readW_byte m a hk, ← Mem.readW_byte m' b hk, e _ hk]
  have := congrArg (fun y => y.getLsbD (j % 8)) hx
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt j (by decide : 0 < 8)), Bool.true_and] at this
  rw [ej]; exact this

/-! ## Frames of parts -/

theorem Frame.app {Y : Lay} {ps qs : List Pt} {m₁ m₂ m₃ : Mem} (h₁ : Frame (ps.map (Pt.reg Y)) m₁ m₂)
    (h₂ : Frame (qs.map (Pt.reg Y)) m₂ m₃) : Frame ((ps ++ qs).map (Pt.reg Y)) m₁ m₃ :=
  (h₁.mono fun r hr => by rw [List.map_append]; exact List.mem_append_left _ hr).trans
    (h₂.mono fun r hr => by rw [List.map_append]; exact List.mem_append_right _ hr)

/-- A frame of parts, as one of larger parts. -/
theorem Frame.pts {Y : Lay} {ps qs : List Pt} {m m' : Mem} (h : Frame (ps.map (Pt.reg Y)) m m')
    (hs : ∀ x ∈ ps, ∃ y ∈ qs, Region.Sub (x.reg Y) (y.reg Y)) : Frame (qs.map (Pt.reg Y)) m m' :=
  h.sub fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨y, hy, hs⟩ := hs x hx
    exact ⟨_, List.mem_map_of_mem hy, hs⟩

theorem Pt.sub_s (Y : Lay) {o l o' l' : Nat} (h₁ : o' ≤ o) (h₂ : o + l ≤ o' + l') :
    Region.Sub ((Pt.s o l).reg Y) ((Pt.s o' l').reg Y) := Offset.sub _ h₁ h₂

theorem Pt.sub_g (Y : Lay) {o l o' l' : Nat} (h₁ : o' ≤ o) (h₂ : o + l ≤ o' + l') :
    Region.Sub ((Pt.g o l).reg Y) ((Pt.g o' l').reg Y) := Offset.sub _ h₁ h₂

/-! ## Copies -/

theorem bytesAt_ext {m m' : Mem} {a b : Addr} {l : Nat}
    (h : ∀ i < l, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i)) : bytesAt m a l = bytesAt m' b l :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

section Copy
variable {is : List Instr} {u : State} {Q : State → Prop}

/-- `copyWords t d₂ s d₁ w`: the `4w` bytes at `[s + d₁]` to `[t + d₂]`,
apart from them. -/
theorem copy_wp {t sr : Reg} (ht : t ≠ .eax) (hs : sr ≠ .eax) {T X : BitVec 32} {d₂ d₁ w : Nat}
    (htu : u.gpr t = T) (hsu : u.gpr sr = X)
    (tfit : T.toNat + d₂ + 4 * w ≤ 2 ^ 32) (sfit : X.toNat + d₁ + 4 * w ≤ 2 ^ 32)
    (hin : ∀ i < w, InRegions (u.rd ++ u.wr) (addr X (d₁ + 4 * i)) 4)
    (hout : ∀ i < w, InRegions u.wr (addr T (d₂ + 4 * i)) 4)
    (hd : Region.Disjoint ⟨addr T d₂, 4 * w⟩ ⟨addr X d₁, 4 * w⟩)
    (k : ∀ u', (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) → u'.rd = u.rd → u'.wr = u.wr →
      Frame [⟨addr T d₂, 4 * w⟩] u.mem u'.mem →
      bytesAt u'.mem (addr T d₂) (4 * w) = bytesAt u.mem (addr X d₁) (4 * w) → WP isa (.block is) u' Q) :
    WP isa (.block (copyWords t d₂ sr d₁ w ++ is)) u Q := by
  let P : Nat → State → Prop := fun i u' => (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
    Frame [⟨addr T d₂, 4 * w⟩] u.mem u'.mem ∧
    bytesAt u'.mem (addr T d₂) (4 * i) = bytesAt u.mem (addr X d₁) (4 * i)
  refine flatMap_wp P w (fun i hi u₁ is₁ Q₁ ⟨g₁, r₁, w₁, f₁, b₁⟩ k₁ => ?_) u is Q
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, by simp [bytesAt]⟩ fun u' ⟨g, r, w', f, b⟩ => k u' g r w' f b
  have eS : addr X (d₁ + 4 * i) = addr X d₁ + BitVec.ofNat 64 (4 * i) := addr_add (by omega_using [sfit, hi])
  have eT : addr T (d₂ + 4 * i) = addr T d₂ + BitVec.ofNat 64 (4 * i) := addr_add (by omega_using [tfit, hi])
  have hw : 4 * w < 2 ^ 64 := by omega_using [tfit]
  -- the source is kept so far
  have kS : ∀ j < 4 * w, u₁.mem (addr X d₁ + BitVec.ofNat 64 j) = u.mem (addr X d₁ + BitVec.ofNat 64 j) :=
    fun j hj => f₁.bytes (R := ⟨addr X d₁, 4 * w⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hd.symm) (show 4 * w ≤ 2 ^ 64 by omega_using [hw]) hj
  refine wp_ldm (b := sr) (by rw [g₁ _ hs, hsu]) (by rw [r₁, w₁]; exact hin i hi) fun u₂ e₂ =>
    wp_stm (b := t) (by rw [e₂.other _ ht, g₁ _ ht, htu]) (by rw [e₂.wr, w₁]; exact hout i hi) fun u₃ e₃ => k₁ u₃ ?_
  refine ⟨fun r hr => by rw [e₃.gpr, e₂.other _ hr, g₁ _ hr], by rw [e₃.rd, e₂.rd, r₁], by rw [e₃.wr, e₂.wr, w₁],
    ?_, ?_⟩
  · rw [e₃.mem, e₂.mem]
    exact f₁.writeW (List.mem_singleton_self _) _ (by
      rw [eT]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hw, hi]))
  · rw [e₃.mem, e₂.gpr, e₂.mem, show 4 * (i + 1) = 4 * i + 4 by omega_using [], Proof.MlKem.bytesAt_add,
      Proof.MlKem.bytesAt_add]
    congr 1
    · rw [← b₁]
      refine Proof.MlKem.bytesAt_congr fun j hj => ?_
      rw [eT]; exact wW_ne _ _ _ (.inl hj) (by omega_using [hw, hi]) (by omega_using [hw, hj, hi])
    · refine bytesAt_ext fun j hj => ?_
      rw [eT, eS, wW_read _ _ _ _ hj, Offset.add_add, kS _ (by omega_using [hi, hj])]

end Copy

end VG.Proof.SlhDsa.X86.ForsS
