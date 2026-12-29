module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
public import VerifiedGarbage.Proof.Sha3.Seed66
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66

/-!
# ML-DSA on x86-64: `vg_mldsa_bounded_streams`

`group_ok`: from a state whose pointers are those of the working spaces from `b`
(`G`), `group` leaves `nS w` of them `Started`. In it, `setup_ok`: the states hold
the padded seeds (`SI`, with the lanes written so far); `permute_ok` permutes
them; and `copy_ok` copies lanes of each to its place (`CI`). `correctI` puts the
groups together: AVX2's loop runs one of four states `n` times, and AVX-512's
branch one of four or of eight.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Streams

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Streams
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.Shake34 (sOff nS nG)
open VG.Impl.Sha3.X86_64.X4 (st tr4 permute4 permuteN)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 padded_A0 byteOf_A0 sByte sByte_A0)
open VG.Proof.MlDsa.X86_64.Mask4 (H_getD)
open VG.Proof.MlDsa.X86_64.Sample (Started seedR streamsContract streamsSig)
open VG.Spec.Sha3 (bytesAt stateAt keccakF)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil)
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd la Lanes4 Pre4 permute4_ok wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm lane_ext
  Unz UnzPre unzipR tr4_ok)

/-- `r`, the `u32` argument in `esi`. -/
abbrev rOf (s : State) : Nat := ((s.gpr .rsi).setWidth 32).toNat
/-- `n`, the `u32` argument in `ecx`. -/
abbrev nOf (s : State) : Nat := ((s.gpr .rcx).setWidth 32).toNat

/-- `vg_mldsa_bounded_streams(seed = rdi, r = esi, out = rdx, n = ecx) -> eax`. -/
def sK (v : Bool) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 64⟩] ∧ s.wr = [⟨s.gpr .rdx, 10912⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 64⟩ ⟨s.gpr .rdx, 10912⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 10912⟩ ∧
    (s.gpr .rdx).toNat + 10912 ≤ 2 ^ 64 ∧ rOf s < 256 ∧ (nOf s = 1 ∨ nOf s = 2) ∧ 4 * nOf s ≤ rOf s + 1
  post s s' := (s'.gpr .rax).setWidth 32 = (if v then 1 else 0) ∧ (v = true → ∀ k < 4 * nOf s,
    Started s'.mem (s.gpr .rdx + BitVec.ofNat 64 (1152 * k)) (seedR (bytesAt s.mem (s.gpr .rdi) 64) (rOf s - k)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32 ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ (s₁.gpr .rcx).setWidth 32 = (s₂.gpr .rcx).setWidth 32 ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable (σ : State)
/-- `out + off`. -/
abbrev at' (off : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 off
abbrev outR : Region := ⟨σ.gpr .rdx, 10912⟩
/-- The seed of working space `k`. -/
abbrev B (k : Nat) : List Byte := seedR (bytesAt σ.mem (σ.gpr .rdi) 64) (rOf σ - k)
/-- Lane `i` of state `K` of the group from working space `b`: the padded seeds. -/
def V (b K i : Nat) : BitVec 64 := (A0 (B σ (b + K)))[i]!
end

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What holds before a group of `nS w` states, for the working spaces from `b`. -/
structure G (σ : State) (w : Bool) (b : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  frame : Frame [outR σ] σ.mem s.mem
  rdi : s.gpr .rdi = at' σ 9216
  r10 : s.gpr .r10 = σ.gpr .rdi
  r11 : s.gpr .r11 = at' σ (1152 * b)
  r9 : (s.gpr .r9).setWidth 32 = BitVec.ofNat 32 (rOf σ - b)
  le : b + nS w ≤ 8
  hr : b + nS w ≤ rOf σ + 1

/-- What a group writes: the states, and the start of its working spaces. -/
def gW (σ : State) (w : Bool) (b : Nat) : List Region :=
  ⟨at' σ 9216, 1696⟩ :: (List.range (nS w)).map fun K => ⟨at' σ (1152 * (b + K)), 1136⟩

/-- What holds in a group, from its state `s₀` before it. -/
structure E (σ : State) (w : Bool) (b : Nat) (s₀ s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .rsi] s₀ s
  frame : Frame (gW σ w b) s₀.mem s.mem

variable {σ : State} {v w : Bool} {b : Nat} {s₀ : State}

theorem nS_ge : 4 ≤ nS w := by cases w <;> decide
theorem nS_le : nS w ≤ 8 := by cases w <;> decide
theorem nS_eq : nS w = 4 * nG w := by cases w <;> rfl
theorem nG_le : nG w ≤ 2 := by cases w <;> decide

theorem B_length (k : Nat) : (B σ k).length = 66 := by
  rw [B, seedR, List.length_append, VG.Proof.Sha3.bytesAt_length]; rfl

theorem at'_add (a b : Nat) : at' σ a + BitVec.ofNat 64 b = at' σ (a + b) := Offset.add_add _ _ _

theorem in_out (hp : (sK v).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 10912) :
    InRegions s.wr (at' σ a) n :=
  ⟨outR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem in_out' (hp : (sK v).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 10912) :
    InRegions (s.rd ++ s.wr) (at' σ a) n := (in_out hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem gW_sub (hb : b + nS w ≤ 8) : ∀ r ∈ gW σ w b, Region.Sub r (outR σ) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Offset.sub_base _ (by decide)
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_range] at hK
    exact Offset.sub_base _ (by omega_using [hK, hb])

/-- A range of a working space's start. -/
theorem gW_win {K a n : Nat} (hK : K < nS w) (h : a + n ≤ 1136) :
    ∃ r ∈ gW σ w b, Region.Sub ⟨at' σ (1152 * (b + K) + a), n⟩ r :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hK)), Offset.sub _ (by omega_using []) (by omega_using [h])⟩

theorem E.wr (g : G σ w b s₀) {s : State} (h : E σ w b s₀ s) : s.wr = σ.wr := h.keep.2.2.trans g.wr
theorem E.rdi (g : G σ w b s₀) {s : State} (h : E σ w b s₀ s) : s.gpr .rdi = at' σ 9216 := (h.keep.gpr (by decide)).trans g.rdi
theorem E.r11 (g : G σ w b s₀) {s : State} (h : E σ w b s₀ s) : s.gpr .r11 = at' σ (1152 * b) := (h.keep.gpr (by decide)).trans g.r11

theorem E.step {s s' : State} (h : E σ w b s₀ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi])
    {ws : List Region} (hf : Frame ws s.mem s'.mem) (hws : ∀ r ∈ ws, ∃ r' ∈ gW σ w b, Region.Sub r r') : E σ w b s₀ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r), h.frame.trans (hf.sub hws)⟩

theorem E.keep' {s s' : State} (h : E σ w b s₀ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi])
    (hm : s'.mem = s.mem) : E σ w b s₀ s' :=
  h.step hk hrs (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

theorem in_st {a n : Nat} (h : a + n ≤ 1696) : ∃ r' ∈ gW σ w b, Region.Sub ⟨at' σ (9216 + a), n⟩ r' :=
  ⟨_, List.mem_cons_self, Offset.sub _ (by omega_using []) (by omega_using [h])⟩

/-! ## The states -/

/-- The lanes `D` of the states are those of the padded seeds. -/
structure SI (σ : State) (w : Bool) (b : Nat) (s₀ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ w b s₀ s
  lane : ∀ K < nS w, ∀ i < 25, D K i → s.mem.readW (at' σ (9216 + sOff K i)) 64 = V σ b K i

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI σ w b s₀ D s) (hd : ∀ K < nS w, ∀ i < 25, D' K i → D K i) :
    SI σ w b s₀ D' s := ⟨h.e, fun K hK i hi h' => h.lane K hK i hi (hd K hK i hi h')⟩

theorem SI.rax {D : Nat → Nat → Prop} {s s' : State} (h : SI σ w b s₀ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax] s s') :
    SI σ w b s₀ D s' := ⟨h.e.keep' hk (by decide) hm, by rw [hm]; exact h.lane⟩

/-- After a write of `n` bytes at `e` of the states: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI σ w b s₀ D s) {e n : Nat} (hn : e + n ≤ 1696) {x : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ (9216 + e)) x) (hk : Keep [.rax] s s')
    (hd : ∀ K < nS w, ∀ i < 25, D' K i → (D K i ∧ (sOff K i + 8 ≤ e ∨ e + n ≤ sOff K i)) ∨
      s'.mem.readW (at' σ (9216 + sOff K i)) 64 = V σ b K i) : SI σ w b s₀ D' s' := by
  have hf : Frame [⟨at' σ (9216 + e), n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact in_st hn), fun K hK i hi h' => ?_⟩
  rcases hd K hK i hi h' with ⟨h1, ho⟩ | h1
  · have hK8 := Nat.lt_of_lt_of_le hK (nS_le (w := w))
    rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by omega_using [ho]) (by unfold sOff; omega_using [hi, hK8]) (by omega_using [hn])) (by decide)]
    exact h.lane K hK i hi h1
  · exact h1

/-- `row`, of `ymm0`, whose elements are the lane `i` of every state. -/
theorem row_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 25) {x : BitVec 64} (hv : ∀ K < nS w, V σ b K i = x)
    {s : State} (h : SI σ w b s₀ D s) (hq : ∀ k < 4, q4 s .xmm0 k = x) :
    WP isa (.block (row w i)) s fun s' => SI σ w b s₀ (fun K j => D K j ∨ j = i) s' ∧ ∀ k < 4, q4 s' .xmm0 k = x := by
  rw [show row w i = (List.range (nG w)).flatMap fun g => [st .rdi (25 * g + i) .xmm0] by cases w <;> rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI σ w b s₀ (fun K j => D K j ∨ j = i ∧ K < 4 * n) s ∧ ∀ k < 4, q4 s .xmm0 k = x)
    (fun n s hn ⟨h, hq⟩ => ?_) (nG w) (Nat.le_refl _) s ⟨h.mono fun _ _ _ _ h => h.resolve_right fun h => Nat.not_lt_zero _ h.2, hq⟩)
    fun s' h => ⟨h.1.mono fun K hK j _ hd => hd.imp id fun e => ⟨e, by rw [nS_eq] at hK; exact hK⟩, h.2⟩
  have hn2 := Nat.lt_of_lt_of_le hn (nG_le (w := w))
  refine wp_vst (a := at' σ (9216 + 32 * (25 * n + i))) (by rw [ea_at, h.e.rdi g, at'_add])
    (in_out hp (h.e.wr g) (by omega_using [hi, hn2])) fun s' gr q m r w' => wp_nil ⟨?_, fun k hk => by rw [q, hq k hk]⟩
  refine h.write (e := 32 * (25 * n + i)) (n := 32) (by omega_using [hi, hn2]) m ⟨fun _ _ => by rw [gr], r, w'⟩ fun K hK j hj hd => ?_
  by_cases c : j = i ∧ K / 4 = n
  · obtain ⟨rfl, c⟩ := c
    right
    rw [show 9216 + sOff K j = 9216 + 32 * (25 * n + j) + 8 * (K % 4) by unfold sOff; omega_using [c], ← at'_add, m,
      readW_write256 _ _ _ (Nat.mod_lt _ (by decide)), q4_ymm _ _ (Nat.mod_lt _ (by decide)), hq _ (Nat.mod_lt _ (by decide)), hv K hK]
  · exact .inl ⟨hd.imp id fun e => ⟨e.1, by omega_using [e, c]⟩, by unfold sOff; omega_using [c, hi, hj]⟩

/-- A row of copies of `rax`. -/
theorem bc_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 25) {s : State} (h : SI σ w b s₀ D s)
    (hv : ∀ K < nS w, V σ b K i = s.gpr .rax) : WP isa (.block (bc w i)) s (SI σ w b s₀ fun K j => D K j ∨ j = i) := by
  refine wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => WP.mono (row_ok hp g hi hv
    (h.rax (u₂.mem.trans u₁.mem) ⟨fun _ _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩) fun k hk => ?_) fun _ h => h.1
  rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl]

/-! ## The seeds -/

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_V {K i : Nat} (hi : i < 25) {x : BitVec 64} (h : ∀ j < 8, x.extractLsb' (8 * j) 8 =
    if 8 * i + j < 66 then (B σ (b + K)).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    V σ b K i = x := by
  rw [V]
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length _) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem B_lo {k q : Nat} (hq : q < 64) : (B σ k).getD q 0 = σ.mem (σ.gpr .rdi + BitVec.ofNat 64 q) := by
  rw [B, seedR, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [VG.Proof.Sha3.bytesAt_length]; exact hq)]
  simp [bytesAt, List.getElem?_range hq]

theorem B_hi {k : Nat} : (B σ k).getD 64 0 = BitVec.ofNat 8 (rOf σ - k) ∧ (B σ k).getD 65 0 = 0 := by
  rw [B, seedR, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [VG.Proof.Sha3.bytesAt_length]),
    List.getElem?_append_right (by rw [VG.Proof.Sha3.bytesAt_length]; decide), VG.Proof.Sha3.bytesAt_length]
  exact ⟨rfl, rfl⟩

/-- What the seeds are from is unchanged. -/
theorem frame_out (g : G σ w b s₀) {s : State} (h : E σ w b s₀ s) : Frame [outR σ] σ.mem s.mem :=
  g.frame.trans (h.frame.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, gW_sub g.le r hr⟩)

/-- `ρ′`. -/
theorem seed_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {s : State} (h : SI σ w b s₀ (fun _ _ => False) s) :
    WP isa (.block ((List.range 8).flatMap fun i => .mov .rax (.mem (at_ .r10 (8 * i))) :: bc w i)) s
      (SI σ w b s₀ fun _ i => i < 8) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ w b s₀ (fun _ i => i < r) s) (fun r s hr h => ?_)
    8 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))) fun _ h => h
  have hin : (⟨σ.gpr .rdi, 64⟩ : Region).Contains (σ.gpr .rdi + BitVec.ofNat 64 (8 * r)) 8 :=
    Offset.contains_base _ (by omega_using [hr]) (by omega_using [hr])
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * r)) (by rw [ea_at, h.e.keep.gpr (by decide), g.r10])
    ⟨⟨σ.gpr .rdi, 64⟩, by rw [h.e.keep.2.1, g.rd, hp.1]; simp, hin⟩ fun s₁ u₁ => WP.mono (bc_ok hp g (i := r) (by omega_using [hr])
      (h.rax u₁.mem ⟨fun g hg => u₁.other g (by simpa using hg), u₁.rd, u₁.wr⟩) fun K _ => ?_)
      fun _ h => h.mono fun _ _ _ _ h => by omega_using [h]
  rw [u₁.gpr, (frame_out g h.e).readW hin (by simpa using hp.2.2.1) (by decide)]
  refine lane_V (by omega_using [hr]) fun j hj => ?_
  rw [ifp (by omega_using [hr, hj]), B_lo (by omega_using [hr, hj]), byte_readW _ _ (by omega_using [hj]), Offset.add_add]

/-- `r - k`, a zero byte and the suffix. -/
theorem lane8_val : ∀ x < 256, ∀ j < 8, (BitVec.ofNat 64 (0x1f0000 + x)).extractLsb' (8 * j) 8 =
    if j = 0 then BitVec.ofNat 8 x else if j = 2 then 0x1f else 0 := by decide +kernel

theorem rax8 {r K : Nat} {x : BitVec 64} (hw : x.setWidth 32 = BitVec.ofNat 32 r) (h : r < 256) (hK : K ≤ r) :
    BitVec.setWidth 64 (BitVec.setWidth 32 x + BitVec.ofNat 32 (0x1f0000 - K)) =
      BitVec.ofNat 64 (0x1f0000 + (r - K)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [h, hK]

theorem mid_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {s : State} (h : SI σ w b s₀ (fun _ i => i < 8) s) :
    WP isa (.block ((List.range (nS w)).flatMap lane8)) s (SI σ w b s₀ fun _ i => i < 9) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun N s => SI σ w b s₀ (fun K i => i < 8 ∨ i = 8 ∧ K < N) s) (fun N s hN h => ?_)
    (nS w) (Nat.le_refl _) s (h.mono fun _ _ _ _ h => by omega_using [h])) fun _ h => h.mono fun _ hK _ _ h => by omega_using [h, hK]
  have hr := hp.2.2.2.2.2.1
  have hrb : N ≤ rOf σ - b := by have := g.hr; omega_using [this, hN]
  have hN8 := Nat.lt_of_lt_of_le hN (nS_le (w := w))
  refine WP.mono (WP.keep [.rax] (Q := fun s' => s'.mem = s.mem.writeW (at' σ (9216 + sOff N 8)) (BitVec.ofNat 64 (0x1f0000 + (rOf σ - b - N))))
    (by
      have hin := in_out hp (h.e.wr g) (a := 9216 + sOff N 8) (n := 8) (by unfold sOff; omega_using [hN8])
      have ha : σ.gpr .rdx + BitVec.ofNat 64 9216 + BitVec.ofNat 64 (sOff N 8) = at' σ (9216 + sOff N 8) := Offset.add_add _ _ _
      have h9 := (congrArg (BitVec.setWidth 32) (h.e.keep.gpr (r := .r9) (by decide))).trans g.r9
      unfold lane8
      xrun [ea_at, h.e.rdi g, ha, hin, rax8 h9 (by omega_using [hr]) hrb]) (writesOnly_of (by rfl))) fun s' ⟨hm, hk⟩ => ?_
  refine h.write (e := sOff N 8) (n := 8) (by unfold sOff; omega_using [hN8]) hm hk fun K hK i hi h' => ?_
  by_cases e : i = 8 ∧ K = N
  · obtain ⟨rfl, rfl⟩ := e
    right
    rw [hm, Mem.readW_writeW_self64]
    refine (lane_V (by decide) fun j hj => ?_).symm
    rw [lane8_val _ (by omega_using [hr]) j hj]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
    · rw [Nat.sub_sub]; exact (B_hi (σ := σ) (k := b + K)).1.symm
    · exact (B_hi (σ := σ) (k := b + K)).2.symm
    · rw [ifn (show ¬ 8 * 8 + j < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + j = 135 by omega_using [hj]),
        ifn (show ¬ j = 0 by omega_using [h2])]
      by_cases e2 : j = 2
      · rw [ifp e2, ifp (by omega_using [e2])]
      · rw [ifn e2, ifn (by omega_using [e2])]
  · exact .inl ⟨by omega_using [h', e], by unfold sOff; omega_using [hi, hN, hK, e]⟩

theorem zero_val {K i : Nat} (h9 : 9 ≤ i) (hi : i < 25) (h : i ≠ 16) : V σ b K i = 0 :=
  lane_V hi fun j hj => by
    rw [ifn (by omega_using [h9]), ifn (by omega_using [h9]), ifn (by omega_using [h, hj])]
    exact BitVec.extractLsb'_zero

theorem zeros_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {s : State} (h : SI σ w b s₀ (fun _ i => i < 9) s) (is : List Instr) {Q : State → Prop}
    (kont : ∀ s', SI σ w b s₀ (fun _ i => i < 25 ∧ i ≠ 16) s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0 ::
      ((List.range 15).flatMap (fun j => row w (zLane j)) ++ is))) s Q := by
  refine wp_vxor fun s₁ u₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ w b s₀ (fun _ i => i < 9 ∨ ∃ j < r, i = zLane j) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun r s hr h => ?_) 15 (Nat.le_refl _) s₁
    ⟨(h.rax u₁.mem ⟨fun _ _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono fun _ _ _ _ h => by
      rcases h with h | ⟨_, h, _⟩
      exacts [h, absurd h (Nat.not_lt_zero _)], fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl⟩)
    fun s' h' => kont s' (h'.1.mono fun _ _ i _ ⟨h, h16⟩ => by
      by_cases h9 : i < 9
      · exact .inl h9
      · refine .inr ?_
        by_cases h7 : i < 16
        · exact ⟨i - 9, by omega_using [h7], by rw [zLane, ifp (by omega_using [h7])]; omega_using [h9]⟩
        · exact ⟨i - 10, by omega_using [h], by rw [zLane, ifn (by omega_using [h7, h16])]; omega_using [h7]⟩)
  have hz : 9 ≤ zLane r ∧ zLane r < 25 ∧ zLane r ≠ 16 := by
    unfold zLane; split <;> rename_i h7 <;> omega_using [hr, h7]
  refine WP.mono (row_ok hp g hz.2.1 (fun K _ => zero_val hz.1 hz.2.1 hz.2.2) h.1 h.2) fun s' h' =>
    ⟨h'.1.mono fun _ _ i _ hd => ?_, h'.2⟩
  rcases hd with hd | ⟨j, hj, e⟩
  · exact .inl (.inl hd)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact .inl (.inr ⟨j, hj, e⟩)
    · exact .inr e

theorem last_val : ∀ j < 8, (0x8000000000000000 : BitVec 64).extractLsb' (8 * j) 8 =
    if 8 * 16 + j < 66 then (0 : Byte) else if 8 * 16 + j = 66 then 0x1f else if 8 * 16 + j = 135 then 0x80 else 0 := by decide

/-- The padded seeds. -/
theorem setup_ok (hp : (sK v).pre σ) (g : G σ w b s₀) : WP isa (.block (setup w)) s₀ (SI σ w b s₀ fun _ _ => True) := by
  have h₁ : SI σ w b s₀ (fun _ _ => False) s₀ := ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _⟩, fun _ _ _ _ h => h.elim⟩
  unfold setup
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (seed_ok hp g h₁) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mid_ok hp g h₂) fun s₃ h₃ => ?_
  rw [List.cons_append]
  refine zeros_ok hp g h₃ _ fun s₄ h₄ => wp_movi64 fun s₅ u₅ => WP.mono (bc_ok hp g (i := 16) (by decide)
    (h₄.rax u₅.mem ⟨fun g hg => u₅.other g (by simpa using hg), u₅.rd, u₅.wr⟩) fun K _ => ?_)
      fun _ h => h.mono fun _ _ _ _ _ => by omega
  rw [u₅.gpr]
  refine lane_V (by decide) fun j hj => ?_
  rw [last_val j hj, ifn (show ¬ 8 * 16 + j < 66 by omega_using []), ifn (show ¬ 8 * 16 + j < 66 by omega_using [])]

/-! ## The permutation -/

/-- The states are `S`. -/
structure SL (σ : State) (w : Bool) (b : Nat) (s₀ : State) (S : Nat → Spec.Sha3.State) (s : State) : Prop where
  e : E σ w b s₀ s
  lanes : ∀ K < nS w, ∀ i < 25, s.mem.readW (at' σ (9216 + sOff K i)) 64 = (S K)[i]!

theorem la_lo {i k : Nat} (hk : k < 4) : la (at' σ 9216) i k = at' σ (9216 + sOff k i) := by
  rw [la, at'_add, show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [hk]]

theorem la_hi {i k : Nat} (hk : k < 4) : la (at' σ 10016) i k = at' σ (9216 + sOff (k + 4) i) := by
  rw [la, at'_add, show 9216 + sOff (k + 4) i = 10016 + (32 * i + 8 * k) by unfold sOff; omega_using [hk]]

theorem permute_ok {fast : Bool} (hp : (sK v).pre σ) (g : G σ w b s₀) {S : Nat → Spec.Sha3.State} {s : State} (h : SL σ w b s₀ S s) :
    WP isa (permute (permuteN w fast)) s fun s' => SL σ w b s₀ (fun K => keccakF (S K)) s' ∧ Frame [⟨at' σ 9216, 1600⟩] s.mem s'.mem := by
  refine WP.seq (WP.mono (WP.keep [.rsi] (Q := fun t => t.mem = s.mem ∧ t.gpr .rdi = at' σ 9216 ∧ t.gpr .rsi = at' σ 10016) (by
      xrun [h.e.rdi g]
      exact at'_add _ 800) (by rfl)) fun s₁ ⟨⟨hm, hdi, hsi⟩, k₁⟩ => ?_)
  have hw := k₁.2.2.trans (h.e.wr g)
  have hpre : Pre4 s₁ (at' σ 9216) (at' σ 10016) :=
    ⟨fun i _ => by rw [at'_add]; exact in_out hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_out hp hw (by omega_arith),
      Offset.disjoint _ (by decide) (by decide) (by decide)⟩
  have hl0 : Lanes4 s₁.mem (at' σ 9216) fun k => S k := fun i hi k hk => by
    rw [la_lo hk, hm]; exact h.lanes k (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] <;> omega_using [hk]) i hi
  have fin : ∀ s', Frame [⟨at' σ 9216, 800⟩, ⟨at' σ 10016, 800⟩] s₁.mem s'.mem → Keep [.rax, .rdx] s₁ s' →
      (∀ K < nS w, ∀ i < 25, s'.mem.readW (at' σ (9216 + sOff K i)) 64 = (keccakF (S K))[i]!) →
      SL σ w b s₀ (fun K => keccakF (S K)) s' ∧ Frame [⟨at' σ 9216, 1600⟩] s.mem s'.mem := by
    intro s' hf hk hl
    rw [hm] at hf
    have hf' : Frame [⟨at' σ 9216, 1600⟩] s.mem s'.mem := hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.sub _ (by decide) (by decide)
      · exact Offset.sub _ (by decide) (by decide)⟩
    exact ⟨⟨h.e.step (k₁.trans hk) (by decide) hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact in_st (a := 0) (by decide)), hl⟩, hf'⟩
  cases w
  · refine WP.mono (permute4_ok hpre hdi hsi hl0 fast) fun s' ⟨hl, hf, hrd, hwr, hg⟩ => ?_
    have hk : Keep [.rax, .rdx] s₁ s' := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
    refine fin s' hf hk fun k hk i hi => ?_
    have hk : k < 4 := hk
    rw [← la_lo hk]
    exact hl i hi k hk
  · have hl1 : Lanes4 s₁.mem (at' σ 10016) fun k => S (k + 4) := fun i hi k hk => by
      rw [la_hi hk, hm]; exact h.lanes (k + 4) (show k + 4 < 8 by omega_using [hk]) i hi
    refine WP.mono (Sha3.X86_64.X4R.permute8R_ok hpre hdi hsi hl0 hl1) fun s' ⟨hl, hl', hf, hrd, hwr, hg⟩ => ?_
    have hk : Keep [.rax, .rdx] s₁ s' := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
    refine fin s' hf hk fun k hk i hi => ?_
    have hk : k < 8 := hk
    by_cases h4 : k < 4
    · rw [← la_lo h4]
      exact hl i hi k h4
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega_using [h4]⟩
      rw [← la_hi (by omega_using [hk])]
      exact hl' i hi j (by omega_using [hk])

/-! ## Copying lanes of the states -/

/-- Where `copy` writes. -/
def cR (σ : State) (w : Bool) (b off n : Nat) : List Region := (List.range (nS w)).map fun K => ⟨at' σ (1152 * (b + K) + off), 32 * n⟩

theorem cR_disj {off n a l : Nat} (h : ∀ K < nS w, a + l ≤ 1152 * (b + K) + off ∨ 1152 * (b + K) + off + 32 * n ≤ a) (ha : a + l ≤ 10912)
    (hn : off + 32 * n ≤ 1136) (hb : b + nS w ≤ 8) : ∀ r ∈ cR σ w b off n, Region.Disjoint ⟨at' σ a, l⟩ r := by
  intro r hr
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hK
  exact Offset.disjoint _ (h K hK) (by omega_using [ha]) (by omega_using [hn, hK, hb])

/-- After a copy from `s`, or in its loop, with the lanes `D` copied. -/
structure CI (σ : State) (w : Bool) (b off n : Nat) (s : State) (D : Nat → Nat → Prop) (t : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .rsi] s t
  frame : Frame (cR σ w b off n) s.mem t.mem
  done : ∀ K < nS w, ∀ i < 4 * n, D K i → t.mem.readW (at' σ (1152 * (b + K) + off + 8 * i)) 64 = s.mem.readW (at' σ (9216 + sOff K i)) 64

/-- A block of four lanes of the states of a group of four. -/
theorem copy1_ok (hp : (sK v).pre σ) {s : State} (hw : s.wr = σ.wr) (hb : b + nS w ≤ 8) {off n : Nat} (hn : off + 32 * n ≤ 1136) (hn7 : n ≤ 7)
    {T g : Nat} (hT : T < n) (hg : g < nG w) {t : State} (h : CI σ w b off n s (fun K i => i < 4 * T ∨ i < 4 * T + 4 ∧ K < 4 * g) t)
    (hsi : t.gpr .rsi = at' σ (9216 + 128 * T)) (hcx : t.gpr .rcx = at' σ (1152 * b + off + 32 * T)) :
    WP isa (.block (tr4 .rsi .rcx (800 * g) (4 * oWs * g) oWs 0)) t fun t' =>
      CI σ w b off n s (fun K i => i < 4 * T ∨ i < 4 * T + 4 ∧ K < 4 * (g + 1)) t' ∧ ∀ r, r ≠ .rax → t'.gpr r = t.gpr r := by
  have hwt : t.wr = σ.wr := h.keep.2.2.trans hw
  have hg2 := Nat.lt_of_lt_of_le hg (nG_le (w := w))
  have hgb : b + 4 * g + 4 ≤ 8 := by rw [nS_eq] at hb; omega_using [hb, hg]
  have hR : ∀ r ∈ unzipR (σ.gpr .rdx) (1152 * b + off + 32 * T + 4608 * g) 1152 4,
      ∃ k < 4, r = ⟨at' σ (1152 * b + off + 32 * T + 4608 * g + 1152 * k), 32⟩ := fun r hr => by
    simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact ⟨k, hk, rfl⟩
  have pre : UnzPre t (σ.gpr .rdx) (σ.gpr .rdx) (9216 + 128 * T + 800 * g) (1152 * b + off + 32 * T + 4608 * g) 1152 4
      fun k j => t.mem.readW (at' σ (9216 + 128 * T + 800 * g + (32 * j + 8 * k))) 64 := by
    refine ⟨fun _ _ _ _ => rfl, fun j hj => in_out' hp hwt (by omega_using [hj, hT, hn7, hg2]), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hgb, hT, hn], by omega_using [hT, hn7, hg2]⟩
    · exact in_out hp hwt (by omega_using [hm, hk, hgb, hT, hn])
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact Offset.disjoint _ (.inr (by omega_using [hk, hgb, hT, hn])) (by omega_using [hT, hn7, hg2]) (by omega_using [hk, hgb, hT, hn])
  refine WP.mono (tr4_ok (so := 800 * g) (o := 4 * oWs * g) (i := 0) (hp := pre) (by decide) (by decide)
    (fun x => by rw [hsi, Offset.add_add]; exact congrArg (fun a => σ.gpr .rdx + BitVec.ofNat 64 a) (by omega_using []))
    (fun x => by rw [hcx, Offset.add_add, oWs]; exact congrArg (fun a => σ.gpr .rdx + BitVec.ofNat 64 a) (by omega_using []))
    (Nat.le_refl _) ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) fun t' u => ⟨⟨?_, ?_, ?_⟩, u.gpr⟩
  · exact (h.keep.trans (⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩ : Keep [.rax] t t')).mono (by simp)
  · refine h.frame.trans (u.fr.sub fun r hr => ?_)
    obtain ⟨k, hk, rfl⟩ := hR r hr
    refine ⟨⟨at' σ (1152 * (b + (4 * g + k)) + off), 32 * n⟩, List.mem_map_of_mem (f := fun K => (⟨at' σ (1152 * (b + K) + off), 32 * n⟩ : Region))
      (List.mem_range.mpr (by rw [nS_eq]; omega_using [hk, hg])), Offset.sub _ (by omega_using []) (by omega_using [hT])⟩
  · intro K hK i hi hd
    have hK' := hK
    rw [nS_eq] at hK'
    by_cases c : 4 * T ≤ i ∧ 4 * g ≤ K
    · obtain ⟨j, rfl⟩ : ∃ j, i = 4 * T + j := ⟨i - 4 * T, by omega_using [c]⟩
      obtain ⟨k, rfl⟩ : ∃ k, K = 4 * g + k := ⟨K - 4 * g, by omega_using [c]⟩
      have hj : j < 4 := by omega_using [hd]
      have hk : k < 4 := by omega_using [hd, c]
      have := u.out k hk j hj (by omega_using [hj])
      rw [show 1152 * (b + (4 * g + k)) + off + 8 * (4 * T + j) = 1152 * b + off + 32 * T + 4608 * g + (1152 * k + 8 * j) by omega_using []]
      refine this.trans ?_
      rw [show 9216 + 128 * T + 800 * g + (32 * j + 8 * k) = 9216 + sOff (4 * g + k) (4 * T + j) by unfold sOff; omega_using [hk]]
      exact h.frame.readW (Region.contains_self _ _) (cR_disj (fun K' hK' => .inr (by omega_using [hK', hb, hn]))
        (by unfold sOff; omega_using [hk, hg2, hT, hj, hn7]) hn hb) (by decide)
    · rw [u.fr.readW (Region.contains_self _ _) (fun r hr => by
        obtain ⟨k, hk, rfl⟩ := hR r hr
        exact Offset.disjoint _ (by omega_using [hd, c, hk, hi, hn, hT]) (by omega_using [hK, hb, hi, hn]) (by omega_using [hk, hgb, hT, hn])) (by decide)]
      exact h.done K hK i hi (by omega_using [hd, c])

theorem copy_ok (hp : (sK v).pre σ) (g : G σ w b s₀) {off n : Nat} (hn : off + 32 * n ≤ 1136) (h0 : 0 < n) (hn7 : n ≤ 7)
    {s : State} (h : E σ w b s₀ s) : WP isa (copy w off n) s (CI σ w b off n s fun _ _ => True) := by
  have hcx0 : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hn7]
  have hoff : BitVec.signExtend 64 (BitVec.ofNat 32 off) = BitVec.ofNat 64 off := VG.Proof.MlKem.X86_64.sx_ofNat (by omega_using [hn])
  refine WP.seq (WP.mono (WP.keep [.rsi, .rcx, .rdx] (Q := fun t => t.mem = s.mem ∧ t.gpr .rsi = at' σ 9216 ∧ t.gpr .rcx = at' σ (1152 * b + off) ∧
    t.gpr .rdx = BitVec.ofNat 64 n) (by
      xrun [h.rdi g, h.r11 g, hoff, hcx0]
      exact at'_add _ _) (by rfl)) fun t ⟨⟨hm, hsi, hcx, hdx⟩, hk⟩ => ?_)
  refine wp_countdown (N := n) (cnt := .rdx) (by omega_using [hn7]) h0 (fun T u => CI σ w b off n s (fun _ i => i < 4 * T) u ∧
    u.gpr .rsi = at' σ (9216 + 128 * T) ∧ u.gpr .rcx = at' σ (1152 * b + off + 32 * T)) (fun T hT u ⟨hc, h1, h2⟩ hcnt => ?_)
    (fun u ⟨hc, _⟩ => ⟨hc.keep, hc.frame, fun K hK i hi _ => hc.done K hK i hi hi⟩)
    ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩, hsi, hcx⟩ hdx
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun g t => CI σ w b off n s (fun K i => i < 4 * T ∨ i < 4 * T + 4 ∧ K < 4 * g) t ∧
      ∀ r, r ≠ .rax → t.gpr r = u.gpr r) (fun g' t hg ⟨hc, hr⟩ => by
        refine WP.mono (copy1_ok hp (h.wr g) g.le hn hn7 hT hg hc ((hr _ (by decide)).trans h1) ((hr _ (by decide)).trans h2)) fun _ h => ?_
        exact ⟨h.1, fun r hr' => (h.2 r hr').trans (hr r hr')⟩)
    (nG w) (Nat.le_refl _) u ⟨⟨hc.keep, hc.frame, fun K hK i hi hd => hc.done K hK i hi (hd.resolve_right fun h => Nat.not_lt_zero _ h.2)⟩, fun _ _ => rfl⟩)
    fun u₁ ⟨hc₁, hr₁⟩ => ?_
  have e1 := (hr₁ .rsi (by decide)).trans h1
  have e2 := (hr₁ .rcx (by decide)).trans h2
  have e3 := hr₁ .rdx (by decide)
  refine WP.mono (WP.keep [.rsi, .rcx, .rdx] (Q := fun t => t.mem = u₁.mem ∧ t.gpr .rsi = at' σ (9216 + 128 * (T + 1)) ∧
    t.gpr .rcx = at' σ (1152 * b + off + 32 * (T + 1)) ∧
    t.gpr .rdx = u₁.gpr .rdx - 1 ∧ t.zf = some (u₁.gpr .rdx - 1 == 0)) (by
      xrun [e1, e2, Nat.mul_add, ← Nat.add_assoc]
      exact ⟨at'_add _ 128, at'_add _ 32⟩) (by rfl)) fun t' ⟨⟨hm', a1, a2, a3, a4⟩, hk'⟩ => ?_
  exact ⟨⟨⟨(hc₁.keep.trans hk').mono (by simp), by rw [hm']; exact hc₁.frame, fun K hK i hi hd => by
    rw [hm']; exact hc₁.done K hK i hi (.inr ⟨by omega_using [hd], by rw [nS_eq] at hK; exact hK⟩)⟩, a1, a2⟩, by rw [a3, e3], by rw [a4, e3]⟩

/-- The states and what else is not written there, after a copy. -/
theorem CI.old (g : G σ w b s₀) {off n : Nat} (hn : off + 32 * n ≤ 1136) {s t : State} {D : Nat → Nat → Prop} (h : CI σ w b off n s D t)
    {a : Nat} (ha : a + 8 ≤ 10912) (hd : 9216 ≤ a ∨ ∃ K < nS w, ∃ x, a = 1152 * (b + K) + x ∧ x + 8 ≤ 1152 ∧ (x + 8 ≤ off ∨ off + 32 * n ≤ x)) :
    t.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := by
  have hb := g.le
  refine h.frame.readW (Region.contains_self _ _) (cR_disj (fun K' hK' => ?_) ha hn hb) (by decide)
  rcases hd with hd | ⟨K, _, x, rfl, hx, hx'⟩
  · exact .inr (by omega_using [hK', hb, hn, hd])
  · omega_using [hx, hx', hn]

theorem CI.new {off n : Nat} {s t : State} {S : Nat → Spec.Sha3.State} (h : SL σ w b s₀ S s) (hc : CI σ w b off n s (fun _ _ => True) t)
    {K i a : Nat} (hK : K < nS w) (hi : i < 25) (hn : i < 4 * n) (ha : a = 1152 * (b + K) + off + 8 * i) :
    t.mem.readW (at' σ a) 64 = (S K)[i]! := by
  rw [ha, hc.done K hK i hn trivial, h.lanes K hK i hi]

theorem SL.copied (g : G σ w b s₀) {off n : Nat} (hn : off + 32 * n ≤ 1136) {S : Nat → Spec.Sha3.State} {s t : State} {D : Nat → Nat → Prop}
    (h : SL σ w b s₀ S s) (hc : CI σ w b off n s D t) : SL σ w b s₀ S t := by
  refine ⟨h.e.step hc.keep (by decide) hc.frame fun r hr => ?_, fun K hK i hi => ?_⟩
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hr
    exact gW_win (List.mem_range.mp hK) hn
  · have hK8 := Nat.lt_of_lt_of_le hK (nS_le (w := w))
    rw [hc.old g hn (by unfold sOff; omega_using [hK8, hi]) (.inl (Nat.le_add_right _ _))]; exact h.lanes K hK i hi

/-! ## A group -/

theorem bytes_of_lanes {m : Mem} {a : Addr} {A : Spec.Sha3.State} {n : Nat} (hn : n ≤ 25)
    (h : ∀ i < n, m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = A[i]!) {q : Nat} (hq : q < 8 * n) : m (a + BitVec.ofNat 64 q) = byteOf A q := by
  have e : q = 8 * (q / 8) + q % 8 := by omega_using []
  rw [e, byteOf_eq _ (by omega_using [hq, hn]) (by omega_using []), ← getElem!_eq _ (by omega_using [hq, hn]), ← h _ (by omega_using [hq]),
    byte_readW _ _ (by omega_using []), Offset.add_add]

theorem iterF_two (A : Spec.Sha3.State) : iterF 2 A = iterF 1 (keccakF A) := by
  unfold iterF
  generalize keccakF = f
  rfl

/-- A working space, by its lanes. -/
theorem started_of {m : Mem} {k : Nat}
    (ho : ∀ n < 2, ∀ i < 17, m.readW (at' σ (1152 * k + (840 + 136 * n + 8 * i))) 64 = (iterF (n + 1) (A0 (B σ k)))[i]!)
    (hs : ∀ i < 25, m.readW (at' σ (1152 * k + 8 * i)) 64 = (iterF 2 (A0 (B σ k)))[i]!) : Started m (at' σ (1152 * k)) (B σ k) := by
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by rw [VG.Proof.Sha3.bytesAt_length, VG.Proof.MlDsa.Sample.H_length]) fun p hp1 hp2 => ?_
    rw [VG.Proof.Sha3.bytesAt_length] at hp1
    have e2 := H_getD (B σ k) hp1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some] at e2
    rw [e2]
    have e : p = 136 * (p / 136) + p % 136 := by omega_using []
    have hq : p % 136 < 136 := by omega_using []
    have hn : p / 136 < 2 := by omega_using [hp1]
    have hb := bytes_of_lanes (m := m) (a := at' σ (1152 * k + (840 + 136 * (p / 136)))) (n := 17) (A := iterF (p / 136 + 1) (A0 (B σ k))) (by decide)
      (fun i hi => by rw [at'_add, Nat.add_assoc]; exact ho _ hn i hi) (q := p % 136) (by omega_using [])
    simp only [bytesAt, List.getElem_map, List.getElem_range, Offset.add_add]
    refine Eq.trans ?_ (hb.trans ((sByte_A0 (B_length k) hq).symm.trans (congrArg (sByte (B σ k)) e.symm)))
    rw [at'_add]
    exact congrArg (fun q => m (σ.gpr .rdx + BitVec.ofNat 64 q)) (by omega_using [])
  · refine VG.Proof.Sha3.ext_bytes fun q hq => ?_
    rw [VG.Proof.Sha3.byteOf_stateAt _ _ hq]
    exact (bytes_of_lanes (n := 25) (A := iterF 2 (A0 (B σ k))) (by decide) (fun i hi => by rw [at'_add]; exact hs i hi) hq).trans
      (congrArg (byteOf · q) ((iterF_two _).trans (congrArg (iterF 1) (padded_A0 (B_length k)).symm)))

theorem iter1 (A : Spec.Sha3.State) : iterF (0 + 1) A = keccakF A := iterF_succ 0 A
theorem iter2 (A : Spec.Sha3.State) : iterF 2 A = keccakF (keccakF A) := (iterF_succ 1 A).trans (congrArg keccakF (iter1 A))

theorem group_ok {fast : Bool} (hp : (sK v).pre σ) (g : G σ w b s₀) : WP isa (group w (permuteN w fast)) s₀ fun s' =>
    E σ w b s₀ s' ∧ ∀ K < nS w, Started s'.mem (at' σ (1152 * (b + K))) (B σ (b + K)) := by
  refine WP.seq (WP.mono (setup_ok hp g) fun s₁ h₁ => WP.seq (WP.mono (permute_ok hp g (S := fun K => A0 (B σ (b + K)))
    ⟨h₁.e, fun K hK i hi => h₁.lane K hK i hi trivial⟩) fun s₂ ⟨h₂, _⟩ => ?_))
  refine WP.seq (WP.mono (copy_ok hp g (by decide) (by decide) (by decide) h₂.e) fun s₃ c₃ => ?_)
  refine WP.seq (WP.mono (permute_ok hp g (h₂.copied g (by decide) c₃)) fun s₄ ⟨h₄, f₄⟩ => ?_)
  refine WP.seq (WP.mono (copy_ok hp g (by decide) (by decide) (by decide) h₄.e) fun s₅ c₅ => ?_)
  have h₅ := h₄.copied g (by decide) c₅
  refine WP.mono (copy_ok hp g (by decide) (by decide) (by decide) h₅.e) fun s₆ c₆ => ⟨(h₅.copied g (by decide) c₆).e, fun K hK => ?_⟩
  have hb := g.le
  refine started_of (fun n hn i hi => ?_) fun i hi => ?_
  · rw [c₆.old g (by decide) (by omega_using [hK, hb, hn, hi]) (.inr ⟨K, hK, _, rfl, by omega_using [hn, hi], .inr (by omega_using [])⟩)]
    rcases (by omega_using [hn] : n = 0 ∨ n = 1) with rfl | rfl
    · rw [c₅.old g (by decide) (by omega_using [hK, hb, hi]) (.inr ⟨K, hK, _, rfl, by omega_using [hi], .inl (by omega_using [hi])⟩),
        f₄.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (.inl (by omega_using [hK, hb, hi])) (by omega_using [hK, hb, hi]) (by decide)) (by decide)]
      rw [c₃.new h₂ hK (i := i) (by omega_using [hi]) (by omega_using [hi]) (by omega_using []), iter1]
    · rw [c₅.new h₄ hK (i := i) (by omega_using [hi]) (by omega_using [hi]) (by omega_using []), iter2]
  · rw [c₆.new h₅ hK hi (by omega_using [hi]) (by omega_using []), iter2]

/-! ## The function -/

/-- After the first `N` working spaces, before a group from working space `N`. -/
structure L (σ : State) (N : Nat) (s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ] σ.mem s.mem
  rdi : s.gpr .rdi = at' σ 9216
  r10 : s.gpr .r10 = σ.gpr .rdi
  r11 : s.gpr .r11 = at' σ (1152 * N)
  r9 : (s.gpr .r9).setWidth 32 = BitVec.ofNat 32 (rOf σ + 2 ^ 32 - N)
  done : ∀ k < N, Started s.mem (at' σ (1152 * k)) (B σ k)

theorem group_all {fast : Bool} (hp : (sK v).pre σ) {s : State} (h : L σ b s) (hb : b + nS w ≤ 4 * nOf σ) :
    WP isa (group w (permuteN w fast)) s fun s' => Keep [.rax, .rcx, .rdx, .rsi] s s' ∧ Frame [outR σ] σ.mem s'.mem ∧
      ∀ k < b + nS w, Started s'.mem (at' σ (1152 * k)) (B σ k) := by
  have hn := hp.2.2.2.2.2.2.1
  have hr := hp.2.2.2.2.2.2.2
  have hr2 := hp.2.2.2.2.2.1
  have g : G σ w b s := ⟨h.keep.2.1, h.keep.2.2, h.frame, h.rdi, h.r10, h.r11, by
    rw [h.r9]
    apply BitVec.eq_of_toNat_eq
    have h4 := nS_ge (w := w)
    simp only [BitVec.toNat_ofNat]
    omega_using [hb, hr, h4, hr2], by omega_using [hb, hn], by omega_using [hb, hr]⟩
  refine WP.mono (group_ok hp g) fun s' ⟨e, d⟩ => ⟨e.keep, h.frame.trans (e.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, gW_sub g.le r hr⟩),
    fun k hk => ?_⟩
  by_cases c : k < b
  · have hd : ∀ {a l : Nat}, a + l ≤ 1152 → ∀ r ∈ gW σ w b, Region.Disjoint ⟨at' σ (1152 * k + a), l⟩ r := fun ha r hr => by
      have hb8 := g.le
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Offset.disjoint _ (.inl (by omega_using [ha, c, hb8])) (by omega_using [ha, c, hb8]) (by decide)
      · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_range] at hK
        exact Offset.disjoint _ (.inl (by omega_using [ha, c])) (by omega_using [ha, c, hb8]) (by omega_using [hK, hb8])
    exact (h.done k c).frame e.frame (hd (a := 0) (by decide)) (by rw [at'_add]; exact hd (by decide))
  · obtain ⟨K, rfl⟩ : ∃ K, k = b + K := ⟨k - b, by omega_using [c]⟩
    exact d K (by omega_using [hk])

theorem pro_ok (σ : State) : WP isa (.block pro) σ fun s => L σ 0 s ∧ s.gpr .r8 = BitVec.ofNat 64 (nOf σ) := by
  refine WP.mono (WP.keep vol (Q := fun s => s.mem = σ.mem ∧ s.gpr .rdi = at' σ 9216 ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rdx ∧
    (s.gpr .r9).setWidth 32 = (σ.gpr .rsi).setWidth 32 ∧ s.gpr .r8 = BitVec.setWidth 64 ((σ.gpr .rcx).setWidth 32)) (by
      unfold pro
      xrun
      rfl) (by rfl)) fun s ⟨⟨hm, h1, h2, h3, h4, h5⟩, k⟩ => ⟨⟨k, by rw [hm]; exact Frame.refl _ _, h1, h2, ?_, ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
  · rw [h3, at', Nat.mul_zero, BitVec.add_zero]
  · rw [h4]
    apply BitVec.eq_of_toNat_eq
    have h : rOf σ < 2 ^ 32 := ((σ.gpr .rsi).setWidth 32).isLt
    rw [BitVec.toNat_ofNat, show ((σ.gpr .rsi).setWidth 32).toNat = rOf σ from rfl]
    omega_using [h]
  · rw [h5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem loop_ok (hp : (sK v).pre σ) {s : State} (h : L σ 0 s) (h8 : s.gpr .r8 = BitVec.ofNat 64 (nOf σ)) :
    WP isa (.loop (.seq (group false (permute4 false))
      (.block [.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * oWs))), .alu32 .sub .r9 (.imm 4), .alu .sub .r8 (.imm 1)])) .ne) s (L σ (4 * nOf σ)) := by
  have hn := hp.2.2.2.2.2.2.1
  have hr := hp.2.2.2.2.2.2.2
  refine wp_countdown (N := nOf σ) (cnt := .r8) (by omega_using [hn]) (by omega_using [hn]) (fun T => L σ (4 * T))
    (fun T hT u hu _ => WP.seq (WP.mono (group_all (w := false) (fast := false) hp hu
      (show 4 * T + 4 ≤ 4 * nOf σ by omega_using [hT])) fun u₁ ⟨k₁, f₁, d₁⟩ => ?_)) (fun _ h => h) h h8
  have e11 := (k₁.gpr (r := .r11) (by decide)).trans hu.r11
  have e9 := (congrArg (BitVec.setWidth 32) (k₁.gpr (r := .r9) (by decide))).trans hu.r9
  have e8 := k₁.gpr (r := .r8) (by decide)
  refine WP.mono (WP.keep [.r11, .r9, .r8] (Q := fun t => t.mem = u₁.mem ∧ t.gpr .r11 = at' σ (1152 * (4 * T) + 4608) ∧
    (t.gpr .r9).setWidth 32 = BitVec.ofNat 32 (rOf σ + 2 ^ 32 - 4 * T) - 4 ∧ t.gpr .r8 = u₁.gpr .r8 - 1 ∧ t.zf = some (u₁.gpr .r8 - 1 == 0)) (by
      xrun [e11, e9]
      exact at'_add _ 4608) (by rfl)) fun t ⟨⟨hm, a11, a9, a8, az⟩, k₂⟩ => ?_
  have k : Keep _ u t := k₁.trans k₂
  refine ⟨⟨(hu.keep.trans k).mono (by decide), by rw [hm]; exact f₁, (k.gpr (by decide)).trans hu.rdi, (k.gpr (by decide)).trans hu.r10,
    by rw [a11, show 1152 * (4 * T) + 4608 = 1152 * (4 * (T + 1)) by omega_using []], ?_, by rw [hm]; exact d₁⟩, by rw [a8, e8], by rw [az, e8]⟩
  rw [a9]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (4 : BitVec 32).toNat = 4 from rfl]
  omega_using [hT, hr]

/-- What is left before the end. -/
structure Fin (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ] σ.mem s.mem
  done : ∀ k < 4 * nOf σ, Started s.mem (at' σ (1152 * k)) (B σ k)

theorem end_ok {s : State} : WP isa (.block epi) s fun t => (t.mem = s.mem ∧ t.gpr .rax = 1) ∧ Keep [.rax] s t :=
  WP.keep _ (by unfold epi; xrun; rfl) (by rfl)

theorem fin_ok (hp : (sK true).pre σ) {s : State} (h : Fin σ s) : WP isa (.block epi) s fun s' => (sK true).post σ s' ∧ gprPreserved σ s' :=
  WP.mono end_ok fun s' ⟨⟨hm, ha⟩, k⟩ => ⟨⟨by rw [ha]; rfl, fun _ k hk => by rw [hm]; exact h.done k hk⟩,
    gprPreserved_of (h.keep.trans k) (by decide) (by rw [hm]; exact h.frame) (by simpa using hp.2.2.2.1)⟩

theorem correctI {fast : Bool} (σ : State) (hp : (sK true).pre σ) :
    ∃ t s', Exec isa (streamsI fast) σ t s' ∧ abiPreserved σ s' ∧ (sK true).post σ s' := by
  obtain ⟨t, s', he, hF⟩ : WP isa (streamsI fast) σ fun s' => (sK true).post σ s' ∧ gprPreserved σ s' := by
    cases fast
    · exact WP.seq (WP.mono (pro_ok σ) fun s₁ ⟨h₁, h8⟩ => WP.seq (WP.mono (loop_ok hp h₁ h8) fun s₂ h₂ => fin_ok hp ⟨h₂.keep, h₂.frame, h₂.done⟩))
    · refine WP.seq ?_
      rw [WP.block_append_iff]
      refine WP.mono (pro_ok σ) fun s₁ ⟨h₁, h8⟩ => WP.mono (WP.keep [.r8] (Q := fun t => t.mem = s₁.mem ∧
        t.zf = some (BitVec.ofNat 64 (nOf σ) - 1 == 0)) (by xrun [h8]) (by rfl)) fun s₂ ⟨⟨hm, hz⟩, k₂⟩ => ?_
      have h₂ : L σ 0 s₂ := ⟨(h₁.keep.trans k₂).mono (by decide), by rw [hm]; exact h₁.frame, (k₂.gpr (by decide)).trans h₁.rdi,
        (k₂.gpr (by decide)).trans h₁.r10, (k₂.gpr (by decide)).trans h₁.r11, by rw [k₂.gpr (by decide)]; exact h₁.r9, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      have go : ∀ w : Bool, nS w = 4 * nOf σ → WP isa (group w (permuteN w true)) s₂ (Fin σ) := fun w hw =>
        WP.mono (group_all hp h₂ (by omega_using [hw])) fun s' ⟨k, f, d⟩ => ⟨(h₂.keep.trans k).mono (by decide), f, fun k hk => d k (by omega_using [hk, hw])⟩
      refine WP.seq (WP.mono (WP.ite (M := isa) (BitVec.ofNat 64 (nOf σ) - 1 == 0) (show isa.eval .e s₂ = _ from hz)
        (fun h => go false ?_) (fun h => go true ?_)) fun _ h => fin_ok hp h)
      · rcases hp.2.2.2.2.2.2.1 with e | e
        · rw [e]; rfl
        · rw [e] at h; exact absurd h (by decide)
      · rcases hp.2.2.2.2.2.2.1 with e | e
        · rw [e] at h; exact absurd h (by decide)
        · rw [e]; rfl
  exact ⟨t, s', he, abiPreserved_of_exec (by cases fast <;> decide +kernel) he hF.2, hF.1⟩

theorem correct_base (σ : State) : ∃ t s', Exec isa streamsNone σ t s' ∧ abiPreserved σ s' ∧ (sK false).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.keep [.rax] (Q := fun t => t.mem = σ.mem ∧ t.gpr .rax = 0) (show WP isa streamsNone σ _ by unfold streamsNone; xrun) (by rfl)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hF.2 (by decide) (ws := [])
    (by rw [hF.1.1]; exact Frame.refl _ _) (by simp)), by rw [hF.1.2]; rfl, fun h => nomatch h⟩

theorem agree {v : Bool} (s₁ s₂ : State) (_ : (sK v).pre s₁) (_ : (sK v).pre s₂) (hq : (sK v).pub s₁ s₂) :
    X86_64.Taint.Agree (regsLo [.rdi, .rdx] [.rsi, .rcx]) s₁ s₂ :=
  agree_regsLo (by simpa using ⟨hq.1, hq.2.2.1⟩) (by simpa using ⟨hq.2.1, hq.2.2.2.1⟩)

theorem ctI {fast v : Bool} : ConstantTime isa (sK v).pre (sK v).pub (streamsI fast) := by
  cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

theorem ct_base {v : Bool} : ConstantTime isa (sK v).pre (sK v).pub streamsNone :=
  VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

theorem inline_eq (fast : Bool) : (streams fast).inline = streamsI fast := by cases fast <;> rfl

theorem inlineOk (fast : Bool) : (streams fast).InlineOk = true := by cases fast <;> decide +kernel

theorem correct {fast : Bool} : ∀ σ, (sK true).clear.pre σ → ∃ t s', Exec isa (streams fast) σ t s' ∧ abiPreserved σ s' ∧ (sK true).post σ s' :=
  ok_of_inline (inlineOk fast) (by rw [inline_eq]; exact correctI) fun σ b hv u hp hc h => ⟨h.1, fun ht k hk => (h.2 ht k hk).congr fun q hq => by
    have hn := hp.2.2.2.2.2.2.1
    rw [at'_add]
    exact State.patch_mem fun hx => hc (outR σ) (by rw [hp.2.1]; simp) _
      (Offset.contains_base _ (by omega_using [hk, hq, hn]) (by omega_using [hk, hq, hn])) hx⟩

theorem ct {fast : Bool} : ConstantTime isa (sK true).clear.pre (sK true).pub (streams fast) :=
  ct_of_inline (inlineOk fast) (fun s hs => by
    rw [inline_eq]
    obtain ⟨t, s', he, _⟩ := correctI (fast := fast) s hs
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2.2) (by rw [inline_eq]; exact ctI)

/-- A state satisfying the precondition. -/
def sat4 : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rdx => 0x4000 | .rsp => 0x2000 | .rsi => 3 | .rcx => 1 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x4000, 10912⟩]

theorem verified_of {v : Bool} {c : Prog isa} (hc : ∀ σ, (sK v).clear.pre σ → ∃ t s', Exec isa c σ t s' ∧ abiPreserved σ s' ∧ (sK v).post σ s')
    (ht : ConstantTime isa (sK v).clear.pre (sK v).pub c) : Verified X86_64.target c (streamsContract v X86_64.abi 8) :=
  Verified.of_correct (k := (sK v).clear) hc ht
    { pre := by
        intro s h
        refine ⟨?_, Sig.clear_of_pre h⟩
        sig_pre [streamsContract, streamsSig, sK, X86_64.abi, X86_64.argRegs] at h
        sig_split h
        rename_i h1 h2 h3 _ h5 _ _ _ h7 h8 h9
        exact ⟨h1, h2, h3, h5, h7, h8, h9, h⟩
      post := by
        intro s s' _ h
        sig_post [streamsContract, streamsSig, sK, X86_64.abi, X86_64.argRegs]
        exact h
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [streamsContract, streamsSig, sK, X86_64.abi, X86_64.argRegs] at h
        obtain ⟨hsp, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp⟩
      sat := by sig_implies_sat [streamsContract, streamsSig, sK, X86_64.abi, X86_64.argRegs] [sat4] using sat4 }

theorem streams_verified {fast : Bool} : Verified X86_64.target (streams fast) (streamsContract true X86_64.abi 8) :=
  verified_of correct ct

theorem streamsNone_verified : Verified X86_64.target streamsNone (streamsContract false X86_64.abi 8) :=
  verified_of (fun σ _ => correct_base σ) (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => ct_base s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1)

end VG.Proof.MlDsa.X86_64.Streams
