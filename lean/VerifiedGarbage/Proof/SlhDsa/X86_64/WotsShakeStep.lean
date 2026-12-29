module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeFill
public import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Avx

-- separate module: the permutation and the capture of a step, apart from the states' layout and the steps' loop.

/-!
# SLH-DSA (SHAKE) on x86-64: the permutation and the capture of a step

`perm_ok` is the call of the permutation of the eight states, and
`capture_ok` the values of a half going to its captured values, if its digit
is the number of steps done; both a byte at a time.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.Sha3 (keccakF)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl permute8C)
open VG.Proof.Sha3 (byteOf)
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd wp_vxor KState Lanes4)
open VG.Proof.SlhDsa.X86_64.Wots4 (Entry wp_range_flatMap laneA_eq oDigits_eq sext_ofNat)
open VG.Proof.SlhDsa.X86_64.WotsSha2 (at_off)

section
variable {S : Addr} {u : State}

/-! ## The permutation -/

/-- The address of byte `q` of state `k` of half `h`. -/
theorem ba_eq (S : Addr) (h k q : Nat) : at' S (oRow h (q / 8) + 8 * k + q % 8) = ba (at' S (800 * h)) k q := by
  rw [ba, at', at', Offset.add_add]
  exact congrArg _ (congrArg _ (by unfold oRow; omega_using []))

theorem permArgs_ok {Q : State → Prop} (hb : u.gpr .rbx = S)
    (k : ∀ u', u'.gpr .rdi = S → u'.gpr .rsi = at' S 800 → (∀ g, g ≠ .rdi → g ≠ .rsi → u'.gpr g = u.gpr g) → u'.mem = u.mem →
      u'.rd = u.rd → u'.wr = u.wr → Q u') : WP isa (.block permArgs) u Q := by
  refine wp_mov fun u₁ w₁ => wp_mov fun u₂ w₂ => wp_addi fun u₃ w₃ => WP.block_nil (k u₃ ?_ ?_ (fun g h₁ h₂ => ?_) ?_ ?_ ?_)
  · rw [w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr, hb]
  · rw [w₃.gpr, w₂.gpr, w₁.other _ (by decide), hb]; rfl
  · rw [w₃.other g h₂, w₂.other g h₂, w₁.other g h₁]
  · rw [w₃.mem, w₂.mem, w₁.mem]
  · rw [w₃.rd, w₂.rd, w₁.rd]
  · rw [w₃.wr, w₂.wr, w₁.wr]

theorem perm_ok (hw : InRegions u.wr S 65536) (hdi : u.gpr .rdi = S) (hsi : u.gpr .rsi = at' S 800)
    (hd : (below (u.gpr .rsp) 8).Disjoint ⟨S, 65536⟩) {A : Nat → Nat → KState}
    (hA : ∀ h < 2, ∀ k < 4, ∀ q < 200, u.mem (at' S (oRow h (q / 8) + 8 * k + q % 8)) = byteOf (A h k) q) :
    WP isa permute8C u fun u' =>
      (∀ h < 2, ∀ k < 4, ∀ q < 200, u'.mem (at' S (oRow h (q / 8) + 8 * k + q % 8)) = byteOf (keccakF (A h k)) q) ∧
      (∀ g, g ≠ .rax → g ≠ .rdx → u'.gpr g = u.gpr g) ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
      Frame [⟨S, 1600⟩, below (u.gpr .rsp) 8] u.mem u'.mem := by
  have s0 : at' S (800 * 0) = S := BitVec.add_zero _
  have ce : ∀ r, r ≠ .rsp → u.callEntry.gpr r = u.gpr r := fun r hr => State.callEntry_gpr u hr
  have fc : Frame [below (u.gpr .rsp) 8] u.mem u.callEntry.mem := ce_frame (s := u) u.rd u.wr
  have hA' : ∀ h < 2, ∀ k < 4, ∀ q < 200, u.callEntry.mem (ba (at' S (800 * h)) k q) = byteOf (A h k) q := fun h hh k hk q hq => by
    rw [← ba_eq, ← hA h hh k hk q hq]
    have := fc.bytes (R := ⟨at' S (oRow h (q / 8) + 8 * k + q % 8), 1⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (hd.sub_right (Offset.sub_base S (by unfold oRow; omega_using [hh, hk, hq]))).symm) (by show 1 ≤ 2 ^ 64; decide) (i := 0)
      (by show 0 < 1; decide)
    simpa using this
  have hpre : Sha3.X86_64.X4.Pre4 u.callEntry S (at' S 800) :=
    ⟨fun i hi => WotsSha2.inRegions_sub hw (by omega_using [hi]) (by decide), fun i hi => by
      rw [Offset.add_add]; exact WotsSha2.inRegions_sub hw (by omega_using [hi]) (by decide), Offset.base_disjoint _ (by decide) (by decide)⟩
  have l0 : Lanes4 u.callEntry.mem S fun k => A (k / 4) (k % 4) := lanes4_of_bytes fun k hk q hq => by
    have := hA' 0 (by decide) k hk q hq
    rw [s0] at this
    rw [this, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  have l1 : Lanes4 u.callEntry.mem (at' S 800) fun k => A ((k + 4) / 4) ((k + 4) % 4) := lanes4_of_bytes fun k hk q hq => by
    rw [show (k + 4) / 4 = 1 by omega_using [hk], show (k + 4) % 4 = k by omega_using [hk]]
    exact hA' 1 (by decide) k hk q hq
  refine WP.callBody (WP.mono (Sha3.X86_64.X4R.permute8R_ok hpre ((ce _ (by decide)).trans hdi) ((ce _ (by decide)).trans hsi) l0 l1)
    fun u' ⟨hl, hl', hf, hrd, hwr, hg⟩ => ?_)
  have fS : Frame [⟨S, 1600⟩] u.callEntry.mem u'.mem := hf.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
  have o : ∀ r, r ≠ .rsp → (u'.setReg .rsp (u.gpr .rsp)).gpr r = u'.gpr r := fun r hr => by simp [State.setReg, hr]
  refine ⟨(hg _ (by decide) (by decide)).trans (State.callEntry_rsp u), ?_, fun h hh k hk q hq => ?_, fun g h₁ h₂ => ?_, hrd, hwr,
    (fc.sub fun r hr => ⟨r, List.mem_cons_of_mem _ hr, fun _ h => h⟩).trans (fS.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; exact .head _, fun _ h => h⟩)⟩
  · refine (fS.readW (r := below (u.gpr .rsp) 8) (by simp [Region.Contains]) (fun r hr => ?_) (by decide)).trans ?_
    · rw [List.mem_singleton.mp hr]; exact hd.sub_right (Region.sub_prefix (by decide))
    · rw [State.callEntry_mem]; exact Mem.readW_writeW_self64 _ _ _
  · show u'.mem _ = _
    rw [ba_eq]
    rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl
    · rw [s0, byte_of_lanes4 hl hk hq, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · refine (byte_of_lanes4 hl' hk hq).trans ?_
      rw [show (k + 4) / 4 = 1 by omega_using [hk], show (k + 4) % 4 = k by omega_using [hk]]
  · by_cases e : g = .rsp
    · subst e; simp [State.setReg]
    · rw [o g e, hg g h₁ h₂, ce g e]

/-! ## The capture -/

/-- Row `x` of the captured values. -/
def oC (m x : Nat) : Nat := 3296 + 128 * (x / 2) + m + 32 * (x % 2)

/-- The rows of the captured values in the lane `A` of index `k`. -/
abbrev CR (S : Addr) (m k : Nat) : Region := ⟨at' S (3296 + 128 * k + m), 64⟩

abbrev CRs (S : Addr) (m : Nat) : List Region := (List.range 4).map (CR S m)

/-- What the captured values are not in. -/
theorem cr_keep {m₀ m₁ : Mem} {m b : Nat} (hf : Frame (CRs S m) m₀ m₁) (hm : m ≤ 64) (hb : b < 3296 ∨ 3808 ≤ b) (hb' : b < 65536) :
    m₁ (at' S b) = m₀ (at' S b) := by
  have := hf.bytes (R := ⟨at' S b, 1⟩) (fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hk
    exact Entry.dscr (by omega_using [hb, this, hm]) (by omega_using [hb']) (by omega_using [this, hm])) (by show 1 ≤ 2 ^ 64; decide) (i := 0)
    (by show 0 < 1; decide)
  simpa using this

theorem mask_ok : ∀ z : BitVec 8, (BitVec.setWidth 64 (0 : BitVec 32) -
    (z.setWidth 64 - BitVec.signExtend 64 (1 : BitVec 32)) >>> 63 : BitVec 64) = if z = 0 then BitVec.allOnes 64 else 0 := by decide +kernel

theorem mask_byte {j : Nat} (hj : j < 8) (P : Prop) [Decidable P] :
    ((if P then BitVec.allOnes 64 else 0 : BitVec 64)).extractLsb' (8 * j) 8 = if P then BitVec.allOnes 8 else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]
    revert j; decide
  · rw [ite_eq_right h, ite_eq_right h]; exact BitVec.extractLsb'_zero

theorem sel (x y : Byte) (P : Prop) [Decidable P] : y ^^^ ((x ^^^ y) &&& (if P then BitVec.allOnes 8 else 0)) = if P then x else y := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h, BitVec.and_allOnes, BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [ite_eq_right h, ite_eq_right h, show (x ^^^ y) &&& (0 : Byte) = 0 from BitVec.and_zero]; exact BitVec.xor_zero

theorem wp_vand {is : List Instr} {Q : State → Prop} {d a b : XReg}
    (k : ∀ s', VUpd u s' d (fun i => q4 u a i &&& q4 u b i) → WP isa (.block is) s' Q) : WP isa (.block (vb .vpand d a b :: is)) u Q :=
  WP.cons rfl (k _ (VUpd.vbin _ _ _ _ _ fun _ _ => BitVec.extractLsb'_and))

theorem ea_digitOp {i h : Nat} (hb : u.gpr .rbx = S) (hi : u.gpr .r13 = BitVec.ofNat 64 i) :
    u.ea (digitOp h) = at' S (Layout.oDigits + (i + h)) := by
  have e : BitVec.ofInt 64 ((Layout.oDigits + h : Nat) : Int) = BitVec.ofNat 64 (Layout.oDigits + h) := BitVec.ofInt_natCast ..
  simp only [State.ea, digitOp, hb, hi, e, BitVec.mul_one]
  rw [Offset.add_add]
  exact congrArg _ (congrArg _ (by omega_using []))

variable {Λ : Layout} {c i t h : Nat}

theorem oCap_eq (hc : nw Λ = c) (w : Nat) : oCap Λ h w = oC Λ.msgOff (c * h + w) := by
  unfold oCap oC; rw [hc, laneA_eq]

theorem capture_ok (hc : nw Λ = c) (c4 : c ≤ 4) (hm : Λ.msgOff ≤ 64) (hh : h < 2) (a : At S u) (h13 : u.gpr .r13 = BitVec.ofNat 64 i)
    (h14 : u.gpr .r14 = BitVec.ofNat 64 t) (hi : i ≤ 100) (ht : t < 16) :
    WP isa (.block (capture Λ h)) u fun u' => K (CRs S Λ.msgOff) u u' ∧ ∀ x < 8, ∀ k < 4, ∀ d < 8,
      u'.mem (at' S (oC Λ.msgOff x + 8 * k + d)) = if (c * h ≤ x ∧ x < c * h + c) ∧ u.mem (at' S (Layout.oDigits + (i + h))) = BitVec.ofNat 8 t then
        u.mem (at' S (oRow h (x - c * h) + 8 * k + d)) else u.mem (at' S (oC Λ.msgOff x + 8 * k + d)) := by
  have hch : c * h ≤ 4 := by
    rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl
    · rw [Nat.mul_zero]; decide
    · rw [Nat.mul_one]; exact c4
  unfold capture
  rw [hc, List.append_assoc]
  refine wp_movzx8 (ea_digitOp a.rbx h13) (a.rw (by rw [oDigits_eq]; omega_using [hh, hi])) fun u₁ w₁ => wp_xor fun u₂ w₂ =>
    wp_subi fun u₃ w₃ => wp_shr (by decide) (by decide) fun u₄ w₄ => wp_mov32i fun u₅ w₅ => wp_sub fun u₆ w₆ => ?_
  have k₆ : K [] u u₆ := ((((K.upd [] w₁ (.inl rfl)).trans (K.upd [] w₂ (.inl rfl))).trans (K.upd [] w₃ (.inl rfl))).trans
    (K.upd [] w₄ (.inl rfl))).trans ((K.upd [] w₅ (.inr rfl)).trans (K.upd [] w₆ (.inr rfl)))
  have m₆ : u₆.mem = u.mem := by rw [w₆.mem, w₅.mem, w₄.mem, w₃.mem, w₂.mem, w₁.mem]
  generalize hD : u.mem (at' S (Layout.oDigits + (i + h))) = D
  have cx : u₆.gpr .rcx = if D = BitVec.ofNat 8 t then BitVec.allOnes 64 else 0 := by
    rw [w₆.gpr, w₅.gpr, w₅.other _ (by decide), w₄.gpr, w₃.gpr, w₂.gpr, w₁.gpr, w₁.other _ (by decide), h14, hD,
      show D.setWidth 64 ^^^ BitVec.ofNat 64 t = (D ^^^ BitVec.ofNat 8 t).setWidth 64 by
        rw [BitVec.setWidth_xor, show (BitVec.ofNat 8 t).setWidth 64 = BitVec.ofNat 64 t by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [ht]], mask_ok]
    exact ite_congr (propext ⟨fun e => BitVec.xor_eq_zero_iff.mp e, fun e => BitVec.xor_eq_zero_iff.mpr e⟩) (fun _ => rfl) fun _ => rfl
  refine wp_splat fun u₇ k₇ _ m₇ _ v₇ => ?_
  have rows : ∀ {b}, b < 3296 → ∀ {m₁ : Mem}, Frame (CRs S Λ.msgOff) u.mem m₁ → m₁ (at' S b) = u.mem (at' S b) := fun hb _ f =>
    cr_keep f hm (Or.inl hb) (by omega_using [hb])
  refine WP.mono (wp_range_flatMap (P := fun n u' => K (CRs S Λ.msgOff) u u' ∧
      (∀ k < 4, ∀ j < 8, rb u' .xmm1 k j = if D = BitVec.ofNat 8 t then BitVec.allOnes 8 else 0) ∧ ∀ x < 8, ∀ k < 4, ∀ d < 8,
      u'.mem (at' S (oC Λ.msgOff x + 8 * k + d)) = if (c * h ≤ x ∧ x < c * h + n) ∧ D = BitVec.ofNat 8 t then
        u.mem (at' S (oRow h (x - c * h) + 8 * k + d)) else u.mem (at' S (oC Λ.msgOff x + 8 * k + d))) c ⟨?_, fun k hk j hj => ?_, fun x _ k _ d _ => ?_⟩
    fun w hw v ⟨kv, one, cap⟩ => ?_) fun v q => ⟨q.1, q.2.2⟩
  · exact (k₆.trans k₇).sub fun _ h => absurd h List.not_mem_nil
  · rw [v₇ k hk j, cx]; exact mask_byte hj _
  · rw [ite_eq_right (fun q => by have := q.1; omega_using [this]), m₇, m₆]
  have hx : c * h + w < 8 := by omega_using [hch, hw, c4]
  have hr : oRow h w + 32 ≤ 1600 := oRow_le hh (by omega_using [hw, c4])
  have ho : oC Λ.msgOff (c * h + w) + 32 ≤ 3808 := by unfold oC; omega_using [hx, hm]
  rw [oCap_eq hc]
  have a₀ := kv.at a
  refine wp_ld a₀ (by omega_using [hr]) fun v₁ k₁ m₁ q₁ r₁ => ?_
  refine wp_ld (k₁.at a₀) (by omega_using [ho]) fun v₂ k₂ m₂ q₂ r₂ => ?_
  refine wp_vxor fun v₃ r₃ => wp_vand fun v₄ r₄ => wp_vxor fun v₅ r₅ => ?_
  have k₅ : K [] v v₅ := (k₁.trans k₂).trans (((K.vupd [] r₃).trans (K.vupd [] r₄)).trans (K.vupd [] r₅))
  have m₅ : v₅.mem = v.mem := by rw [r₅.mem, r₄.mem, r₃.mem, m₂, m₁]
  refine wp_sto (k₅.at a₀) (by omega_using [ho]) fun v₆ k₆ q₆ r₆ => WP.block_nil ⟨?_, fun k hk j hj => ?_, fun x hx' k hk d hd => ?_⟩
  · refine kv.trans ((k₅.sub fun _ h => absurd h List.not_mem_nil).trans (k₆.sub fun r hr => ?_))
    rw [List.mem_singleton.mp hr]
    refine ⟨CR S Λ.msgOff ((c * h + w) / 2), List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega_using [hx]), rfl⟩, ?_⟩
    unfold oC
    rw [show at' S (3296 + 128 * ((c * h + w) / 2) + Λ.msgOff + 32 * ((c * h + w) % 2)) =
      at' S (3296 + 128 * ((c * h + w) / 2) + Λ.msgOff) + BitVec.ofNat 64 (32 * ((c * h + w) % 2)) from (Offset.add_add ..).symm]
    exact Offset.sub_base _ (by omega_using [])
  · rw [rb, q₆, r₅.other _ (by decide) k hk, r₄.other _ (by decide) k hk, r₃.other _ (by decide) k hk, q₂ _ (by decide) k hk,
      q₁ _ (by decide) k hk]
    exact one k hk j hj
  · by_cases e : x = c * h + w
    · subst e
      have rc := r₂ k hk d hd
      rw [m₁, cap _ hx k hk d hd, ite_eq_right (fun q => by have := q.1; omega_using [this])] at rc
      have rv := r₁ k hk d hd
      rw [rows (by omega_using [hr, hk, hd]) kv.frame] at rv
      have o₁ := one k hk d hd
      rw [r₆ k hk d hd, rb, r₅.val k hk, BitVec.extractLsb'_xor, r₄.val k hk, BitVec.extractLsb'_and, r₃.val k hk, BitVec.extractLsb'_xor,
        r₄.other _ (by decide) k hk, r₃.other _ (by decide) k hk, r₃.other _ (by decide) k hk, q₂ .xmm0 (by decide) k hk,
        q₂ .xmm1 (by decide) k hk, q₁ .xmm1 (by decide) k hk,
        show (q4 v₂ .xmm2 k).extractLsb' (8 * d) 8 = _ from rc, show (q4 v₁ .xmm0 k).extractLsb' (8 * d) 8 = _ from rv,
        show (q4 v .xmm1 k).extractLsb' (8 * d) 8 = _ from o₁, sel, show c * h + w - c * h = w by omega_using []]
      exact ite_congr (propext ⟨fun q => ⟨by omega_using [], q⟩, fun q => q.2⟩) (fun _ => rfl) fun _ => rfl
    · rw [byte_keep k₆.frame (by unfold oC; omega_using [e, hk, hd, hm]) (by omega_using [ho]) (by unfold oC; omega_using [hx', hk, hd, hm]), m₅,
        cap x hx' k hk d hd]
      exact ite_congr (propext ⟨fun q => ⟨by have := q.1; omega_using [this], q.2⟩, fun q => ⟨by have := q.1; omega_using [this, e], q.2⟩⟩)
        (fun _ => rfl) fun _ => rfl

end

end VG.Proof.SlhDsa.X86_64.WotsShake
