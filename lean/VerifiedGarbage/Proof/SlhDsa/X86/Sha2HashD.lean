module

public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashR
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Build
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Impl.SlhDsa.X86.Sha2

/-!
# SLH-DSA (SHA2) on x86 (32-bit): the digest `H_msg(R, PK.seed, PK.root, M′)`

Untrusted: everything here is checked by Lean. `hashD rA`: SHA-256 of
`R ‖ PK.seed ‖ PK.root ‖ M′` (`hashM_piece`) to MGF1's seed at `oMb + 32`;
`R` (at the address in the argument word `rA`) and `PK.seed` copied before
it and the counter 0 after it (`mgfPrep`, `copy_ok`); and SHA-256 of the
seed to `oDigest`: MGF1-SHA-256's first block, of which `H_msg` is the first
`m ≤ 32` bytes (`hMsg_eq`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sha2Hash

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha256 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Sha2 (oHs oHw oKp oIh oMb mgfPrep)
open VG.Proof.Pbkdf2.Stream.X86 (HashOK)

/-- MGF1-SHA-256 of a seed, for a mask of `m ≤ 32` bytes: the first block's
first `m` bytes. -/
theorem mgf1_eq {m : Nat} (h0 : 0 < m) (h32 : m ≤ 32) (seed : List Byte) :
    Spec.Mgf1.mgf1 Spec.Mgf1.sha256 seed m = (Spec.Sha256.hash (seed ++ [0, 0, 0, 0])).take m := by
  simp only [Spec.Mgf1.mgf1, Spec.Mgf1.sha256, show (m + 32 - 1) / 32 = 1 by omega_arith]
  have e : Spec.Rsa.i2osp 0 4 = [0, 0, 0, 0] := by decide
  show List.take m (Spec.Sha256.hash (seed ++ Spec.Rsa.i2osp 0 4) ++ []) = _
  rw [List.append_nil, e]

/-- `H_msg` of a SHA2 parameter set of category 1, with `m ≤ 32`. -/
theorem hMsg_eq {p : Spec.SlhDsa.Params} (hf : p.family = .sha2) (hc : p.category = 1) (h0 : 0 < p.m)
    (h32 : p.m ≤ 32) (R pkSeed pkRoot M : List Byte) :
    Spec.SlhDsa.hMsg p R pkSeed pkRoot M =
      (Spec.Sha256.hash (R ++ pkSeed ++ Spec.Sha256.hash (R ++ pkSeed ++ pkRoot ++ M) ++ [0, 0, 0, 0])).take p.m := by
  simp only [Spec.SlhDsa.hMsg, hf, hc, ite_true, mgf1_eq h0 h32]

namespace HEnv

variable (E : HEnv)

/-- `copyWords .ebx d₂ sr d₁ w`: the `4 w` bytes `f` at `B` (the address
in `sr`, plus `d₁`) to `scratch + d₂`, a free region apart from them. -/
theorem copy_ok {s₀ t : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {sr : Reg} (hsr : sr ≠ .eax) {SB : BitVec 32}
    (hs : t.gpr sr = SB) {d₁ d₂ w : Nat} (hd₂ : d₂ + 4 * w ≤ 65536) (hfit : SB.toNat + d₁ + 4 * w ≤ 2 ^ 32)
    (hin : ∀ u, E.C s₀ u → Covers [⟨SB.setWidth 64 + BitVec.ofNat 64 d₁, 4 * w⟩] (u.rd ++ u.wr))
    {f : Nat → Byte} (hsrc : ∀ j < 4 * w, t.mem (SB.setWidth 64 + BitVec.ofNat 64 (d₁ + j)) = f j)
    (hd : Region.Disjoint ⟨SB.setWidth 64 + BitVec.ofNat 64 d₁, 4 * w⟩ ⟨E.sat s₀ d₂, 4 * w⟩)
    (hfree : E.Free s₀ ⟨E.sat s₀ d₂, 4 * w⟩) {Q : State → Prop}
    (k : ∀ t', E.C s₀ t' → (∀ r, r ≠ .eax → t'.gpr r = t.gpr r) →
      (∀ j < 4 * w, t'.mem (E.sat s₀ d₂ + BitVec.ofNat 64 j) = f j) → Frame [⟨E.sat s₀ d₂, 4 * w⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.X86.copyWords .ebx d₂ sr d₁ w)) t Q := by
  have hn := E.nS h₀
  have hb := E.ebx h₀ hc
  let D : Region := ⟨E.sat s₀ d₂, 4 * w⟩
  let Inv : Nat → State → Prop := fun i u => E.C s₀ u ∧ (∀ r, r ≠ .eax → u.gpr r = t.gpr r) ∧
    Thash4Sha2.Cont u.mem (E.sat s₀ d₂) f (4 * i) ∧ Frame [D] t.mem u.mem
  refine WP.mono (wp_range_flatMap (M := isa) Inv (fun i u hi ⟨c, g, ct, fr⟩ => ?_) w (Nat.le_refl _) t
    ⟨hc, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j), Frame.refl _ _⟩)
    fun u ⟨c, g, ct, fr⟩ => k u c g ct fr
  have ea₁ : addr SB (d₁ + 4 * i) = SB.setWidth 64 + BitVec.ofNat 64 (d₁ + 4 * i) :=
    Proof.MlKem.X86.ea_off (by omega_arith)
  have ea₂ : addr (E.S s₀) (d₂ + 4 * i) = E.sat s₀ d₂ + BitVec.ofNat 64 (4 * i) := by
    rw [E.addr_sat h₀ (by omega_arith), E.sat_add]
  refine wp_ldm (B := SB) (o := d₁ + 4 * i) (by rw [g sr hsr, hs]) (by
    rw [ea₁]
    exact hin u c _ _ ⟨_, List.mem_singleton_self _, by
      simp only [Region.Contains]
      rw [show SB.setWidth 64 + BitVec.ofNat 64 (d₁ + 4 * i) = SB.setWidth 64 + BitVec.ofNat 64 d₁ +
        BitVec.ofNat 64 (4 * i) by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat], Offset.add_sub_cancel_left,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith⟩) fun u₂ v₂ => ?_
  refine wp_stm (B := E.S s₀) (o := d₂ + 4 * i) (by rw [v₂.other _ (by decide), g _ (by decide), hb])
    (by rw [v₂.wr, ea₂, ← E.sat_add]; exact E.inScr h₀ c (by omega_arith)) fun u₃ m₃ => WP.block_nil ?_
  have fr₃ : Frame [D] u.mem u₃.mem := by
    rw [m₃.mem, v₂.mem, ea₂]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  refine ⟨E.keep h₀ c (by rw [m₃.rd, v₂.rd]) (by rw [m₃.wr, v₂.wr]) (by rw [m₃.gpr, v₂.other _ (by decide)])
      (by rw [m₃.gpr, v₂.other _ (by decide)]) fr₃ fun r hr => ?_,
    fun r hr => by rw [m₃.gpr, v₂.other _ hr, g r hr], ?_, fr.trans fr₃⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact hfree
  · rw [m₃.mem, v₂.mem, ea₂, v₂.gpr, show 4 * (i + 1) = 4 * i + 4 by omega_arith]
    refine Thash4Sha2.cont_writeW32 ct (by omega_arith) fun j hj => ?_
    rw [ea₁, ← Mem.readW_byte _ _ hj, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [fr _ fun r hr hcon => ?_]
    · rw [Nat.add_assoc]; exact hsrc _ (by omega_arith)
    · simp only [List.mem_singleton] at hr; subst hr
      refine hd _ ?_ hcon
      simp only [Region.Contains]
      rw [show SB.setWidth 64 + BitVec.ofNat 64 (d₁ + 4 * i + j) = SB.setWidth 64 + BitVec.ofNat 64 d₁ +
        BitVec.ofNat 64 (4 * i + j) by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc],
        Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith

end HEnv

theorem bytesAt_add (m : Mem) (a : Addr) (n k : Nat) :
    bytesAt m a (n + k) = bytesAt m a n ++ bytesAt m (a + BitVec.ofNat 64 n) k := by
  simp only [Spec.Sha256.bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem map_getD {l : List Byte} {n : Nat} (hl : l.length = n) : (List.range n).map (fun j => l.getD j 0) = l := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem cont_bytes {m : Mem} {B : Addr} {l : List Byte} {n : Nat} (hl : l.length = n)
    (h : ∀ j < n, m (B + BitVec.ofNat 64 j) = l.getD j 0) : bytesAt m B n = l := by
  rw [← map_getD hl]
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

theorem getD_bytes {m : Mem} {B : Addr} {n : Nat} {l : List Byte} (h : bytesAt m B n = l) {j : Nat} (hj : j < n) :
    m (B + BitVec.ofNat 64 j) = l.getD j 0 := by
  rw [← h]; simp [Spec.Sha256.bytesAt, List.getD_eq_getElem?_getD, hj]

theorem mgfPrep_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) : mgfPrep p = mgfPrep Spec.SlhDsa.sha2_128s := by
  unfold mgfPrep; rw [h16]; rfl

theorem tt_mgf {p : Spec.SlhDsa.Params} (h16 : p.n = 16) :
    (VG.X86.taint.check (τr [.esp, .ebx, .esi]) (.block (mgfPrep p)) (.block [] 1024)).isSome = true := by
  rw [mgfPrep_eq h16]; rfl

namespace HEnv

variable (E : HEnv)

/-- MGF1's seed: `R` (16 bytes at the address in `esi`, argument `i`) and
`PK.seed` before the inner hash at `oMb + 32`, the counter 0 after it. -/
theorem mgf_piece {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {K : State → State → Prop}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame [⟨E.sat s₀ oMb, 68⟩] s.mem s'.mem → K s₀ s')
    {i : Nat} (hi : i < 8) {Rv Seed Inner : State → List Byte}
    (hr : E.PieceOk (.mem (Impl.SlhDsa.X86.argAt i)) 16 (fun s₀ => E.A s₀ i) Rv)
    (hRd : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(E.A s₀ i).setWidth 64, 16⟩ ⟨E.sat s₀ oMb, 68⟩)
    (hSl : ∀ s₀, E.Pre s₀ → (Seed s₀).length = 16)
    (hSeed : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ Layout.oPkSeed) 16 = Seed s₀)
    (hfree : ∀ s₀, E.Pre s₀ → ∀ o l, oMb ≤ o → o + l ≤ oMb + 68 → E.Free s₀ ⟨E.sat s₀ o, l⟩) :
    Piece E.Pre E.Pub
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (E.sat s₀ (oMb + 32)) 32 = Inner s₀ ∧ s.gpr .esi = E.A s₀ i)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (E.sat s₀ oMb) 68 = Rv s₀ ++ Seed s₀ ++ Inner s₀ ++ [0, 0, 0, 0])
      (.block (mgfPrep p)) := by
  have o5 : oMb = 37216 := rfl
  have os : Layout.oPkSeed = 3232 := rfl
  refine Piece.taint [.esp, .ebx, .esi] (fun s₀ t h₀ ⟨hc, hk, hin, hesi⟩ => ?_)
    (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _, _, he⟩ ⟨hc', _, _, he'⟩ r hr => ?_) (tt_mgf h16)
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact E.ebx_agree h₀ h₀' hq hc hc' _ (by simp)
    · exact E.ebx_agree h₀ h₀' hq hc hc' _ (by simp)
    · rw [he, he', (E.pub h₀ h₀' hq).2.2 i hi]
  have hn := E.nS h₀
  have hb := E.ebx h₀ hc
  have hRl := hr.vlen s₀ h₀
  have hRv := hr.val s₀ t h₀ hc
  have hfit := hr.fit s₀ h₀
  simp only [mgfPrep, h16, Nat.reduceDiv]
  rw [WP.block_append_iff]
  -- `R`
  refine WP.mono (E.copy_ok (w := 4) (d₁ := 0) (d₂ := oMb) (f := fun j => (Rv s₀).getD j 0) h₀ hc (by decide) hesi
    (by omega_arith) (by omega_arith) (fun u c => by rw [BitVec.add_zero]; exact hr.cov s₀ u h₀ c)
    (fun j hj => by rw [Nat.zero_add]; exact getD_bytes hRv (by omega_arith))
    (by rw [BitVec.add_zero]; exact (hRd s₀ h₀).sub_right (Offset.sub _ (Nat.le_refl _) (by omega_arith)))
    (hfree s₀ h₀ oMb 16 (Nat.le_refl _) (by omega_arith)) fun t₁ c₁ g₁ ct₁ fr₁ => ?_) fun _ h => h
  rw [WP.block_append_iff]
  -- `PK.seed`
  refine WP.mono (E.copy_ok (w := 4) (d₁ := Layout.oPkSeed) (d₂ := oMb + 16) (sr := .ebx) (SB := E.S s₀)
    (f := fun j => (Seed s₀).getD j 0) h₀ c₁ (by decide) (by rw [g₁ _ (by decide), hb]) (by omega_arith) (by omega_arith)
    (fun u c => Covers.right (E.covScr h₀ c (by omega_arith)))
    (fun j hj => by
      show t₁.mem (E.sat s₀ (Layout.oPkSeed + j)) = _
      rw [E.sat_add, fr₁.bytes (R := ⟨E.sat s₀ Layout.oPkSeed, 16⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith))
        (show (16 : Nat) ≤ 2 ^ 64 by decide) (by omega_arith)]
      exact getD_bytes (hSeed s₀ t h₀ hc) (by omega_arith))
    (E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith))
    (hfree s₀ h₀ (oMb + 16) 16 (by omega_arith) (by omega_arith)) fun t₂ c₂ g₂ ct₂ fr₂ => ?_) fun _ h => h
  -- the counter
  refine wp_movi fun t₃ u₃ => ?_
  refine wp_stm (B := E.S s₀) (o := oMb + 64) (by rw [u₃.other _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hb])
    (by rw [u₃.wr, E.addr_sat h₀ (by omega_arith)]; exact E.inScr h₀ c₂ (by omega_arith)) fun t₄ m₄ => WP.block_nil ?_
  have fr₄ : Frame [⟨E.sat s₀ (oMb + 64), 4⟩] t₃.mem t₄.mem := by
    rw [m₄.mem, E.addr_sat h₀ (by omega_arith)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 4)
  have c₄ : E.C s₀ t₄ := E.keep h₀ (E.ctx_upd h₀ c₂ (by decide) (by decide) u₃) m₄.rd m₄.wr (by rw [m₄.gpr])
    (by rw [m₄.gpr]) fr₄ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hfree s₀ h₀ _ _ (by omega_arith) (by omega_arith)
  -- the frame of the whole block
  have frA : Frame [⟨E.sat s₀ oMb, 68⟩] t.mem t₄.mem := by
    refine ((fr₁.sub fun r hr => ?_).trans (fr₂.sub fun r hr => ?_)).trans
      ((show Frame [⟨E.sat s₀ oMb, 68⟩] t₂.mem t₃.mem by rw [u₃.mem]; exact Frame.refl _ _).trans
        (fr₄.sub fun r hr => ?_)) <;>
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_arith) (by omega_arith)⟩
  refine ⟨c₄, hK s₀ t t₄ h₀ hk c₄ frA, ?_⟩
  -- the 68 bytes
  rw [show (68 : Nat) = 16 + 16 + 32 + 4 from rfl, bytesAt_add, bytesAt_add, bytesAt_add]
  simp only [← E.sat_add, Nat.reduceAdd]
  have k₄ : ∀ {o l : Nat}, o + l ≤ oMb + 64 → oMb ≤ o → bytesAt t₄.mem (E.sat s₀ o) l = bytesAt t₃.mem (E.sat s₀ o) l :=
    fun h₁ h₂ => bytesAt_frame' fr₄ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact E.disjScr s₀ (.inl h₁) (by omega_arith) (by omega_arith)) (by omega_arith)
  rw [k₄ (by omega_arith) (Nat.le_refl _), k₄ (by omega_arith) (by omega_arith), k₄ (by omega_arith) (by omega_arith),
    u₃.mem]
  have r1 : bytesAt t₂.mem (E.sat s₀ oMb) 16 = Rv s₀ := by
    rw [bytesAt_frame' fr₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith)]
    exact cont_bytes hRl ct₁
  have r2 : bytesAt t₂.mem (E.sat s₀ (oMb + 16)) 16 = Seed s₀ := cont_bytes (hSl s₀ h₀) ct₂
  have r3 : bytesAt t₂.mem (E.sat s₀ (oMb + 32)) 32 = Inner s₀ := by
    rw [bytesAt_frame' fr₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact E.disjScr s₀ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith),
      bytesAt_frame' fr₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact E.disjScr s₀ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith)]
    exact hin
  have r4 : bytesAt t₄.mem (E.sat s₀ (oMb + 64)) 4 = [0, 0, 0, 0] := by
    rw [m₄.mem, E.addr_sat h₀ (by omega_arith), u₃.gpr]
    refine cont_bytes rfl fun j hj => ?_
    rw [Mem.readW_byte (Mem.writeW t₃.mem (E.sat s₀ (oMb + 64)) (0 : BitVec 32)) _ hj, Mem.readW_writeW_self32]
    rcases (by omega_arith : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [r1, r2, r3, r4]

end HEnv

theorem tt_finDig : (VG.X86.taint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Sha2.finBlk
    [.mov .eax (.imm (BitVec.ofNat 32 (2 * 16 + 36)))] (Impl.SlhDsa.X86.scr .edx Layout.oDigest))) (.block [] 1024)).isSome =
    true := rfl

namespace HEnv

variable (E : HEnv)

section
variable {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

/-- What `hashD` may change: the hashes' buffers in `scratch`, the stack
below `esp`, and the digest's 32 bytes. -/
abbrev DF (s₀ : State) : List Region := [⟨E.sat s₀ oHs, 512⟩, E.KB s₀, ⟨E.sat s₀ Layout.oDigest, 32⟩]

/-- MGF1's seed's region. -/
abbrev mbR (s₀ : State) : Region := ⟨E.sat s₀ oMb, 68⟩

include hS hWb in
/-- `hashD` for `n = 16`: the first block of MGF1-SHA-256 of
`R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)` to `oDigest`, with `R`
the 16 bytes at argument `i`, `PK.seed` and `PK.root` the 16 bytes at
`oPkSeed` and `oPkRoot` in every state of `C`, and `M′` the two bytes at
`oHdr`, the context string and the message, from the buffers from `oKp` on
and the digest's bytes, which are free. -/
theorem hashD_piece {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hf : f.hs = H)
    (hF : H.F = 32) (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {K : State → State → Prop}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.DF s₀) s.mem s'.mem → K s₀ s')
    {i : Nat} (hi : i < 8) {Rv Seed Root Hdr Ctx Msg : State → List Byte}
    (hr : E.PieceOk (.mem (Impl.SlhDsa.X86.argAt i)) 16 (fun s₀ => E.A s₀ i) Rv)
    (ttR : (VG.X86.taint.check (τr [.esp, .ebx]) (.block [.mov .esi (.mem (Impl.SlhDsa.X86.argAt i))])
      (.block [] 1024)).isSome = true)
    (hRd : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(E.A s₀ i).setWidth 64, 16⟩ (E.mbR s₀))
    (hSl : ∀ s₀, E.Pre s₀ → (Seed s₀).length = 16) (hRl : ∀ s₀, E.Pre s₀ → (Root s₀).length = 16)
    (hSeed : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ Layout.oPkSeed) 16 = Seed s₀)
    (hRoot : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ Layout.oPkRoot) 16 = Root s₀)
    (hh : E.PieceOk (.scr Impl.SlhDsa.X86.Shake.oHdr) 2
      (fun s₀ => E.S s₀ + BitVec.ofNat 32 Impl.SlhDsa.X86.Shake.oHdr) Hdr)
    (hc : E.DataOk 3 4 Ctx) (hm : E.DataOk 1 2 Msg)
    (hlen : ∀ s₀, E.Pre s₀ → 50 + (E.A s₀ 4).toNat + (E.A s₀ 2).toNat < 2 ^ 32)
    (hbuf : ∀ s₀, E.Pre s₀ → ∀ o l, oKp ≤ o → o + l ≤ oMb + 68 → E.Free s₀ ⟨E.sat s₀ o, l⟩)
    (hdig : ∀ s₀, E.Pre s₀ → E.Free s₀ ⟨E.sat s₀ Layout.oDigest, 32⟩) :
    Piece E.Pre E.Pub (fun s₀ s => E.C s₀ s ∧ K s₀ s)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (E.sat s₀ Layout.oDigest) 32 =
        Spec.Sha256.hash (Rv s₀ ++ Seed s₀ ++
          Spec.Sha256.hash (Rv s₀ ++ Seed s₀ ++ Root s₀ ++ (Hdr s₀ ++ Ctx s₀ ++ Msg s₀)) ++ [0, 0, 0, 0]))
      (Impl.SlhDsa.X86.Sha2.hashD p f (Impl.SlhDsa.X86.argAt i)) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  have o3 : oKp = 37120 := rfl
  have o5 : oMb = 37216 := rfl
  have od : Layout.oDigest = 30304 := rfl
  have os : Layout.oPkSeed = 3232 := rfl
  have or' : Layout.oPkRoot = 3264 := rfl
  have h5 : hashLen = 256 := rfl
  subst hf
  unfold Impl.SlhDsa.X86.Sha2.hashD
  rw [h16]
  have sub_df : ∀ s₀ {o l : Nat}, oHs ≤ o → o + l ≤ oHs + 512 → ∃ r' ∈ E.DF s₀, Region.Sub ⟨E.sat s₀ o, l⟩ r' :=
    fun s₀ _ _ h₁ h₂ => ⟨_, List.mem_cons_self .., Offset.sub _ h₁ h₂⟩
  let qs : List (Impl.SlhDsa.X86.Shake.Arg × Nat × (State → BitVec 32) × (State → List Byte)) :=
    [(.mem (Impl.SlhDsa.X86.argAt i), 16, fun s₀ => E.A s₀ i, Rv),
      (.scr Layout.oPkSeed, 16, fun s₀ => E.S s₀ + BitVec.ofNat 32 Layout.oPkSeed, Seed),
      (.scr Layout.oPkRoot, 16, fun s₀ => E.S s₀ + BitVec.ofNat 32 Layout.oPkRoot, Root)]
  let inner : State → List Byte := fun s₀ =>
    Spec.Sha256.hash ((qs.flatMap fun q => q.2.2.2 s₀) ++ Hdr s₀ ++ Ctx s₀ ++ Msg s₀)
  have hq : ∀ q ∈ qs, E.PieceOk q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hr
    · exact E.pieceOk_scr (o := Layout.oPkSeed) (l := 16) (.inl (by omega_arith)) (by omega_arith) hSl hSeed
    · exact E.pieceOk_scr (o := Layout.oPkRoot) (l := 16) (.inl (by omega_arith)) (by omega_arith) hRl hRoot
  -- the inner hash
  refine Piece.seq (E.hashM_piece hH hS hWb rfl hF hD hhash (K := K) (O := fun s₀ => E.sat s₀ (oMb + 2 * 16))
    (fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk hc (fr.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact sub_df s₀ (Nat.le_refl _) (by omega_arith)
      · exact sub_df s₀ (by omega_arith) (by omega_arith)
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact sub_df s₀ (by omega_arith) (by omega_arith)))
    qs hq (by simp only [qs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_arith) hh hc hm
    (fun s₀ h₀ => by
      have := hlen s₀ h₀
      simp only [qs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_arith)
    (E.outOk_scr (o := oMb + 2 * 16) (by omega_arith) (by omega_arith)
      (fun s₀ h₀ => hbuf s₀ h₀ _ _ (by omega_arith) (by omega_arith)) (fun _ => rfl))) ?_
  -- `R`'s address
  refine Piece.seq (B := fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (E.sat s₀ (oMb + 32)) 32 = inner s₀ ∧
      s.gpr .esi = E.A s₀ i) (Piece.taint [.esp, .ebx] (fun s₀ t h₀ ⟨hc, hk, hb⟩ => ?_)
    (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => E.ebx_agree h₀ h₀' hq hc hc') ttR) ?_
  · rw [← List.append_nil [Instr.mov .esi (.mem (Impl.SlhDsa.X86.argAt i))]]
    exact (E.mv_arg (d := .esi) (by decide) (by decide) hi).2.2 s₀ t h₀ hc [] _ fun t' u => WP.block_nil
      ⟨E.ctx_upd h₀ hc (by decide) (by decide) u, hK s₀ t t' h₀ hk (E.ctx_upd h₀ hc (by decide) (by decide) u)
        (fun x _ => by rw [u.mem]), by rw [u.mem]; exact hb, u.gpr⟩
  -- MGF1's seed
  refine Piece.seq (E.mgf_piece h16 (K := K) (fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk hc (fr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_df s₀ (by omega_arith) (by omega_arith)))
    hi hr hRd hSl hSeed (fun s₀ h₀ o l h₁ h₂ => hbuf s₀ h₀ o l (by omega_arith) h₂)) ?_
  -- its hash
  let seedB : State → List Byte := fun s₀ => Rv s₀ ++ Seed s₀ ++ inner s₀ ++ [0, 0, 0, 0]
  let E5 := E.pin E.mbR seedB (fun s₀ _ => E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith))
    (fun s₀ h₀ => E.kbScr h₀ (by omega_arith)) (fun _ => by show (68 : Nat) ≤ 2 ^ 64; decide)
  have hK5 : ∀ s₀ s s', E5.Pre s₀ → K s₀ s → E5.C s₀ s' →
      Frame (E5.HF s₀ (E.sat s₀ Layout.oDigest)) s.mem s'.mem → K s₀ s' :=
    fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk (And.left hc) (fr.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact sub_df s₀ (Nat.le_refl _) (by omega_arith)
      · exact sub_df s₀ (by omega_arith) (by omega_arith)
      · exact ⟨E.KB s₀, by simp, fun _ h => h⟩
      · exact ⟨⟨E.sat s₀ Layout.oDigest, 32⟩, by simp, fun _ h => h⟩)
  have hsl : ∀ s₀, E.Pre s₀ → (seedB s₀).length = 68 := fun s₀ h₀ => by
    simp only [seedB, List.length_append, hr.vlen s₀ h₀, hSl s₀ h₀, inner, hash_length, List.length_cons,
      List.length_nil]
  refine Piece.seq ((E5.init_piece hH hS (O := fun s₀ => E.sat s₀ Layout.oDigest) hK5).mono
    (fun s₀ s _ h => ⟨And.intro h.1 h.2.2, h.2.1⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (E5.upd_piece hH hS hWb hK5 (fun _ => 0) (fun s₀ => E.S s₀ + BitVec.ofNat 32 oMb) (fun _ => 68)
    (E5.mv_imm (by decide) (by decide) _) (E5.mv_scr (by decide) (by decide) _) (E5.mv_imm (by decide) (by decide) _)
    (tt_scrPiece oMb 68 0) (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, by rw [(E.pub h₀ h₀' hq').1], rfl⟩)
    (fun s₀ h₀ => ⟨by decide, by decide, E.pieceScr h₀ (.inr (by omega_arith)) (by omega_arith)⟩)
    (fun s₀ s h₀ hc => by
      rw [E.sat_eq h₀ (by omega_arith)]; exact Covers.right (E.covScr h₀ (And.left hc) (by omega_arith)))
    (fun _ => []) seedB (fun _ _ => rfl) (fun s₀ s h₀ hc => by rw [E.sat_eq h₀ (by omega_arith)]; exact And.right hc)) ?_
  refine (E5.fin_piece hH hS hWb hK5 hF hD hhash (fun _ => 68) (fun s₀ => E.S s₀ + BitVec.ofNat 32 Layout.oDigest)
    (E5.mv_imm (by decide) (by decide) _) (E5.mv_scr (by decide) (by decide) _) (tt_finDig)
    (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, by rw [(E.pub h₀ h₀' hq').1]⟩) (fun s₀ h₀ => E.sat_eq h₀ (by omega_arith))
    (fun s₀ h₀ => ⟨by decide, by rw [E.sat_toNat h₀ (by omega_arith)]; have := E.nS h₀; omega_arith,
      E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith),
      E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith), E.kbScr h₀ (by omega_arith),
      hdig s₀ h₀, E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)⟩)
    (fun s₀ s h₀ hc => E.covScr h₀ (And.left hc) (by omega_arith)) _ (fun s₀ h₀ => by
      rw [List.nil_append, hsl s₀ h₀])).mono (fun _ _ _ h => h) fun s₀ s h₀ h => ⟨And.left h.1, h.2.1, ?_⟩
  rw [h.2.2]
  simp only [seedB, inner, qs, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end

end HEnv

end VG.Proof.SlhDsa.X86.Sha2Hash
