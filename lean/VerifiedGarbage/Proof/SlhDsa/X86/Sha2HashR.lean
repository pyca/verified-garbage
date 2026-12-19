module

public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashCall
public import VerifiedGarbage.Spec.SlhDsa
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Build
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Impl.SlhDsa.X86.Sha2
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: `R`, which only `sign` computes; `verify` needs only the digest (`Sha2HashD`)

/-!
# SLH-DSA (SHA2) on x86 (32-bit): `R = PRF_msg(SK.prf, addrnd, M′)`

Untrusted: everything here is checked by Lean. `padKey` writes the key
`SK.prf` (16 bytes at `oSkPrf`) padded to a block and XORed with `ipad` or
`opad` to `oKp` (`padKey_piece`); `hashR` is HMAC-SHA-256 from them: the
inner hash of `K₀ ⊕ ipad`, `addrnd` and `M′` (`hashM_piece`) to `oIh`, then
the outer hash of `K₀ ⊕ opad` and the inner hash to the signature's first 32
bytes (`hashR_piece`), in any environment (`HEnv`) where the key's bytes
are fixed and the buffers from `oKp` free.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sha2Hash

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha256 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Sha2 (oHs oHw oKp oIh oMb padKey)
open VG.Proof.Pbkdf2.Stream.X86 (HashOK)

/-- Byte `j` of the key `K` padded to a block and XORed with `pb`. -/
abbrev kbyte (K : List Byte) (pb : Byte) (j : Nat) : Byte := (K ++ List.replicate 48 0).getD j 0 ^^^ pb

theorem xorPad_eq {K : List Byte} (hK : K.length = 16) (pb : Byte) :
    (List.range 64).map (kbyte K pb) = Spec.Hmac.xorPad (K ++ List.replicate 48 0) pb := by
  apply List.ext_getElem (by simp [Spec.Hmac.xorPad, hK])
  intro i h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, Spec.Hmac.xorPad, kbyte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < (K ++ List.replicate 48 0).length by simp [hK]; omega), Option.getD_some]

theorem hmac_eq {K : List Byte} (hK : K.length = 16) (text : List Byte) :
    Spec.Hmac.hmac Spec.Hmac.sha256 K text =
      Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad ++
        Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad ++ text)) := by
  simp only [Spec.Hmac.hmac, Spec.Hmac.hmacBlockKey, Spec.Hmac.blockKey, Spec.Hmac.sha256, hK,
    show ¬ (64 < 16) by decide, ite_false]

theorem extract_xor32 (x y : BitVec 32) (k : Nat) :
    (x ^^^ y).extractLsb' k 8 = x.extractLsb' k 8 ^^^ y.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem sum_map4 {α : Type} (l : List α) : (l.map fun _ => 4).sum = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega_arith

theorem hash_length (m : List Byte) : (Spec.Sha256.hash m).length = 32 := by
  simp only [Spec.Sha256.hash, Spec.Sha256.finalHash, Spec.Sha256.wordBytes, List.length_flatMap, List.length_cons,
    List.length_nil, sum_map4, Vector.length_toList]

theorem bytesAt_frame' {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n := by
  simp only [Spec.Sha256.bytesAt]
  exact List.map_congr_left fun i hi => hf.bytes (R := ⟨a, n⟩) hd hn (List.mem_range.mp hi)

private theorem cont_bytesAt {m : Mem} {B : Addr} {f : Nat → Byte} {n : Nat} (h : Thash4Sha2.Cont m B f n) :
    bytesAt m B n = (List.range n).map f :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

namespace HEnv

variable (E : HEnv)

/-- A part of `scratch` is readable and writable. -/
theorem inScr {s₀ t : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions t.wr (E.sat s₀ o) n :=
  ⟨_, E.scrW h₀ hc, Offset.contains_base _ h (by omega_arith)⟩

theorem inScr' {s₀ t : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (t.rd ++ t.wr) (E.sat s₀ o) n :=
  let ⟨r, hr, hc'⟩ := E.inScr h₀ hc h
  ⟨r, List.mem_append_right _ hr, hc'⟩

theorem addr_sat {s₀ : State} (h₀ : E.Pre s₀) {o : Nat} (ho : o < 65536) : addr (E.S s₀) o = E.sat s₀ o :=
  E.sat_eq h₀ ho

theorem sat_add (s₀ : State) (a b : Nat) : E.sat s₀ (a + b) = E.sat s₀ a + BitVec.ofNat 64 b := by
  simp only [sat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The padded key's block. -/
abbrev kpR (s₀ : State) : Region := ⟨E.sat s₀ oKp, 64⟩

/-- `padKey` for `n = 16`: the key `Kp s₀`, the 16 bytes at `oSkPrf` in
every state of `C`, padded to a block and XORed with the byte `pb` of which
`pad` is four, at `oKp`, a free region. -/
theorem padKey_piece {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {pad : BitVec 32} {pb : Byte}
    (hpb : ∀ i < 4, pad.extractLsb' (8 * i) 8 = pb) {K : State → State → Prop}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame [E.kpR s₀] s.mem s'.mem → K s₀ s')
    (Kp : State → List Byte)
    (hKey : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ Layout.oSkPrf) 16 = Kp s₀)
    (hfree : ∀ s₀, E.Pre s₀ → E.Free s₀ (E.kpR s₀))
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (padKey p pad)) (.block [] 1024)).isSome = true) :
    Piece E.Pre E.Pub (fun s₀ s => E.C s₀ s ∧ K s₀ s)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧
        bytesAt s.mem (E.sat s₀ oKp) 64 = Spec.Hmac.xorPad (Kp s₀ ++ List.replicate 48 0) pb)
      (.block (padKey p pad)) := by
  refine pieceSse [.esp, .ebx] (fun s₀ t h₀ ⟨hc, hk⟩ => ?_)
    (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => E.ebx_agree h₀ h₀' hq hc hc') tt
  have ok : oKp = 37120 := rfl
  have os : Layout.oSkPrf = 3200 := rfl
  have hKl : (Kp s₀).length = 16 := by rw [← hKey s₀ t h₀ hc, Spec.Sha256.bytesAt, List.length_map, List.length_range]
  have hb := E.ebx h₀ hc
  -- the invariant: `C`, the registers but `eax`, and the bytes so far
  let Inv : Nat → State → Prop := fun k u => E.C s₀ u ∧ u.gpr .ebx = E.S s₀ ∧ u.gpr .ecx = pad ∧
    Thash4Sha2.Cont u.mem (E.sat s₀ oKp) (kbyte (Kp s₀) pb) k ∧ Frame [E.kpR s₀] t.mem u.mem
  have st : ∀ k u (v : BitVec 32), k + 4 ≤ 64 → Inv k u → (∀ i < 4, v.extractLsb' (8 * i) 8 = kbyte (Kp s₀) pb (k + i)) →
      ∀ u', Mupd u u' (u.mem.writeW (addr (E.S s₀) (oKp + k)) v) → Inv (k + 4) u' := by
    intro k u v hk ⟨c, eb, ec, ct, fr⟩ hv u' m
    have ea : addr (E.S s₀) (oKp + k) = E.sat s₀ oKp + BitVec.ofNat 64 k := by
      rw [E.addr_sat h₀ (by omega_arith), E.sat_add]
    have fr' : Frame [E.kpR s₀] u.mem u'.mem := by
      rw [m.mem, ea]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    refine ⟨E.keep h₀ c m.rd m.wr (by rw [m.gpr]) (by rw [m.gpr]) fr' fun r hr => ?_, by rw [m.gpr]; exact eb,
      by rw [m.gpr]; exact ec, ?_, fr.trans fr'⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact hfree s₀ h₀
    · rw [m.mem, ea]; exact Thash4Sha2.cont_writeW32 ct (by omega_arith) hv
  simp only [padKey, h16, Nat.reduceDiv, Nat.reduceSub, List.cons_append]
  refine wp_movi fun t₁ u₁ => ?_
  have c₁ := E.ctx_upd h₀ hc (by decide) (by decide) u₁
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k u => Inv (4 * k) u) (fun k u hk ⟨c, eb, ec, ct, fr⟩ => ?_) 4
    (Nat.le_refl _) t₁
    ⟨c₁, by rw [u₁.other _ (by decide)]; exact hb, u₁.gpr, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun x _ => by rw [u₁.mem]⟩) fun u hu => ?_
  · -- a word of the key
    refine wp_ldm (B := E.S s₀) (o := Layout.oSkPrf + 4 * k) eb
      (by rw [E.addr_sat h₀ (by omega_arith)]; exact E.inScr' h₀ c (by omega_arith)) fun u₂ v₂ => ?_
    refine wp_xor fun u₃ v₃ => ?_
    refine wp_stm (B := E.S s₀) (o := oKp + 4 * k) (by rw [v₃.other _ (by decide), v₂.other _ (by decide), eb])
      (by rw [v₃.wr, v₂.wr, E.addr_sat h₀ (by omega_arith)]; exact E.inScr h₀ c (by omega_arith)) fun u₄ m₄ => ?_
    refine WP.block_nil ?_
    have i₃ : Inv (4 * k) u₃ := by
      refine ⟨E.keep h₀ c (by rw [v₃.rd, v₂.rd]) (by rw [v₃.wr, v₂.wr])
        (by rw [v₃.other _ (by decide), v₂.other _ (by decide)]) (by rw [v₃.other _ (by decide), v₂.other _ (by decide)])
        (rs := []) (fun x _ => by rw [v₃.mem, v₂.mem]) (fun _ h => absurd h List.not_mem_nil),
        by rw [v₃.other _ (by decide), v₂.other _ (by decide), eb],
        by rw [v₃.other _ (by decide), v₂.other _ (by decide), ec], by rw [v₃.mem, v₂.mem]; exact ct,
        by rw [v₃.mem, v₂.mem]; exact fr⟩
    have := st (4 * k) u₃ (u₃.gpr .eax) (by omega_arith) i₃ (fun i hi => ?_) u₄ m₄
    · rw [show 4 * (k + 1) = 4 * k + 4 by omega_arith]; exact this
    · rw [v₃.gpr, v₂.other .ecx (by decide), v₂.gpr, ec, extract_xor32, hpb i hi, E.addr_sat h₀ (by omega_arith),
        ← Mem.readW_byte _ _ hi, kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hKl]; omega_arith)]
      have hk' := congrArg (fun l => l.getD (4 * k + i) 0) (hKey s₀ u h₀ c)
      simp only [Spec.Sha256.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show 4 * k + i < 16 by omega_arith), Option.map_some, Option.getD_some] at hk'
      rw [← hk', E.sat_add, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · -- the pad's twelve words
    rw [List.map_eq_flatMap]
    refine WP.mono (wp_range_flatMap (M := isa) (fun k u => Inv (16 + 4 * k) u) (fun k u hk h => ?_) 12 (Nat.le_refl _) u
      (by rw [show 16 + 4 * 0 = 4 * 4 from rfl]; exact hu)) fun u' ⟨c, _, _, ct, fr⟩ => ⟨c, hK s₀ t u' h₀ hk c fr, ?_⟩
    · refine wp_stm (B := E.S s₀) (o := oKp + 16 + 4 * k) h.2.1
        (by rw [E.addr_sat h₀ (by omega_arith)]; exact E.inScr h₀ h.1 (by omega_arith)) fun u₄ m₄ => WP.block_nil ?_
      have := st (16 + 4 * k) u _ (by omega_arith) h (fun i hi => ?_) u₄ (by rw [Nat.add_assoc] at m₄; exact m₄)
      · rw [show 16 + 4 * (k + 1) = 16 + 4 * k + 4 by omega_arith]; exact this
      · rw [h.2.2.1, hpb i hi, kbyte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hKl]; omega_arith), hKl, List.getElem?_replicate]
        simp only [show 16 + 4 * k + i - 16 < 48 by omega_arith, ite_true, Option.getD_some]
        apply BitVec.eq_of_getLsbD_eq; intro q hq; simp
    · rw [cont_bytesAt ct, xorPad_eq hKl]

end HEnv

theorem padKey_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (pad : BitVec 32) :
    padKey p pad = padKey Spec.SlhDsa.sha2_128s pad := by
  unfold padKey; rw [h16]; rfl

theorem tt_ipad {p : Spec.SlhDsa.Params} (h16 : p.n = 16) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (padKey p 0x36363636)) (.block [] 1024)).isSome = true := by
  rw [padKey_eq h16]; rfl

theorem tt_opad {p : Spec.SlhDsa.Params} (h16 : p.n = 16) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (padKey p 0x5c5c5c5c)) (.block [] 1024)).isSome = true := by
  rw [padKey_eq h16]; rfl

theorem tt_scrPiece (o l c : Nat) : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Sha2.updBlk
    [.mov .edi (.imm (BitVec.ofNat 32 c))] (Impl.SlhDsa.X86.Shake.Arg.set .edx (.scr o))
    [.mov .ecx (.imm (BitVec.ofNat 32 l))])) (.block [] 1024)).isSome = true := rfl

namespace HEnv

variable (E : HEnv)

/-- What `hashR` may change: the hashes' buffers in `scratch`, the stack
below `esp`, and the signature's first 32 bytes. -/
abbrev RF (s₀ : State) : List Region := [⟨E.sat s₀ oHs, 512⟩, E.KB s₀, ⟨(E.A s₀ 6).setWidth 64, 32⟩]

/-- A piece in `scratch`, from `oKp` on. -/
theorem pieceScr {s₀ : State} (h₀ : E.Pre s₀) {o l : Nat} (h₁ : o + l ≤ oHs ∨ oHs + hashLen ≤ o) (h₂ : o + l < 65536) :
    (E.S s₀ + BitVec.ofNat 32 o).toNat + l ≤ 2 ^ 32 ∧
      Region.Disjoint ⟨(E.S s₀ + BitVec.ofNat 32 o).setWidth 64, l⟩ (E.stR s₀) ∧
      Region.Disjoint ⟨(E.S s₀ + BitVec.ofNat 32 o).setWidth 64, l⟩ (E.wkR s₀) ∧
      (E.KB s₀).Disjoint ⟨(E.S s₀ + BitVec.ofNat 32 o).setWidth 64, l⟩ := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  have hl : hashLen = 256 := rfl
  rw [E.sat_toNat h₀ (by omega_arith), E.sat_eq h₀ (by omega_arith)]
  exact ⟨by have := E.nS h₀; omega_arith, E.disjScr s₀ (by omega_arith) (by omega_arith) (by omega_arith),
    E.disjScr s₀ (by omega_arith) (by omega_arith) (by omega_arith), E.kbScr h₀ (by omega_arith)⟩

/-- A piece in `scratch`, from `oKp` on, whose bytes are `W s₀` in every state of `C`. -/
theorem pieceOk_scr {o l : Nat} (h₁ : o + l ≤ oHs ∨ oHs + hashLen ≤ o) (h₂ : o + l < 65536) {W : State → List Byte}
    (hl : ∀ s₀, E.Pre s₀ → (W s₀).length = l)
    (hv : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ o) l = W s₀) :
    E.PieceOk (.scr o) l (fun s₀ => E.S s₀ + BitVec.ofNat 32 o) W := by
  have o1 : oHs = 36864 := rfl
  have h5 : hashLen = 256 := rfl
  refine ⟨E.mv_scr (by decide) (by decide) o, fun c => tt_scrPiece o l c, by omega_arith,
    fun s₀ s₀' h₀ h₀' hq => by rw [(E.pub h₀ h₀' hq).1], fun s₀ h₀ => (E.pieceScr h₀ h₁ h₂).1,
    fun s₀ h₀ => (E.pieceScr h₀ h₁ h₂).2.1, fun s₀ h₀ => (E.pieceScr h₀ h₁ h₂).2.2.1,
    fun s₀ h₀ => (E.pieceScr h₀ h₁ h₂).2.2.2, fun s₀ s h₀ hc => ?_, hl, fun s₀ s h₀ hc => ?_⟩
  · rw [E.sat_eq h₀ (by omega_arith)]; exact Covers.right (E.covScr h₀ hc (by omega_arith))
  · rw [E.sat_eq h₀ (by omega_arith)]; exact hv s₀ s h₀ hc

/-- The output of a `finalize` in `scratch`, from `oKp` on, in free bytes. -/
theorem outOk_scr {o : Nat} (h₁ : oHs + hashLen ≤ o) (h₂ : o + 32 < 65536)
    (hf : ∀ s₀, E.Pre s₀ → E.Free s₀ ⟨E.sat s₀ o, 32⟩)
    (tt : ∀ c, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Sha2.finBlk
      [.mov .eax (.mem (Impl.SlhDsa.X86.argAt 4)), .alu .add .eax (.mem (Impl.SlhDsa.X86.argAt 2)),
        .alu .add .eax (.imm (BitVec.ofNat 32 c))] (Impl.SlhDsa.X86.Shake.Arg.set .edx (.scr o)))) (.block [] 1024)).isSome =
      true) :
    E.OutOk (fun c => [.mov .eax (.mem (Impl.SlhDsa.X86.argAt 4)), .alu .add .eax (.mem (Impl.SlhDsa.X86.argAt 2)),
      .alu .add .eax (.imm (BitVec.ofNat 32 c))]) (.scr o) (fun s₀ => E.S s₀ + BitVec.ofNat 32 o)
      (fun s₀ => E.sat s₀ o) := by
  have o1 : oHs = 36864 := rfl
  have h5 : hashLen = 256 := rfl
  have o2 : oHw = 36960 := rfl
  refine ⟨E.mv_scr (by decide) (by decide) o, tt, fun s₀ s₀' h₀ h₀' hq => by
    rw [(E.pub h₀ h₀' hq).1], fun s₀ h₀ => E.sat_eq h₀ (by omega_arith), fun s₀ h₀ => ?_, fun s₀ h₀ => ?_,
    fun s₀ h₀ => ?_, fun s₀ h₀ => ?_, hf, fun s₀ s h₀ hc => E.covScr h₀ hc (by omega_arith)⟩
  · rw [E.sat_toNat h₀ (by omega_arith)]; have := E.nS h₀; omega_arith
  · exact E.disjScr s₀ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact E.disjScr s₀ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact E.kbScr h₀ (by omega_arith)

end HEnv

namespace HEnv

variable (E : HEnv)

section
variable {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

/-- The inner hash's region. -/
abbrev ihR (s₀ : State) : Region := ⟨E.sat s₀ oIh, 32⟩

include hS hWb in
/-- `hashR` for `n = 16`: `HMAC-SHA-256(SK.prf, addrnd ‖ M′)` to the
signature's first 32 bytes (at argument 6), with `SK.prf` the 16 bytes
`Kp s₀` at `oSkPrf` in every state of `C`, `addrnd` the 16 bytes at argument
5, and `M′` the two bytes at `oHdr`, the context string and the message, from
the buffers from `oKp` on, which are free. -/
theorem hashR_piece {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hf : f.hs = H)
    (hF : H.F = 32) (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {K : State → State → Prop}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.RF s₀) s.mem s'.mem → K s₀ s')
    (Kp : State → List Byte) (hKl : ∀ s₀, E.Pre s₀ → (Kp s₀).length = 16)
    (hKey : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem (E.sat s₀ Layout.oSkPrf) 16 = Kp s₀)
    (hbuf : ∀ s₀, E.Pre s₀ → ∀ o l, oKp ≤ o → o + l ≤ oMb → E.Free s₀ ⟨E.sat s₀ o, l⟩)
    {Rnd Hdr Ctx Msg : State → List Byte}
    (hr : E.PieceOk (.mem (Impl.SlhDsa.X86.argAt 5)) 16 (fun s₀ => E.A s₀ 5) Rnd)
    (hh : E.PieceOk (.scr Impl.SlhDsa.X86.Shake.oHdr) 2
      (fun s₀ => E.S s₀ + BitVec.ofNat 32 Impl.SlhDsa.X86.Shake.oHdr) Hdr)
    (hc : E.DataOk 3 4 Ctx) (hm : E.DataOk 1 2 Msg)
    (hlen : ∀ s₀, E.Pre s₀ → 82 + (E.A s₀ 4).toNat + (E.A s₀ 2).toNat < 2 ^ 32)
    (ho : E.OutOk (fun _ => [.mov .eax (.imm 96)]) (.mem (Impl.SlhDsa.X86.argAt 6)) (fun s₀ => E.A s₀ 6)
      (fun s₀ => (E.A s₀ 6).setWidth 64))
    (hsig : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(E.A s₀ 6).setWidth 64, 32⟩ ⟨E.sat s₀ oKp, 96⟩) :
    Piece E.Pre E.Pub (fun s₀ s => E.C s₀ s ∧ K s₀ s)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem ((E.A s₀ 6).setWidth 64) 32 =
        Spec.Hmac.hmac Spec.Hmac.sha256 (Kp s₀) (Rnd s₀ ++ (Hdr s₀ ++ Ctx s₀ ++ Msg s₀)))
      (Impl.SlhDsa.X86.Sha2.hashR p f) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  have o3 : oKp = 37120 := rfl
  have o4 : oIh = 37184 := rfl
  have o5 : oMb = 37216 := rfl
  have h5 : hashLen = 256 := rfl
  subst hf
  unfold Impl.SlhDsa.X86.Sha2.hashR
  rw [h16]
  -- regions
  have hw1 : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨E.sat s₀ oHs, hashLen⟩ (E.kpR s₀) :=
    fun s₀ _ => E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  have hk1 : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint (E.kpR s₀) := fun s₀ h₀ => E.kbScr h₀ (by omega_arith)
  have hw2 : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨E.sat s₀ oHs, hashLen⟩ (E.ihR s₀) :=
    fun s₀ _ => E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  have hk2 : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint (E.ihR s₀) := fun s₀ h₀ => E.kbScr h₀ (by omega_arith)
  have kpih : ∀ s₀, Region.Disjoint (E.kpR s₀) (E.ihR s₀) :=
    fun s₀ => E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  have sub_rf : ∀ s₀ {o l : Nat}, oHs ≤ o → o + l ≤ oHs + 512 → ∃ r' ∈ E.RF s₀, Region.Sub ⟨E.sat s₀ o, l⟩ r' :=
    fun s₀ _ _ h₁ h₂ => ⟨_, List.mem_cons_self .., Offset.sub _ h₁ h₂⟩
  have kb_rf : ∀ s₀, ∃ r' ∈ E.RF s₀, Region.Sub (E.KB s₀) r' := fun s₀ => ⟨_, by simp, fun _ h => h⟩
  have sig_rf : ∀ s₀, ∃ r' ∈ E.RF s₀, Region.Sub ⟨(E.A s₀ 6).setWidth 64, 32⟩ r' := fun s₀ => ⟨_, by simp, fun _ h => h⟩
  let ipK : State → List Byte := fun s₀ => Spec.Hmac.xorPad (Kp s₀ ++ List.replicate 48 0) Spec.Hmac.ipad
  let opK : State → List Byte := fun s₀ => Spec.Hmac.xorPad (Kp s₀ ++ List.replicate 48 0) Spec.Hmac.opad
  have hipl : ∀ s₀, E.Pre s₀ → (ipK s₀).length = 64 := fun s₀ h₀ => by simp [ipK, Spec.Hmac.xorPad, hKl s₀ h₀]
  have hopl : ∀ s₀, E.Pre s₀ → (opK s₀).length = 64 := fun s₀ h₀ => by simp [opK, Spec.Hmac.xorPad, hKl s₀ h₀]
  let E1 := E.pin E.kpR ipK hw1 hk1 (fun _ => by show (64 : Nat) ≤ 2 ^ 64; decide)
  let qs : List (Impl.SlhDsa.X86.Shake.Arg × Nat × (State → BitVec 32) × (State → List Byte)) :=
    [(.scr oKp, 64, fun s₀ => E.S s₀ + BitVec.ofNat 32 oKp, ipK), (.mem (Impl.SlhDsa.X86.argAt 5), 16,
      fun s₀ => E.A s₀ 5, Rnd)]
  let inner : State → List Byte := fun s₀ =>
    Spec.Sha256.hash ((qs.flatMap fun q => q.2.2.2 s₀) ++ Hdr s₀ ++ Ctx s₀ ++ Msg s₀)
  -- `K₀ ⊕ ipad`
  refine Piece.seq (E.padKey_piece h16 (pb := Spec.Hmac.ipad) (by decide) (K := K)
    (fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk hc (fr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_rf s₀ (by omega_arith) (by omega_arith)))
    Kp hKey (fun s₀ h₀ => hbuf s₀ h₀ oKp 64 (Nat.le_refl _) (by omega_arith)) (tt_ipad h16)) ?_
  -- the inner hash
  have hq : ∀ q ∈ qs, E1.PieceOk q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact E1.pieceOk_scr (o := oKp) (l := 64) (.inr (by omega_arith)) (by omega_arith) hipl fun s₀ s _ hc => And.right hc
    · exact PieceOk.pin E hr
  refine Piece.seq ((E1.hashM_piece hH hS hWb rfl hF hD hhash (K := K) (O := fun s₀ => E.sat s₀ oIh)
    (fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk (And.left hc) (fr.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact sub_rf s₀ (Nat.le_refl _) (by omega_arith)
      · exact sub_rf s₀ (by omega_arith) (by omega_arith)
      · exact kb_rf s₀
      · exact sub_rf s₀ (by omega_arith) (by omega_arith)))
    qs hq (by simp only [qs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_arith) (PieceOk.pin E hh) (DataOk.pin E hc) (DataOk.pin E hm)
    (fun s₀ h₀ => by
      have := hlen s₀ h₀
      change _ + 2 + (E.A s₀ 4).toNat + (E.A s₀ 2).toNat < 2 ^ 32
      simp only [qs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_arith)
    (E1.outOk_scr (by omega_arith) (by omega_arith)
      (fun s₀ h₀ => ⟨hbuf s₀ h₀ oIh 32 (by omega_arith) (by omega_arith), (kpih s₀).symm⟩) (fun _ => rfl))).mono
    (fun s₀ s _ h => ⟨And.intro h.1 h.2.2, h.2.1⟩) fun _ _ _ h => h) ?_
  -- `K₀ ⊕ opad`
  refine Piece.seq ((E.padKey_piece h16 (pb := Spec.Hmac.opad) (by decide)
    (K := fun s₀ s => K s₀ s ∧ bytesAt s.mem (E.sat s₀ oIh) 32 = inner s₀)
    (fun s₀ s s' h₀ ⟨hk, hi⟩ hc fr => ⟨hK s₀ s s' h₀ hk hc (fr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_rf s₀ (by omega_arith) (by omega_arith)), by
        rw [bytesAt_frame' fr (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact (kpih s₀).symm)
          (by decide)]; exact hi⟩)
    Kp hKey (fun s₀ h₀ => hbuf s₀ h₀ oKp 64 (Nat.le_refl _) (by omega_arith)) (tt_opad h16)).mono
    (fun s₀ s _ h => ⟨And.left h.1, h.2.1, h.2.2⟩) fun _ _ _ h => h) ?_
  -- the outer hash, from the pinned key block and inner hash
  let E2 := E.pin E.kpR opK hw1 hk1 (fun _ => by show (64 : Nat) ≤ 2 ^ 64; decide)
  let E3 := E2.pin E.ihR inner hw2 hk2 (fun _ => by show (32 : Nat) ≤ 2 ^ 64; decide)
  have hK3 : ∀ s₀ s s', E3.Pre s₀ → K s₀ s → E3.C s₀ s' →
      Frame (E3.HF s₀ ((E.A s₀ 6).setWidth 64)) s.mem s'.mem → K s₀ s' :=
    fun s₀ s s' h₀ hk hc fr => hK s₀ s s' h₀ hk (And.left (And.left hc)) (fr.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact sub_rf s₀ (Nat.le_refl _) (by omega_arith)
      · exact sub_rf s₀ (by omega_arith) (by omega_arith)
      · exact kb_rf s₀
      · exact sig_rf s₀)
  refine Piece.seq ((E3.init_piece hH hS (O := fun s₀ => (E.A s₀ 6).setWidth 64) hK3).mono
    (fun s₀ s _ h => ⟨And.intro (And.intro h.1 h.2.2) h.2.1.2, h.2.1.1⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (E3.upd_piece hH hS hWb hK3 (fun _ => 0) (fun s₀ => E.S s₀ + BitVec.ofNat 32 oKp) (fun _ => 64)
    (E3.mv_imm (by decide) (by decide) _) (E3.mv_scr (by decide) (by decide) _) (E3.mv_imm (by decide) (by decide) _)
    (tt_scrPiece oKp 64 0) (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, by rw [(E.pub h₀ h₀' hq').1], rfl⟩)
    (fun s₀ h₀ => ⟨by decide, by decide, E.pieceScr h₀ (.inr (by omega_arith)) (by omega_arith)⟩)
    (fun s₀ s h₀ hc => by rw [E.sat_eq h₀ (by omega_arith)]; exact Covers.right (E.covScr h₀ (And.left (And.left hc)) (by omega_arith)))
    (fun _ => []) opK (fun _ _ => rfl) (fun s₀ s h₀ hc => by rw [E.sat_eq h₀ (by omega_arith)]; exact And.right (And.left hc))) ?_
  refine Piece.seq (E3.upd_piece hH hS hWb hK3 (fun _ => 64) (fun s₀ => E.S s₀ + BitVec.ofNat 32 oIh) (fun _ => 32)
    (E3.mv_imm (by decide) (by decide) _) (E3.mv_scr (by decide) (by decide) _) (E3.mv_imm (by decide) (by decide) _)
    (tt_scrPiece oIh 32 64) (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, by rw [(E.pub h₀ h₀' hq').1], rfl⟩)
    (fun s₀ h₀ => ⟨by decide, by decide, E.pieceScr h₀ (.inr (by omega_arith)) (by omega_arith)⟩)
    (fun s₀ s h₀ hc => by rw [E.sat_eq h₀ (by omega_arith)]; exact Covers.right (E.covScr h₀ (And.left (And.left hc)) (by omega_arith)))
    (fun s₀ => [] ++ opK s₀) inner (fun s₀ h₀ => by rw [List.nil_append, hopl s₀ h₀])
    (fun s₀ s h₀ hc => by rw [E.sat_eq h₀ (by omega_arith)]; exact And.right hc)) ?_
  refine (E3.fin_piece hH hS hWb hK3 hF hD hhash (fun _ => 96) (fun s₀ => E.A s₀ 6)
    (E3.mv_imm (by decide) (by decide) _) (Mv.pin E2 (Mv.pin E ho.mv)) (ho.tt 96)
    (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, ho.pubO s₀ s₀' h₀ h₀' hq'⟩) ho.hO
    (fun s₀ h₀ => ⟨by decide, ho.fit s₀ h₀, ho.dst s₀ h₀, ho.dwk s₀ h₀, ho.dkb s₀ h₀,
      ⟨⟨ho.free s₀ h₀, (hsig s₀ h₀).sub_right (Offset.sub _ (Nat.le_refl _) (by omega_arith))⟩,
        (hsig s₀ h₀).sub_right (Offset.sub _ (by omega_arith) (by omega_arith))⟩⟩)
    (fun s₀ s h₀ hc => ho.cov s₀ s h₀ (And.left (And.left hc))) _ (fun s₀ h₀ => by
      rw [List.length_append, List.nil_append, hopl s₀ h₀, hash_length])).mono
    (fun _ _ _ h => h) fun s₀ s h₀ h => ⟨And.left (And.left h.1), h.2.1, ?_⟩
  rw [h.2.2, hmac_eq (hKl s₀ h₀)]
  simp only [inner, qs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc, ipK,
    opK]

end

end HEnv

end VG.Proof.SlhDsa.X86.Sha2Hash
