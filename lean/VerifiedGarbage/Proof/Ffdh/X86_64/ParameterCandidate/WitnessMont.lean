module

public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Prepared
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineIn
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MontAll
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.RsaKeyGen.Table

/-! # FFDH parameter candidates on x86-64: prepare a witness for the shared round -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.RsaKeyGen.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

theorem witnessMont_ok (M : Mont) {s : State} {B : Addr} {Z w N a : Nat} {mi : BitVec 64}
    (h : ModulusReady s B Z w mi N) (hd : MrDims B Z w) (ho : N % 2 = 1) (hN : 1 < N)
    (ha : wv s.mem B (slot w aXm) w = a) :
    WP isa (M.mm aXm aXm aR2) s fun t =>
      ModulusReady t B Z w mi N ∧ wv t.mem B (slot w aXm) w = a % N * 2 ^ (64 * w) % N ∧
      Frm B [(slot w aAcc, 8 * (w + 2)), (slot w aTmp, 8 * (w + 2)), (slot w aXm, 8 * (w + 2))] s.mem t.mem ∧
      Keep mmRegs s t := by
  have hw : w < 2 ^ 31 := by have := hd.w128; omega
  have hR : Nat.Coprime (2 ^ (64 * w)) N := coprime_pow2 ho _
  refine WP.mono (M.mm_ok h.good hd.z (by have := hd.w4; omega) hw
    (o := aXm) (a := aXm) (b := aR2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h.inv
    (by rw [h.r2, h.n]; exact Nat.mod_lt _ (by omega))) fun t ⟨hg, hlt, hv, hs, k⟩ => ?_
  have hf : Frm B [(slot w aAcc, 8 * (w + 2)), (slot w aTmp, 8 * (w + 2)), (slot w aXm, 8 * (w + 2))] s.mem t.mem :=
    Frm.of_arrays hs (by simp)
  rw [h.n] at hlt hv
  rw [ha, h.r2] at hv
  refine ⟨h.of_frm hd hf k hg.rdi (by rng_disj) (by rng_disj) (by rng_disj), ?_, hf, k⟩
  rw [← Nat.mod_eq_of_lt hlt, Nat.mod_mul_mod]
  refine mont_cancel hR ?_
  rw [hv, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

/-- A multiplication as the code calls it (`mm`), which inlines to a
verified one's (`mont`). -/
structure Muls where
  mont : Mont
  mm : Nat → Nat → Nat → Prog isa
  ok : ∀ o a b, (mm o a b).InlineOk = true
  inline : ∀ o a b, (mm o a b).inline = mont.mm o a b

/-- The backend's multiplication. -/
def Muls.of (v : VG.Proof.MillerRabin.X86_64.RoundImpl) : Muls := ⟨v.mont, v.mm, v.mmOk, v.mmInline⟩

/-- A working space covers its region. -/
theorem covers_scr {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) (hZ : 0 < Z) : Covers [⟨B, Z⟩] s.wr := by
  have hc := h.region (d := 0) (n := Z) (Nat.le_of_eq (Nat.zero_add Z)) hZ
  rw [show off B 0 = B by simp [off]] at hc
  exact Covers.one hc

theorem call_root_word {B : Addr} {Z d : Nat} {m m' : Mem}
    (hZ : Z ≤ 2 ^ 64) (he : ∀ x, ofs B x < Z → m' x = m x) (hd : d + 8 ≤ Z) :
    word m' B d = word m B d := by
  apply Mem.readW_congr
  intro i hi
  apply he
  rw [ofs_off B (d := d) (i := i) (by omega_using [hd, hZ, hi])]
  omega_using [hd, hi]

/-- What code that calls only functions it may inline leaves in a working
space clear of the return address, and around it: what its inlined form,
run in that space alone, leaves. -/
theorem WP.of_inline_scr {c : Prog isa} (hc : c.InlineOk = true) {s : State} {B : Addr} {Z : Nat}
    (hs : Scr s B Z) (hZ : 0 < Z) (hd : Region.Disjoint ⟨B, Z⟩ (hole (s.gpr .rsp))) {Q : State → Prop}
    (h : WP isa c.inline (s.withRegions [] [⟨B, Z⟩]) Q) :
    WP isa c s fun t => ∃ b, Q b ∧ t.gpr = b.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, ¬(hole (s.gpr .rsp)).Contains x 1 → t.mem x = b.mem x) ∧
      ∀ x, ofs B x < Z → t.mem x = b.mem x := by
  refine WP.mono (WP.of_inline_in hc (covers_scr hs hZ) (List.forall_mem_singleton.mpr hd) h) ?_
  rintro _ ⟨b, hv, u, rfl, -, hq⟩
  have hm : ∀ x, ¬(hole (s.gpr .rsp)).Contains x 1 →
      ((b.patch (hole (s.gpr .rsp)) hv u).withRegions s.rd s.wr).mem x = b.mem x := fun x hx =>
    State.patch_mem (u := u) hx
  exact ⟨b, hq, rfl, rfl, rfl, hm, fun x hx => hm x (hd x hx)⟩

/-- A working space narrowed to itself. -/
theorem good_narrow {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} (h : Good s B Z w mi) :
    Good (s.withRegions [] [⟨B, Z⟩]) B Z w mi :=
  ⟨Scr.of_mem (List.mem_singleton_self _) h.scr.nowrap, h.rdi, h.hdr⟩

theorem ModulusReady.narrow {s : State} {B : Addr} {Z w N : Nat} {mi : BitVec 64}
    (h : ModulusReady s B Z w mi N) : ModulusReady (s.withRegions [] [⟨B, Z⟩]) B Z w mi N :=
  ⟨(good_narrow h.good), h.inv, h.n, h.one, h.r2, h.r1, h.rm1, h.exponent⟩

/-- Memory that agrees on the working space keeps the prepared modulus. -/
theorem ModulusReady.widen {s b t : State} {B : Addr} {Z w N : Nat} {mi : BitVec 64}
    (h : ModulusReady b B Z w mi N) (hd : MrDims B Z w) (hs : Scr s B Z)
    (hm : ∀ x, ofs B x < Z → t.mem x = b.mem x) (hwr : t.wr = s.wr) (hdi : t.gpr .rdi = B) :
    ModulusReady t B Z w mi N := by
  have hz : Z ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left Z B.toNat) hs.nowrap
  have h' := ModulusReady.of_words (t := { t with wr := b.wr }) h hd
    (fun d hd' => call_root_word hz hm hd') rfl hdi
  exact ⟨⟨hs.congr hwr, hdi, h'.good.hdr⟩, h'.inv, h'.n, h'.one, h'.r2, h'.r1, h'.rm1, h'.exponent⟩

theorem hole_below (sp : Addr) : Region.Sub (hole sp) (below sp 128) :=
  below_sub (sp := sp) (a := 8) (b := 128) (by decide) (by decide)

/-- The return address of a call that the called code makes. -/
theorem callee_below {sp : Addr} (x : Addr) (hx : (hole (sp - 8)).Contains x 1) : (below sp 128).Contains x 1 := by
  change (x - (sp - 8 - 8)).toNat + 1 ≤ 8 at hx
  change (x - (sp - 128)).toNat + 1 ≤ 128
  bv_omega

theorem hole_byte {sp : Addr} {i : Nat} (hi : i < 8) :
    ¬ (hole sp).Contains (sp + BitVec.ofNat 64 i) 1 := by
  simp only [hole, Region.Contains]
  bv_omega

theorem room_hole {s : State} {B : Addr} {Z : Nat} (hr : Caller.Room s B Z) :
    Region.Disjoint ⟨B, Z⟩ (hole (s.gpr .rsp)) := hr.disjoint.sub_right (hole_below _)

theorem dims_pos {B : Addr} {Z w : Nat} (hd : MrDims B Z w) : 0 < Z := by
  have hz := hd.z
  simp only [slot, hdrBytes] at hz
  omega_using [hz]

theorem keep_widen {regs : List Reg} {s b t : State} {rd wr : List Region} (k : Keep regs (s.withRegions rd wr) b)
    (hg : t.gpr = b.gpr) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) : Keep regs s t :=
  ⟨fun r hr => by rw [hg]; exact k.1 r hr, hrd, hwr⟩

/-- `witnessMont_ok`, with the multiplication as the code calls it. -/
theorem callMont_ok (U : Muls) {s : State} {B : Addr} {Z w N a : Nat} {mi : BitVec 64}
    (h : ModulusReady s B Z w mi N) (hd : MrDims B Z w) (hr : Caller.Room s B Z) (ho : N % 2 = 1) (hN : 1 < N)
    (ha : wv s.mem B (slot w aXm) w = a) :
    WP isa (U.mm aXm aXm aR2) s fun t =>
      ModulusReady t B Z w mi N ∧ wv t.mem B (slot w aXm) w = a % N * 2 ^ (64 * w) % N ∧
      WorkFrame B [(slot w aAcc, 8 * (w + 2)), (slot w aTmp, 8 * (w + 2)), (slot w aXm, 8 * (w + 2))]
        [below (s.gpr .rsp) 128] s.mem t.mem ∧
      Keep mmRegs s t := by
  have hz : Z ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left Z B.toNat) h.good.scr.nowrap
  refine WP.mono (WP.of_inline_scr (U.ok _ _ _) h.good.scr (dims_pos hd) (room_hole hr)
    (by rw [U.inline]; exact witnessMont_ok U.mont h.narrow hd ho hN ha)) ?_
  rintro t ⟨b, ⟨hb, hx, hf, k⟩, hg, hrd, hwr, hm, hin⟩
  have hdi : t.gpr .rdi = B := by rw [hg]; exact hb.good.rdi
  refine ⟨hb.widen hd h.good.scr hin hwr hdi, ?_, ?_, keep_widen k hg hrd hwr⟩
  · rw [← hx]
    have hs := slot_le (w := w) (show aXm < 8 by decide)
    exact wv_congr fun i hi => call_root_word hz hin (by omega_using [hs, hd.z, hi])
  · intro x hx hr'
    rw [hm x fun hc => hx _ (List.mem_singleton_self _) (hole_below _ x hc)]
    exact hf x hr'

end VG.Proof.Ffdh.X86_64.ParameterCandidate
