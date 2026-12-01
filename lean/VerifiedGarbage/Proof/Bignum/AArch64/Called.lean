module

public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Framework.AArch64.CallInline

/-! # What calls keep, for the Montgomery arithmetic's calls on AArch64 -/

@[expose] public section

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

/-- Where the arithmetic's code and the pieces it calls keep the link register. -/
abbrev lanes : List Dirty.Lane := [(.v30, 1), (.v29, 1)]

theorem lanes_free : ∀ w ∈ preservedV, (w, 0) ∉ lanes := by decide

/-- What calls leave unknown is none of what a product keeps. -/
theorem keep_of_end {vs : List Dirty.Lane} {s t t' : State} (he : Dirty.End vs t t') (hx : t.gpr .x30 = s.gpr .x30)
    (hv : ∀ w ∈ preservedV, (w, 0) ∉ vs) {rs : List Reg} (h16 : Reg.x16 ∈ rs) (h17 : Reg.x17 ∈ rs) (hk : Keep rs s t') :
    Keep rs s t where
  gpr r hr := by
    by_cases h30 : r = .x30
    · rw [h30]; exact hx
    · rw [he.gpr r (by rintro rfl; exact hr h16) (by rintro rfl; exact hr h17) h30]; exact hk.gpr r hr
  rd := he.rd.trans hk.rd
  wr := he.wr.trans hk.wr
  sp := he.sp.trans hk.sp
  vcs w hw := (he.v w 0 (by decide) (hv w hw)).trans (hk.vcs w hw)

theorem Good.of_end {vs : List Dirty.Lane} {t t' : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (h : Good t' B Z w minv) (he : Dirty.End vs t t') : Good t B Z w minv :=
  ⟨h.scr.congr he.wr, (he.gpr .x0 (by decide) (by decide) (by decide)).trans h.x0, he.mem ▸ h.hdr⟩

/-- A piece does the same to the memory when it is called. -/
theorem wp_call {c b : Prog isa} (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK lanes c = true) {rs : List Reg}
    {P : Mem → Prop} {s : State} (h : WP isa b s fun t => P t.mem ∧ Keep rs s t) :
    WP isa c s fun t => P t.mem ∧ Keep (.x16 :: .x17 :: rs) s t :=
  WP.mono (WP.of_inlK _ hb hc h) fun _ ⟨_, ⟨hp, hk⟩, he, hx⟩ =>
    ⟨he.mem ▸ hp, keep_of_end he hx lanes_free (by simp) (by simp) (hk.mono fun r hr => by simp [hr])⟩

/-- A piece that keeps the arithmetic's registers does the same when it is called. -/
theorem wp_called {c b : Prog isa} (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK lanes c = true) {rs : List Reg}
    (h16 : Reg.x16 ∈ rs) (h17 : Reg.x17 ∈ rs) {B : Addr} {Z w : Nat} {minv : BitVec 64} {P : Mem → Prop} {s : State}
    (h : WP isa b s fun t => Good t B Z w minv ∧ P t.mem ∧ Keep rs s t) :
    WP isa c s fun t => Good t B Z w minv ∧ P t.mem ∧ Keep rs s t :=
  WP.mono (WP.of_inlK _ hb hc h) fun _ ⟨_, ⟨hg, hp, hk⟩, he, hx⟩ =>
    ⟨hg.of_end he, he.mem ▸ hp, keep_of_end he hx lanes_free h16 h17 hk⟩

end VG.Proof.Bignum.AArch64
