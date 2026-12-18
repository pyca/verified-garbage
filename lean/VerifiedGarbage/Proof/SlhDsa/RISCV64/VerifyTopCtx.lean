module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTop
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `verify`: the prologue

What every state of `verify`'s body keeps from the entry state `σ`, with
`scratch` at `S` (`Base`): `scratch` in `s2`, the signature in `s7`, the
callee-saved registers the code never writes, the caller's registers at
`oTop`, the header `0 ‖ ctx_len` of `M′` at `oHdr` and the public key at
`oPkSeed` (`PROT`, which no function the body calls changes), and its memory
but in `scratch` and the `W` bytes below the stack pointer. Until the
indices are read, the message and the context string are in `s3`–`s6`
too (`Ctx`). The prologue establishes it (`pro_ok`); a change of what
`Free` allows keeps it (`Base.of_frame`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)

/-- The callee-saved registers `verify` never writes. -/
abbrev kept : List Reg := [.s0, .s1, .s8, .s9, .s10, .s11]

/-- The callee-saved registers every state of the body keeps. -/
abbrev baseRegs : List Reg := [.s0, .s1, .s2, .s7, .s8, .s9, .s10, .s11]

/-- The part of `scratch` at `S` the body's calls never change: the
caller's registers, the header and the public key. -/
abbrev PROT (S : Addr) : Region := ⟨at' S Layout.oTop, 256⟩

/-- A region a step of the body may change: apart from `PROT`, in `scratch`
or in the `W` bytes below the stack pointer. -/
def Free (σ : State) (W : Nat) (S : Addr) (r : Region) : Prop :=
  Region.Disjoint (PROT S) r ∧ (Region.Sub r ⟨S, 65536⟩ ∨ Region.Sub r (below σ.sp W))

/-- What every state `u` of the body keeps from the entry state `σ`. -/
structure Base (p : Params) (W : Nat) (σ : State) (S : Addr) (u : State) : Prop where
  s2 : u.gpr .s2 = S
  s7 : u.gpr .s7 = σ.gpr .a5
  keep : ∀ r ∈ kept, u.gpr r = σ.gpr r
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  saved : ∀ i (h : i < topSaved.length), u.mem.readW (at' S (Layout.oTop + 8 * i)) 64 = σ.gpr topSaved[i]
  hdr : bytesAt u.mem (at' S Layout.oHdr) 2 = [0, BitVec.ofNat 8 (σ.gpr .a4).toNat]
  keys : ∀ c < 2, bytesAt u.mem (at' S (Layout.oPkSeed + 32 * c)) p.n =
    bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * c)) p.n
  fr : Frame [⟨S, 65536⟩, below σ.sp W] σ.mem u.mem

/-- `Base`, with the message and the context string in `s3`–`s6`. -/
structure Ctx (p : Params) (W : Nat) (σ : State) (S : Addr) (u : State) : Prop extends Base p W σ S u where
  s3 : u.gpr .s3 = σ.gpr .a1
  s4 : u.gpr .s4 = σ.gpr .a2
  s5 : u.gpr .s5 = σ.gpr .a3
  s6 : u.gpr .s6 = σ.gpr .a4

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr}

theorem Base.of_frame (hn : p.n ≤ 32) {u t : State} (h : Base p W σ S u) (hrd : t.rd = u.rd) (hwr : t.wr = u.wr)
    (hsp : t.sp = u.sp) (hg : ∀ r ∈ baseRegs, t.gpr r = u.gpr r) {rs : List Region} (hf : Frame rs u.mem t.mem)
    (hd : ∀ r ∈ rs, Free σ W S r) : Base p W σ S t := by
  have eT : Layout.oTop = 512 := rfl
  have eH : Layout.oHdr = 608 := rfl
  have eP : Layout.oPkSeed = 704 := rfl
  have hlen : topSaved.length = 8 := rfl
  have hD : ∀ r ∈ rs, Region.Disjoint (PROT S) r := fun r hr => (hd r hr).1
  refine ⟨by rw [hg _ (by decide), h.s2], by rw [hg _ (by decide), h.s7],
    fun r hr => by rw [hg r (by revert hr; revert r; decide), h.keep r hr], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], fun i hi => ?_, ?_, fun c hc => ?_, ?_⟩
  · rw [readW_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub S (by rw [eT]; omega_using []) (by rw [eT]; rw [hlen] at hi; omega_using [hi])))]
    exact h.saved i hi
  · rw [bytesAt_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub S (by rw [eT, eH]; omega_using []) (by rw [eT, eH]; omega_using []))) (by decide)]
    exact h.hdr
  · rw [bytesAt_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub S (by rw [eT, eP]; omega_using []) (by rw [eT, eP]; omega_using [hc, hn]))) (by omega_using [hn])]
    exact h.keys c hc
  · exact h.fr.trans (hf.sub fun r hr => by
      rcases (hd r hr).2 with h' | h'
      · exact ⟨_, List.mem_cons_self .., h'⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h'⟩)

theorem Ctx.of_frame (hn : p.n ≤ 32) {u t : State} (h : Ctx p W σ S u) (hrd : t.rd = u.rd) (hwr : t.wr = u.wr)
    (hsp : t.sp = u.sp) (hg : ∀ r ∈ preserved, t.gpr r = u.gpr r) {rs : List Region} (hf : Frame rs u.mem t.mem)
    (hd : ∀ r ∈ rs, Free σ W S r) : Ctx p W σ S t :=
  ⟨h.toBase.of_frame hn hrd hwr hsp (fun r hr => hg r (by revert hr; revert r; decide)) hf hd,
    by rw [hg _ (by decide), h.s3], by rw [hg _ (by decide), h.s4], by rw [hg _ (by decide), h.s5],
    by rw [hg _ (by decide), h.s6]⟩

/-- An input of `σ`, apart from `scratch` and the stack, is unchanged in `u`. -/
theorem Base.bytes_in {u : State} (h : Base p W σ S u) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ ⟨S, 65536⟩) (h2 : Region.Disjoint ⟨a, l⟩ (below σ.sp W)) :
    bytesAt u.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame h.fr (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2) hl

end

/-! ## The prologue -/

theorem writeB_self (m : Mem) (a : Addr) (v : BitVec 8) : (m.writeW a v) a = v := by
  simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero]
  simp

/-- The public key's two strings of `n` bytes at `X` (readable, at any
address) copied to `scratch + oPkSeed + 32c`, through `a5`–`a7`. -/
theorem copyPk_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {s : State}
    {S X : Addr} (hS : s.gpr .s2 = S) (hX : s.gpr .a0 = X) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) (hXr : (⟨X, 2 * p.n⟩ : Region) ∈ s.rd)
    (hdis : Region.Disjoint ⟨S, 65536⟩ ⟨X, 2 * p.n⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Keep tmpU s s' → Frame [⟨at' S Layout.oPkSeed, 64⟩] s.mem s'.mem →
      (∀ c < 2, bytesAt s'.mem (at' S (Layout.oPkSeed + 32 * c)) p.n =
        bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c)) p.n) → WP isa (.block is) s' Q) :
    WP isa (.block ((List.range 2).flatMap (fun c => copyWordsU .s2 (Layout.oPkSeed + 32 * c) .a0 (p.n * c) (p.n / 8)) ++
      is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have eK : Layout.oPkSeed = 704 := rfl
  have hKn : 2 * p.n ≤ 2 * 32 := Nat.mul_le_mul (Nat.le_refl 2) hn32
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun c t => Keep tmpU s t ∧ Frame [⟨at' S Layout.oPkSeed, 64⟩] s.mem t.mem ∧
      ∀ c' < c, bytesAt t.mem (at' S (Layout.oPkSeed + 32 * c')) p.n = bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c')) p.n)
    2 ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩ fun c hc t ⟨kt, ft, bt⟩ => ?_)
    fun t ⟨kt, ft, bt⟩ => k t kt ft bt
  show WP isa (.block (copyWordsU .s2 (Layout.oPkSeed + 32 * c) .a0 (p.n * c) (p.n / 8))) t _
  rw [← List.append_nil (copyWordsU _ _ _ _ _)]
  have gS : t.gpr .s2 = S := by rw [kt.get _ (by decide), hS]
  have gA : t.gpr .a0 = X := by rw [kt.get _ (by decide), hX]
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [kt.wr]; exact hw
  have hrt : (⟨X, 2 * p.n⟩ : Region) ∈ t.rd := by rw [kt.rd]; exact hXr
  have hnc : p.n * c + p.n ≤ 2 * p.n :=
    calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
      _ ≤ p.n * 2 := Nat.mul_le_mul_left _ hc
      _ = 2 * p.n := Nat.mul_comm _ _
  have hsrc : bytesAt t.mem (X + BitVec.ofNat 64 (p.n * c)) p.n = bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c)) p.n :=
    bytesAt_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hdis.symm.sub_left (Offset.sub_base X hnc)).sub_right (Offset.sub_base S (by rw [eK]; decide)))
      (by omega_using [hn32])
  refine copyWordsU_ok (t := .s2) (sr := .a0) (by decide) (by decide) (by omega_using [hnc, hKn, e8])
    (by rw [eK]; omega_using [hc, hn32, e8])
    (by rw [gS]; exact al_at hal (by omega_using [hfit, eK, hc]) (by rw [eK]; omega_using []))
    (by rw [gA, gS]; exact ⟨⟨_, List.mem_append_left _ hrt, Offset.contains_base X (by omega_using [hnc, e8])
        (by omega_using [hnc, hKn])⟩, in_scr hwt (by rw [eK]; omega_using [hc, hn32, e8]),
      (hdis.sub_left (Offset.sub_base S (by rw [eK]; omega_using [hc, hn32, e8]))).sub_right
        (Offset.sub_base X (by omega_using [hnc, e8])), by omega_using [hn32, e8]⟩)
    fun t' k' f' v' => WP.block_nil ⟨(kt.trans k').mono (by simp), ft.trans ?_, fun c' hc' => ?_⟩
  · rw [gS, e8] at f'
    exact f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub S (by omega_using []) (by rw [eK]; omega_using [hc, hn32])⟩
  · rw [gS, gA, e8] at v'
    rw [gS, e8] at f'
    by_cases e : c' = c
    · subst e; rw [v', hsrc]
    · rw [bytesAt_frame f' (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by omega_using [hc', e, hn32]) (by omega_using [hc', hc, hn32, hfit, eK])
          (by omega_using [hc, hn32, hfit, eK])) (by omega_using [hn32])]
      exact bt c' (by omega_using [hc', e])

/-- The prologue's code. -/
abbrev proCode (p : Params) : List Instr :=
  saveRegsAt Layout.oTop .a7 topSaved ++
    ([Thash4.mov .s2 .a7, Thash4.mov .s3 .a1, Thash4.mov .s4 .a2, Thash4.mov .s5 .a3, Thash4.mov .s6 .a4,
      Thash4.mov .s7 .a5, .li .t0 0, .store .b .t0 .s2 Layout.oHdr, .store .b .s6 .s2 (Layout.oHdr + 1)] :
      List Instr) ++
    (List.range 2).flatMap (fun c => copyWordsU .s2 (Layout.oPkSeed + 32 * c) .a0 (p.n * c) (p.n / 8))

/-- The prologue: the caller's registers to `oTop`, the arguments to
`s2`–`s7`, the header, the public key to `oPkSeed`. -/
theorem pro_ok {p : Params} (hz : Sz p) {W : Nat} {σ : State} (hK : VG p W σ) :
    WP isa (.block (proCode p)) σ (Ctx p W σ (σ.gpr .a7)) := by
  have hn32 := hz.n32
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .a7 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .a0 = X := ⟨_, rfl⟩
  rw [hS]
  have hw : (⟨S, 65536⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have dXS : Region.Disjoint ⟨S, 65536⟩ ⟨X, 2 * p.n⟩ := by
    rw [← hX, ← hS]; exact hK.pk_scr.symm
  have eT : Layout.oTop = 512 := rfl
  have eH : Layout.oHdr = 608 := rfl
  have eP : Layout.oPkSeed = 704 := rfl
  have hlen : topSaved.length = 8 := rfl
  unfold proCode
  rw [List.append_assoc]
  refine saveRegsAt_ok (by rw [eT, hlen]; decide) (by rw [hS]; exact al_at hal (by omega_using [hfit, eT]) (by decide))
    (by rw [hS, hlen]; exact in_scr hw (by rw [eT]; decide)) fun s₀ k₀ v₀ f₀ => ?_
  rw [hS] at v₀ f₀
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ =>
    wp_mv fun s₆ u₆ => wp_li (imm := 0) (by decide) fun s₇ u₇ => ?_
  have o₇ : Only [.s2, .s3, .s4, .s5, .s6, .s7, .t0] s₀ s₇ :=
    ((((((upd_only u₁).trans (upd_only u₂)).trans (upd_only u₃)).trans (upd_only u₄)).trans (upd_only u₅)).trans
      (upd_only u₆)).trans (upd_only u₇) |>.mono (by simp)
  have g2 : s₇.gpr .s2 = S := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, k₀.get _ (by simp), hS]
  have g6 : s₇.gpr .s6 = σ.gpr .a4 := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), k₀.get _ (by simp)]
  have hw₇ : (⟨S, 65536⟩ : Region) ∈ s₇.wr := by rw [o₇.wr, k₀.wr]; exact hw
  refine wp_sb (a := at' S Layout.oHdr) (by decide) (by rw [g2]) (in_scr hw₇ (by rw [eH]; decide)) fun s₈ u₈ => ?_
  refine wp_sb (a := at' S (Layout.oHdr + 1)) (by decide) (by rw [u₈.gpr, g2])
    (by rw [u₈.wr]; exact in_scr hw₇ (by rw [eH]; decide)) fun s₉ u₉ => ?_
  have k₉ : Keep [.s2, .s3, .s4, .s5, .s6, .s7, .t0] σ s₉ :=
    ((k₀.trans o₇.keep).trans (mupd_keep u₈)).trans (mupd_keep u₉) |>.mono (by simp)
  have f₉ : Frame [⟨at' S Layout.oHdr, 2⟩] s₇.mem s₉.mem := by
    rw [u₉.mem, u₈.mem]
    refine ((frame_writeW _ _ _).sub fun r hr => ?_).trans ((frame_writeW _ _ _).sub fun r hr => ?_) <;>
      simp only [List.mem_singleton] at hr <;> subst hr <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
    · exact Offset.sub S (by omega_using []) (by omega_using [])
    · exact Offset.sub S (by omega_using []) (by omega_using [])
  have hdr : bytesAt s₉.mem (at' S Layout.oHdr) 2 = [0, BitVec.ofNat 8 (σ.gpr .a4).toNat] := by
    have e1 : at' S Layout.oHdr + BitVec.ofNat 64 1 = at' S (Layout.oHdr + 1) := at_add S _ _
    rw [show bytesAt s₉.mem (at' S Layout.oHdr) 2 = [s₉.mem (at' S Layout.oHdr + BitVec.ofNat 64 0),
      s₉.mem (at' S Layout.oHdr + BitVec.ofNat 64 1)] from rfl, BitVec.add_zero, e1]
    rw [u₉.mem, writeB_self, u₈.gpr, g6, byte_frame (frame_writeW _ _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by omega_using []) (by omega_using [hfit, eH]) (by omega_using [hfit, eH])),
      u₈.mem, writeB_self, u₇.gpr]
    simp only [List.cons.injEq, and_true]
    exact ⟨rfl, BitVec.eq_of_toNat_eq (by simp)⟩
  rw [← List.append_nil ((List.range 2).flatMap _)]
  have hXr : (⟨X, 2 * p.n⟩ : Region) ∈ s₉.rd := by rw [k₉.rd, hK.rd, hX]; simp [Params.pkLen]
  refine copyPk_ok hz.nv (by rw [u₉.gpr, u₈.gpr, g2])
    (by rw [u₉.gpr, u₈.gpr, o₇.get .a0 (by decide), k₀.get _ (by simp), hX]) (by rw [k₉.wr]; exact hw) hfit hal hXr dXS fun t kt ft bt => WP.block_nil ?_
  have g : ∀ r, r ∉ tmpU → t.gpr r = s₇.gpr r := fun r hr => by rw [kt.get r hr, u₉.gpr, u₈.gpr]
  have hsrc : ∀ c < 2, bytesAt s₉.mem (X + BitVec.ofNat 64 (p.n * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    have hnc : p.n * c + p.n ≤ 2 * p.n :=
      calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
        _ ≤ p.n * 2 := Nat.mul_le_mul_left _ hc
        _ = 2 * p.n := Nat.mul_comm _ _
    have hd : Region.Disjoint ⟨X + BitVec.ofNat 64 (p.n * c), p.n⟩ ⟨S, 65536⟩ :=
      dXS.symm.sub_left (Offset.sub_base X hnc)
    rw [bytesAt_frame f₉ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Offset.sub_base S (by rw [eH]; decide))) (by omega_using [hn32]),
      o₇.mem, bytesAt_frame f₀ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Offset.sub_base S (by rw [eT, hlen]; decide))) (by omega_using [hn32])]
  have hf : Frame [⟨S, 65536⟩, below σ.sp W] σ.mem t.mem := by
    refine (f₀.sub ?_).trans (?_ : Frame _ s₀.mem t.mem)
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub_base S (by rw [eT, hlen]; decide)⟩
    · rw [show s₀.mem = s₇.mem from o₇.mem.symm]
      refine (f₉.sub ?_).trans (ft.sub ?_) <;> intro r hr <;> simp only [List.mem_singleton] at hr <;> subst hr <;>
        refine ⟨_, List.mem_cons_self .., Offset.sub_base S ?_⟩
      · rw [eH]; decide
      · rw [eP]; decide
  refine ⟨⟨?_, ?_, fun r hr => ?_, by rw [kt.sp, k₉.sp], by rw [kt.rd, k₉.rd], by rw [kt.wr, k₉.wr], fun i hi => ?_,
    ?_, fun c hc => ?_, hf⟩, ?_, ?_, ?_, by rw [g _ (by decide), g6]⟩
  · rw [g _ (by decide), g2]
  · rw [g _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k₀.get _ (by simp)]
  · rw [g r (by revert hr; revert r; decide), o₇.get r (by revert hr; revert r; decide), k₀.get r (by simp)]
  · rw [readW_frame ft (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eT, eP]; rw [hlen] at hi; omega_using [hi]) (by omega_using [hfit, eT, hi, hlen])
          (by omega_using [hfit, eP])),
      readW_frame f₉ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eT, eH]; rw [hlen] at hi; omega_using [hi]) (by omega_using [hfit, eT, hi, hlen])
          (by omega_using [hfit, eH])), o₇.mem]
    exact v₀ i hi
  · rw [bytesAt_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [eH, eP]; omega_using []) (by omega_using [hfit, eH])
        (by omega_using [hfit, eP])) (by decide)]
    exact hdr
  · rw [hX, bt c hc, hsrc c hc]
  · rw [g _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), k₀.get _ (by simp)]
  · rw [g _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), k₀.get _ (by simp)]
  · rw [g _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k₀.get _ (by simp)]

/-! ## The entry state, past the test of the lengths -/

theorem VG.of_only {p : Params} {W : Nat} {σ s : State} (hK : VG p W σ) (h : Only [.t0, .t2] σ s) : VG p W s := by
  have e0 : s.gpr .a0 = σ.gpr .a0 := h.get _ (by decide)
  have e1 : s.gpr .a1 = σ.gpr .a1 := h.get _ (by decide)
  have e2 : s.gpr .a2 = σ.gpr .a2 := h.get _ (by decide)
  have e3 : s.gpr .a3 = σ.gpr .a3 := h.get _ (by decide)
  have e4 : s.gpr .a4 = σ.gpr .a4 := h.get _ (by decide)
  have e5 : s.gpr .a5 = σ.gpr .a5 := h.get _ (by decide)
  have e6 : s.gpr .a6 = σ.gpr .a6 := h.get _ (by decide)
  have e7 : s.gpr .a7 = σ.gpr .a7 := h.get _ (by decide)
  have hsp := h.sp
  have hrd := h.rd
  have hwr := h.wr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hsp, hrd, hwr, e0, e1, e2, e3, e4, e5, e6, e7]
  all_goals first
    | exact hK.sp_al | exact hK.sp | exact hK.rd | exact hK.wr | exact hK.pk_scr | exact hK.msg_scr
    | exact hK.ctx_scr | exact hK.sig_scr | exact hK.stk_pk | exact hK.stk_msg | exact hK.stk_ctx
    | exact hK.stk_sig | exact hK.stk_scr | exact hK.f_pk | exact hK.f_msg | exact hK.f_ctx | exact hK.f_sig
    | exact hK.f_scr | exact hK.al_scr

theorem Ctx.of_only {p : Params} {W : Nat} {σ s : State} {S : Addr} {u : State} (h : Only [.t0, .t2] σ s)
    (hc : Ctx p W s S u) : Ctx p W σ S u := by
  have g : ∀ r, r ∉ [Reg.t0, .t2] → s.gpr r = σ.gpr r := h.gpr
  refine ⟨⟨hc.s2, by rw [hc.s7, g _ (by decide)], fun r hr => by rw [hc.keep r hr, g r (by revert hr; revert r; decide)],
    by rw [hc.sp, h.sp], by rw [hc.rd, h.rd], by rw [hc.wr, h.wr], fun i hi => ?_,
    by rw [hc.hdr, g _ (by decide)], fun c hc' => by rw [hc.keys c hc', h.mem, g _ (by decide)],
    by rw [← h.mem, ← h.sp]; exact hc.fr⟩, by rw [hc.s3, g _ (by decide)], by rw [hc.s4, g _ (by decide)],
    by rw [hc.s5, g _ (by decide)], by rw [hc.s6, g _ (by decide)]⟩
  rw [hc.saved i hi]
  exact g _ (by
    have hm := List.getElem_mem hi
    revert hm; generalize topSaved[i] = r; revert r; decide)

end VG.Proof.SlhDsa.RISCV64.VerifyTop
