module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Sha2Hash
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.Sha2Hash
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopCT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect

/-!
# SLH-DSA (SHA2) on x86-64: the hashes of the message, constant time

Untrusted: everything here is checked by Lean. Two runs whose states are
both in a frame's context (`HEnv.C`, which for `sign` holds of both runs'
`Ctx`) leak the same while the hashes of the message run: each block of
arguments by the taint analysis, from `rsp` and `rbx` (a hypothesis each
lemma takes, as the blocks are known only where they are used), and each
call of a streaming function by its contract (`init_rel`, `upd_rel`,
`fin_rel`), whose arguments both runs' correctness determines from the
frame alone.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Sha2Hash

open VG VG.X86_64
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Shake (Arg stk)
open VG.Impl.SlhDsa.X86_64.Sha2 (oHs oHw oKp oIh oMb scrA)
open VG.Proof.SlhDsa.X86_64.SignTop (MxEq)
open VG.Proof.Sha3.X86_64 (wp_movm)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK UpdArgs FinArgs init_rel upd_rel fin_rel)

namespace HEnv

variable (E : HEnv)

/-- A block the taint analysis checks from `rsp` and `rbx`. -/
theorem blockCT {is is₀ : List Instr}
    (he : (Code.block is : Prog isa).mapBlocks Instr.erase = (Code.block is₀ : Prog isa).mapBlocks Instr.erase)
    {hc : VG.Taint.Hint taint.T} (h : (taint.check (Taint.ofRegs [.rsp, .rbx]) (.block is₀) hc).isSome = true)
    {A : State → Prop} (hA : ∀ t, A t → E.C t) : RelCT isa (fun a b => A a ∧ A b) (.block is) fun _ _ => True :=
  SignTop.taintS [.rsp, .rbx] (fun x y ⟨hx, hy⟩ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [E.rsp (hA x hx), E.rsp (hA y hy)]
    · rw [E.rbx (hA x hx), E.rbx (hA y hy)]) he h

/-- MGF1's seed, in two runs: `R`'s pointer from the frame, then the copies. -/
theorem mgf_ct {fR : Nat} (hfR : fR + 8 ≤ 72) {RA : Addr}
    (hRv : ∀ t, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 fR) 64 = RA) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.X86_64.Sha2.mgfPrep Spec.SlhDsa.sha2_128s fR))
      fun _ _ => True := by
  rw [mgfPrep_eq (p := Spec.SlhDsa.sha2_128s) rfl fR, ← List.singleton_append]
  have w1 : ∀ t, E.C t → WP isa (.block [.mov .rsi (.mem (stk fR))]) t fun t₁ => E.C t₁ ∧ t₁.gpr .rsi = RA :=
    fun t hc => wp_movm (a := E.SP + BitVec.ofNat 64 fR) (by rw [VG.Proof.SlhDsa.X86_64.SignTop.stk_ea, E.rsp hc])
      (E.slotIn hc fR hfR) fun t₁ u₁ => WP.block_nil ⟨E.ctx_upd hc (by decide) u₁, by rw [u₁.gpr, hRv t hc]⟩
  refine RelCT.block_append (Levels.relSeq (B₁ := fun t => E.C t ∧ t.gpr .rsi = RA)
    (B₂ := fun t => E.C t ∧ t.gpr .rsi = RA) (E.blockCT (is₀ := [.mov .rsi (.mem (stk 0))]) (by rfl)
      (by taint_decide) fun _ h => h) w1 w1 ?_)
  refine SignTop.taintS [.rsp, .rbx, .rsi] (fun x y ⟨⟨hx, sx⟩, ⟨hy, sy⟩⟩ r hr => ?_)
    (is₀ := Impl.SlhDsa.X86_64.copyWords .rbx 0 .rsi 0 2 ++ (Impl.SlhDsa.X86_64.copyWords .rbx 0 .rbx 0 2 ++
      [.mov32 .rax (.imm 0), .store32 (Impl.Sha3.X86_64.at_ .rbx 0) .rax])) (by rfl) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [E.rsp hx, E.rsp hy]
  · rw [E.rbx hx, E.rbx hy]
  · rw [sx, sy]

section
variable {H : Impl.Pbkdf2.Md.X86_64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 1024)
  (hF : H.F = 32)

/-- A state of the context whose streaming state has absorbed `c` bytes. -/
def HS (c : Nat) (t : State) : Prop := E.C t ∧ ∃ m, hH.SH.Repr t.mem (at' E.S oHs) m ∧ m.length = c

/-- After the arguments of a call of `update`. -/
abbrev UB (A : Addr) (l c : Nat) (s : State) : Prop :=
  UpdArgs hH s (at' E.S oHs) A (at' E.S oHw) l ∧ s.gpr .rsi = BitVec.ofNat 64 c ∧ s.gpr .rsp = E.SP

include hS hWb in
theorem upd_args {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv src .rdx A) (h3 : E.Mv len .rcx (BitVec.ofNat 64 l))
    (hl : l < 2 ^ 64) (hAc : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)) (hAw : Region.Disjoint ⟨A, l⟩ (workR E.S))
    (hAk : Region.Disjoint (below E.SP 16) ⟨A, l⟩) {t : State} (hc : E.C t) :
    WP isa (.block (scrA .rdi oHs ++ cnt ++ src ++ len ++ scrA .r8 oHw)) t (E.UB hH A l c) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36992 := rfl
  refine E.mv5 (E.mv_scr (by decide) (by decide)) h1 h2 h3 (E.mv_scr (by decide) (by decide)) (by decide) hc
    fun t₁ c₁ _ _ _ _ e1 e2 e3 e4 e5 _ => ⟨?_, e2, E.rsp c₁⟩
  exact
      { rdi := e1, rdx := e3, rcx := by rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl], r8 := e5,
        cd := hAc t₁ c₁,
        cw := Covers.pair (E.covers_scr c₁ (by rw [hS, o1]; omega)) (E.covers_scr c₁ (by rw [o2]; omega)),
        st_sc := Levels.disj_scr E.S (by rw [hS, o1, o2]; omega) (by rw [hS, o1]; omega) (by rw [o2]; omega),
        d_st := hAw.sub_right (E.sub_work (Nat.le_refl _) (by rw [hS]; omega)),
        d_sc := hAw.sub_right (E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)),
        stk_st := E.stk_work t₁ c₁ (Nat.le_refl _) (by rw [hS]; omega),
        stk_d := by rw [E.rsp c₁]; exact hAk,
        stk_sc := E.stk_work t₁ c₁ (by rw [o1, o2]; omega) (by rw [o1, o2]; omega) }

include hS hWb in
/-- A call of `update`, in two runs. -/
theorem upd_ct {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv src .rdx A) (h3 : E.Mv len .rcx (BitVec.ofNat 64 l))
    (hl : l < 2 ^ 64) (hAc : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)) (hAw : Region.Disjoint ⟨A, l⟩ (workR E.S))
    (hAk : Region.Disjoint (below E.SP 16) ⟨A, l⟩)
    (hb : RelCT isa (fun a b => E.C a ∧ E.C b) (.block (scrA .rdi oHs ++ cnt ++ src ++ len ++ scrA .r8 oHw))
      fun _ _ => True) :
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (.seq (.block (scrA .rdi oHs ++ cnt ++ src ++ len ++ scrA .r8 oHw)) (.call H.updN H.updC)) fun _ _ => True :=
  Levels.relSeq (B₁ := E.UB hH A l c) (B₂ := E.UB hH A l c) (RelCT.mono hb (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h)
    (fun _ ha => E.upd_args hH hS hWb h1 h2 h3 hl hAc hAw hAk ha.1)
    (fun _ hb' => E.upd_args hH hS hWb h1 h2 h3 hl hAc hAw hAk hb'.1)
    (upd_rel hH fun _ _ ⟨⟨a1, s1, p1⟩, ⟨a2, s2, p2⟩⟩ => ⟨a1, a2, s1.trans s2.symm, p1.trans p2.symm⟩)

include hS hWb in
/-- `update`, from a state of `HS`. -/
theorem upd_hs {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv src .rdx A) (h3 : E.Mv len .rcx (BitVec.ofNat 64 l))
    (hl : l < 2 ^ 64) (hAc : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)) (hAw : Region.Disjoint ⟨A, l⟩ (workR E.S))
    (hAk : Region.Disjoint (below E.SP 16) ⟨A, l⟩) {t : State} (ht : E.HS hH c t) :
    WP isa (.seq (.block (scrA .rdi oHs ++ cnt ++ src ++ len ++ scrA .r8 oHw)) (.call H.updN H.updC)) t
      (E.HS hH (c + l)) := by
  obtain ⟨hc, m, hR, hm⟩ := ht
  exact E.upd_ok hH hS hWb h1 h2 h3 hl hAc hAw hAk hc hR hm fun t' c' hR' _ _ =>
    ⟨c', _, hR', by rw [List.length_append, bytesAt_length', hm]⟩

include hH hS in
/-- `init`, in two runs. -/
theorem init_ct :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.seq (.block (scrA .rdi oHs)) (.call H.initN H.initC)) fun _ _ => True := by
  have o1 : oHs = 36864 := rfl
  have hmv := E.mv_scr (o := oHs) (d := .rdi) (by decide) (by decide)
  have wb : ∀ t, E.C t → WP isa (.block (scrA .rdi oHs)) t fun t₁ => E.C t₁ ∧ t₁.gpr .rdi = at' E.S oHs := fun t hc => by
    rw [← List.append_nil (scrA .rdi oHs)]
    exact hmv.2.2 t hc [] _ fun t₁ u₁ => WP.block_nil ⟨E.ctx_upd hc (by decide) u₁, u₁.gpr⟩
  refine Levels.relSeq (B₁ := fun t => E.C t ∧ t.gpr .rdi = at' E.S oHs) (B₂ := fun t => E.C t ∧ t.gpr .rdi = at' E.S oHs)
    (E.blockCT (is := scrA .rdi oHs) (is₀ := scrA .rdi 0) rfl (by taint_decide) fun _ h => h) wb wb
    (init_rel hH fun s s' ⟨⟨c, d⟩, ⟨c', d'⟩⟩ => ⟨d, d', E.covers_scr c (by rw [hS, o1]; omega),
      E.covers_scr c' (by rw [hS, o1]; omega), E.stk_work s c (Nat.le_refl _) (by rw [hS]; omega),
      E.stk_work s' c' (Nat.le_refl _) (by rw [hS]; omega), by rw [E.rsp c, E.rsp c']⟩)

include hS in
/-- `init`, to `HS 0`. -/
theorem init_hs {t : State} (hc : E.C t) :
    WP isa (.seq (.block (scrA .rdi oHs)) (.call H.initN H.initC)) t (E.HS hH 0) :=
  E.init_ok hH hS hc fun _ c' hR _ _ => ⟨c', [], hR, rfl⟩

/-- After the arguments of a call of `finalize`. -/
abbrev FB (D : Addr) (c : Nat) (s : State) : Prop :=
  FinArgs hH s (at' E.S oHs) D (at' E.S oHw) ∧ s.gpr .rsi = BitVec.ofNat 64 c ∧ s.gpr .rsp = E.SP

include hS hWb hF in
theorem fin_args {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv dst .rdx D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : Region.Disjoint (below E.SP 16) ⟨D, 32⟩) {t : State}
    (hc : E.C t) : WP isa (.block (scrA .rdi oHs ++ cnt ++ dst ++ scrA .rcx oHw)) t (E.FB hH D c) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36992 := rfl
  refine E.mv4 (E.mv_scr (by decide) (by decide)) h1 h2 (E.mv_scr (by decide) (by decide)) (by decide) hc
    fun t₁ c₁ _ _ _ e1 e2 e3 e4 _ => ⟨?_, e2, E.rsp c₁⟩
  exact
      { rdi := e1, rdx := e3, rcx := e4,
        cw := Covers.cons (E.covers_scr c₁ (by rw [hS, o1]; omega))
          (Covers.pair (by rw [hF]; exact hDc t₁ c₁) (E.covers_scr c₁ (by rw [o2]; omega))),
        st_o := by rw [hF]; exact (hDw.sub_right (E.sub_work (Nat.le_refl _) (by rw [hS]; omega))).symm,
        st_sc := Levels.disj_scr E.S (by rw [hS, o1, o2]; omega) (by rw [hS, o1]; omega) (by rw [o2]; omega),
        o_sc := by rw [hF]; exact hDw.sub_right (E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)),
        stk_st := E.stk_work t₁ c₁ (Nat.le_refl _) (by rw [hS]; omega),
        stk_o := by rw [E.rsp c₁, hF]; exact hDk,
        stk_sc := E.stk_work t₁ c₁ (by rw [o1, o2]; omega) (by rw [o1, o2]; omega) }

include hS hWb hF in
/-- A call of `finalize`, in two runs. -/
theorem fin_ct {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv dst .rdx D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : Region.Disjoint (below E.SP 16) ⟨D, 32⟩)
    (hb : RelCT isa (fun a b => E.C a ∧ E.C b) (.block (scrA .rdi oHs ++ cnt ++ dst ++ scrA .rcx oHw))
      fun _ _ => True) :
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (.seq (.block (scrA .rdi oHs ++ cnt ++ dst ++ scrA .rcx oHw)) (.call H.finN H.finC)) fun _ _ => True :=
  Levels.relSeq (B₁ := E.FB hH D c) (B₂ := E.FB hH D c) (RelCT.mono hb (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h)
    (fun _ ha => E.fin_args hH hS hWb hF h1 h2 hDc hDw hDk ha.1)
    (fun _ hb' => E.fin_args hH hS hWb hF h1 h2 hDc hDw hDk hb'.1)
    (fin_rel hH fun _ _ ⟨⟨a1, s1, p1⟩, ⟨a2, s2, p2⟩⟩ => ⟨a1, a2, s1.trans s2.symm, p1.trans p2.symm⟩)

/-- The block of arguments of the piece `a` of `l` bytes after `c` bytes. -/
abbrev pieceBlock (c : Nat) (a : Arg) (l : Nat) : List Instr :=
  scrA .rdi oHs ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 c))] ++ a.mov .rdx ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 l))] ++
    scrA .r8 oHw

include hS hWb in
theorem pieces_ct {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) (qs : List (Arg × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa},
    (∀ q ∈ qs, E.Piece q.1 q.2.1 q.2.2) →
    (∀ q ∈ qs, ∀ c', RelCT isa (fun a b => E.C a ∧ E.C b) (.block (pieceBlock c' q.1 q.2.1)) fun _ _ => True) →
    c + (qs.map (·.2.1)).sum < 2 ^ 31 →
    RelCT isa (fun a b => E.HS hH (c + (qs.map (·.2.1)).sum) a ∧ E.HS hH (c + (qs.map (·.2.1)).sum) b) K
      (fun _ _ => True) →
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (Impl.SlhDsa.X86_64.Sha2.sPieces f c (qs.map fun q => (q.1, q.2.1)) K) fun _ _ => True := by
  subst hf
  induction qs with
  | nil =>
    intro c K _ _ _ hK
    simp only [List.map_nil, Impl.SlhDsa.X86_64.Sha2.sPieces]
    simpa using hK
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K hq hb hsum hK
    have hp := hq (a, l, A) (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at hsum hK
    simp only [List.map_cons, Impl.SlhDsa.X86_64.Sha2.sPieces]
    have m1 := E.mv_arg (a := .imm c) (show c < 2 ^ 31 by omega) (d := .rsi) (by decide) fun _ _ => rfl
    have m2 := E.mv_arg hp.ok (d := .rdx) (by decide) hp.val
    have m3 := E.mv_arg (a := .imm l) (show l < 2 ^ 31 by omega) (d := .rcx) (by decide) fun _ _ => rfl
    refine Levels.relSeq (B₁ := E.HS hH (c + l)) (B₂ := E.HS hH (c + l))
      (E.upd_ct hH hS hWb m1 m2 m3 (by have := hp.len; omega) hp.cov hp.work hp.stk
        (hb (a, l, A) (List.mem_cons_self ..) c))
      (fun _ h => E.upd_hs hH hS hWb m1 m2 m3 (by have := hp.len; omega) hp.cov hp.work hp.stk h)
      (fun _ h => E.upd_hs hH hS hWb m1 m2 m3 (by have := hp.len; omega) hp.cov hp.work hp.stk h)
      (ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (fun q hq' => hb q (List.mem_cons_of_mem _ hq'))
        (by omega) (by rw [Nat.add_assoc]; exact hK))

include hS hWb hF in
/-- `hashM`, in two runs. -/
theorem hashM_ct {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) {qs : List (Arg × Nat × Addr)}
    (hq : ∀ q ∈ qs, E.Piece q.1 q.2.1 q.2.2)
    (hbq : ∀ q ∈ qs, ∀ c', RelCT isa (fun a b => E.C a ∧ E.C b) (.block (pieceBlock c' q.1 q.2.1)) fun _ _ => True)
    (hsum : (qs.map (·.2.1)).sum + 2 < 2 ^ 31)
    (phdr : E.Piece .sp 2 E.SP)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (wctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ (workR E.S))
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (wmsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ (workR E.S))
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    {dst : Arg} {D : Addr} (hdo : ArgOk dst) (hdv : ∀ t, E.C t → argW E.S E.SP t dst = D)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : Region.Disjoint (below E.SP 16) ⟨D, 32⟩)
    (hbd : ∀ c', RelCT isa (fun a b => E.C a ∧ E.C b) (.block (scrA .rdi oHs ++
      ([.mov .rsi (.mem (stk Impl.SlhDsa.X86_64.Shake.fCtxLen)), .alu .add .rsi (.mem (stk Impl.SlhDsa.X86_64.Shake.fLen)),
        .alu .add .rsi (.imm (BitVec.ofNat 32 c'))] : List Instr) ++ dst.mov .rdx ++ scrA .rcx oHw)) fun _ _ => True) :
    RelCT isa (fun a b => E.C a ∧ E.C b)
      (Impl.SlhDsa.X86_64.Sha2.hashM f (qs.map fun q => (q.1, q.2.1)) dst) fun _ _ => True := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have s4 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 32) 64 = E.slot 32 := fun hc' =>
    E.slotOk hc' 4 (by omega) (by omega)
  have s5 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 40) 64 = E.slot 40 := fun hc' =>
    E.slotOk hc' 5 (by omega) (by omega)
  have s6 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 48) 64 = E.slot 48 := fun hc' =>
    E.slotOk hc' 6 (by omega) (by omega)
  have s7 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 56) 64 = E.slot 56 := fun hc' =>
    E.slotOk hc' 7 (by omega) (by omega)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum
  have hl32 : (E.slot 32).toNat < 2 ^ 64 := BitVec.isLt _
  have hl48 : (E.slot 48).toNat < 2 ^ 64 := BitVec.isLt _
  unfold Impl.SlhDsa.X86_64.Sha2.hashM
  simp only [es, hcs]
  subst hf
  -- the moves
  have m0 := fun c' (h : c' < 2 ^ 31) => E.mv_arg (a := .imm c') h (d := .rsi) (by decide) fun _ _ => rfl
  have mh2 := E.mv_arg (a := .sp) trivial (d := .rdx) (by decide) fun _ _ => rfl
  have mh3 := E.mv_arg (a := .imm 2) (show 2 < 2 ^ 31 by decide) (d := .rcx) (by decide) fun _ _ => rfl
  have mc2 := E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fCtx) (show 40 + 8 ≤ 72 by omega) (d := .rdx) (by decide)
    fun _ hc' => s5 hc'
  have mc3 := E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fCtxLen) (show 32 + 8 ≤ 72 by omega) (d := .rcx) (by decide)
    (v := BitVec.ofNat 64 (E.slot 32).toNat)
    fun _ hc' => by rw [show argW E.S E.SP _ (.slot Impl.SlhDsa.X86_64.Shake.fCtxLen) = _ from s4 hc',
      Levels.ofNat_toNat64]
  have mm1 := E.mv_arg (a := .slotOff Impl.SlhDsa.X86_64.Shake.fCtxLen (c + 2)) ⟨show 32 + 8 ≤ 72 by omega, by omega⟩
    (d := .rsi) (by decide) (v := BitVec.ofNat 64 (c + 2 + (E.slot 32).toNat)) fun _ hc' => by
      rw [show argW E.S E.SP _ (.slotOff Impl.SlhDsa.X86_64.Shake.fCtxLen (c + 2)) = _ + _ from rfl,
        show Impl.SlhDsa.X86_64.Shake.fCtxLen = 32 from rfl, s4 hc', add_ofNat, Nat.add_comm]
  have mm2 := E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fMsg) (show 56 + 8 ≤ 72 by omega) (d := .rdx) (by decide)
    fun _ hc' => s7 hc'
  have mm3 := E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fLen) (show 48 + 8 ≤ 72 by omega) (d := .rcx) (by decide)
    (v := BitVec.ofNat 64 (E.slot 48).toNat)
    fun _ hc' => by rw [show argW E.S E.SP _ (.slot Impl.SlhDsa.X86_64.Shake.fLen) = _ from s6 hc',
      Levels.ofNat_toNat64]
  have mf1 := E.mv_sum (o := c + 2) (by omega)
  have mf2 := E.mv_arg hdo (d := .rdx) (by decide) hdv
  -- `init`, then the pieces
  refine Levels.relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine E.pieces_ct hH hS hWb rfl qs 0 hq hbq (by omega) ?_
  rw [Nat.zero_add, hcs]
  -- `M′`
  refine Levels.relSeq (B₁ := E.HS hH (c + 2)) (B₂ := E.HS hH (c + 2))
    (E.upd_ct hH hS hWb (m0 c (by omega)) mh2 mh3 (by decide) phdr.cov phdr.work phdr.stk
      (E.blockCT (is₀ := scrA .rdi 0 ++ [.mov32 .rsi (.imm 0)] ++ [.mov .rdx (.reg .rsp)] ++ [.mov32 .rcx (.imm 0)] ++
        scrA .r8 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb (m0 c (by omega)) mh2 mh3 (by decide) phdr.cov phdr.work phdr.stk h)
    (fun _ h => E.upd_hs hH hS hWb (m0 c (by omega)) mh2 mh3 (by decide) phdr.cov phdr.work phdr.stk h) ?_
  refine Levels.relSeq (B₁ := E.HS hH (c + 2 + (E.slot 32).toNat)) (B₂ := E.HS hH (c + 2 + (E.slot 32).toNat))
    (E.upd_ct hH hS hWb (m0 (c + 2) (by omega)) mc2 mc3 hl32 pctx wctx kctx
      (E.blockCT (is₀ := scrA .rdi 0 ++ [.mov32 .rsi (.imm 0)] ++ (Arg.slot 0).mov .rdx ++ (Arg.slot 0).mov .rcx ++
        scrA .r8 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb (m0 (c + 2) (by omega)) mc2 mc3 hl32 pctx wctx kctx h)
    (fun _ h => E.upd_hs hH hS hWb (m0 (c + 2) (by omega)) mc2 mc3 hl32 pctx wctx kctx h) ?_
  refine Levels.relSeq (B₁ := E.HS hH (c + 2 + (E.slot 32).toNat + (E.slot 48).toNat))
    (B₂ := E.HS hH (c + 2 + (E.slot 32).toNat + (E.slot 48).toNat))
    (E.upd_ct hH hS hWb mm1 mm2 mm3 hl48 pmsg wmsg kmsg
      (E.blockCT (is₀ := scrA .rdi 0 ++ (Arg.slotOff 0 0).mov .rsi ++ (Arg.slot 0).mov .rdx ++ (Arg.slot 0).mov .rcx ++
        scrA .r8 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb mm1 mm2 mm3 hl48 pmsg wmsg kmsg h)
    (fun _ h => E.upd_hs hH hS hWb mm1 mm2 mm3 hl48 pmsg wmsg kmsg h) ?_
  exact E.fin_ct hH hS hWb hF mf1 mf2 hDc hDw hDk (hbd (c + 2))

theorem bCT {is : List Instr} {hc : VG.Taint.Hint taint.T}
    (h : (taint.check (Taint.ofRegs [.rsp, .rbx]) (.block is) hc).isSome = true) {A : State → Prop}
    (hA : ∀ t, A t → E.C t) : RelCT isa (fun a b => A a ∧ A b) (.block is) fun _ _ => True :=
  E.blockCT (is₀ := is) rfl h hA

include hS hWb hF in
/-- `hashR` of SLH-DSA-SHA2-128s, in two runs. -/
theorem hashR_ct {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {RND : Addr} (prnd : E.Piece (.slot Impl.SlhDsa.X86_64.Shake.fRnd) 16 RND)
    (phdr : E.Piece .sp 2 E.SP)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (sctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ ⟨E.S, 65536⟩)
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (smsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ ⟨E.S, 65536⟩)
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    (hlen : 82 + (E.slot 32).toNat + (E.slot 48).toNat < 2 ^ 64)
    {R : Addr} (hRv : ∀ t, E.C t → argW E.S E.SP t (.slot Impl.SlhDsa.X86_64.Shake.fSig) = R)
    (hRc : ∀ t, E.C t → Covers [⟨R, 32⟩] t.wr)
    (hRs : Region.Disjoint ⟨R, 32⟩ ⟨E.S, 65536⟩) (hRk : Region.Disjoint (below E.SP 16) ⟨R, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.X86_64.Sha2.hashR Spec.SlhDsa.sha2_128s f) fun _ _ => True := by
  have ok : oKp = 38016 := rfl
  have oi : oIh = 38080 := rfl
  have o1 : oHs = 36864 := rfl
  have pK := E.piece_scr (o := oKp) (l := 64) (by decide) (by decide) (by rw [ok, o1]) (by rw [ok]; decide)
  have pI := E.piece_scr (o := oIh) (l := 32) (by decide) (by decide) (by rw [oi, o1]; omega) (by rw [oi]; decide)
  have pk : ∀ {pad : BitVec 64} {pb : Byte}, (∀ i < 8, pad.extractLsb' (8 * i) 8 = pb) → ∀ t, E.C t →
      WP isa (.block (Impl.SlhDsa.X86_64.Sha2.padKey Spec.SlhDsa.sha2_128s pad)) t E.C := fun hpb t hc =>
    E.padKey_ok (p := Spec.SlhDsa.sha2_128s) rfl hpb hc rfl fun _ c _ _ _ => c
  unfold Impl.SlhDsa.X86_64.Sha2.hashR
  subst hf
  have e : ([(Arg.scr oKp, 64), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, Spec.SlhDsa.sha2_128s.n)] : List (Arg × Nat)) =
      [(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)].map
        fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ [(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)],
      E.Piece q.1 q.2.1 q.2.2 := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [pK, prnd]
  have hbq : ∀ q ∈ [(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)], ∀ c',
      RelCT isa (fun a b => E.C a ∧ E.C b) (.block (pieceBlock c' q.1 q.2.1)) fun _ _ => True := fun q hq c' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h
    · exact E.blockCT (is₀ := pieceBlock 0 (.slot 0) 0) (by rfl) (by taint_decide) fun _ h => h
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.X86_64.Sha2.hashM f
      ([(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)].map fun q => (q.1, q.2.1))
      (.scr oIh)) t E.C := fun t hc =>
    E.hashM_ok hH hS hWb hF rfl hD hhash hq (by simp) phdr pctx (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg
      (by simp; omega) (dst := .scr oIh) (D := at' E.S oIh) (show oIh < 2 ^ 31 by decide) (fun _ _ => rfl)
      (fun _ hc' => E.covers_scr hc' (by rw [oi]; decide)) pI.work (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oi]; decide)))
      (E.workFree (by rw [oi, o1]; omega) (by rw [oi, o1]; omega)) hc fun _ c _ _ _ => c
  have m0 := E.mv_arg (a := .imm 0) (show 0 < 2 ^ 31 by decide) (d := .rsi) (by decide) fun _ _ => rfl
  have m64 := E.mv_arg (a := .imm 64) (show 64 < 2 ^ 31 by decide) (d := .rsi) (by decide) fun _ _ => rfl
  have m96 := E.mv_arg (a := .imm 96) (show 96 < 2 ^ 31 by decide) (d := .rsi) (by decide) fun _ _ => rfl
  have mK := E.mv_scr (show oKp < 2 ^ 31 by decide) (d := .rdx) (by decide)
  have mI := E.mv_scr (show oIh < 2 ^ 31 by decide) (d := .rdx) (by decide)
  have l64 := E.mv_arg (a := .imm 64) (show 64 < 2 ^ 31 by decide) (d := .rcx) (by decide) fun _ _ => rfl
  have l32 := E.mv_arg (a := .imm 32) (show 32 < 2 ^ 31 by decide) (d := .rcx) (by decide) fun _ _ => rfl
  have mR := E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fSig) (show 24 + 8 ≤ 72 by decide) (d := .rdx) (by decide) hRv
  refine Levels.relSeq (B₁ := E.C) (B₂ := E.C) (E.bCT (by taint_decide) fun _ h => h)
    (pk (pb := Spec.Hmac.ipad) (by decide)) (pk (pb := Spec.Hmac.ipad) (by decide)) ?_
  refine Levels.relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct hH hS hWb hF rfl hq hbq (by simp) phdr pctx (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg
      (show oIh < 2 ^ 31 by decide) (fun _ _ => rfl) (fun _ hc' => E.covers_scr hc' (by rw [oi]; decide)) pI.work
      (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oi]; decide))) fun c' => by
        exact E.blockCT (is₀ := scrA .rdi 0 ++ [.mov .rsi (.mem (stk 0)), .alu .add .rsi (.mem (stk 0)),
          .alu .add .rsi (.imm 0)] ++ (Arg.scr 0).mov .rdx ++ scrA .rcx 0) (by rfl) (by taint_decide) fun _ h => h)
    hM hM ?_
  refine Levels.relSeq (B₁ := E.C) (B₂ := E.C) (E.bCT (by taint_decide) fun _ h => h)
    (pk (pb := Spec.Hmac.opad) (by decide)) (pk (pb := Spec.Hmac.opad) (by decide)) ?_
  refine Levels.relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine Levels.relSeq (B₁ := E.HS hH (0 + 64)) (B₂ := E.HS hH (0 + 64))
    (E.upd_ct hH hS hWb m0 mK l64 (by decide) pK.cov pK.work pK.stk
      (E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb m0 mK l64 (by decide) pK.cov pK.work pK.stk h)
    (fun _ h => E.upd_hs hH hS hWb m0 mK l64 (by decide) pK.cov pK.work pK.stk h) ?_
  refine Levels.relSeq (B₁ := E.HS hH (0 + 64 + 32)) (B₂ := E.HS hH (0 + 64 + 32))
    (E.upd_ct hH hS hWb m64 mI l32 (by decide) pI.cov pI.work pI.stk
      (E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb m64 mI l32 (by decide) pI.cov pI.work pI.stk h)
    (fun _ h => E.upd_hs hH hS hWb m64 mI l32 (by decide) pI.cov pI.work pI.stk h) ?_
  exact E.fin_ct hH hS hWb hF m96 mR hRc (E.dis_work hRs) hRk
    (E.blockCT (is₀ := scrA .rdi 0 ++ [.mov32 .rsi (.imm 0)] ++ (Arg.slot 0).mov .rdx ++ scrA .rcx 0) (by rfl)
      (by taint_decide) fun _ h => h)

include hS hWb hF in
/-- `hashD` of SLH-DSA-SHA2-128s, in two runs. -/
theorem hashD_ct {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {fR : Nat} (hfR : fR + 8 ≤ 72) {RA : Addr} (pR : E.Piece (.slot fR) 16 RA)
    (hRv : ∀ t, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 fR) 64 = RA)
    (sR : Region.Disjoint ⟨RA, 16⟩ ⟨E.S, 65536⟩)
    (phdr : E.Piece .sp 2 E.SP)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (sctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ ⟨E.S, 65536⟩)
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (smsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ ⟨E.S, 65536⟩)
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    (hlen : 50 + (E.slot 32).toNat + (E.slot 48).toNat < 2 ^ 64)
    (_hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.X86_64.Sha2.hashD Spec.SlhDsa.sha2_128s f fR)
      fun _ _ => True := by
  have om : oMb = 38112 := rfl
  have o1 : oHs = 36864 := rfl
  have oP : Layout.oPkSeed = 3232 := rfl
  have oR : Layout.oPkRoot = 3264 := rfl
  have oD : Layout.oDigest = 30304 := rfl
  have pB := E.piece_scr (o := oMb) (l := 68) (by decide) (by decide) (by rw [om, o1]; omega) (by rw [om]; decide)
  unfold Impl.SlhDsa.X86_64.Sha2.hashD
  subst hf
  have e : ([(Arg.slot fR, Spec.SlhDsa.sha2_128s.n), (Arg.scr Layout.oPkSeed, Spec.SlhDsa.sha2_128s.n),
      (Arg.scr Layout.oPkRoot, Spec.SlhDsa.sha2_128s.n)] : List (Arg × Nat)) =
      [(Arg.slot fR, 16, RA), (Arg.scr Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (Arg.scr Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)].map fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ [(Arg.slot fR, 16, RA), (Arg.scr Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (Arg.scr Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)], E.Piece q.1 q.2.1 q.2.2 := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pR
    · exact E.piece_lo (o := Layout.oPkSeed) (l := 16) (by rw [oP]; decide) (by decide) (by rw [oP, o1]; omega)
    · exact E.piece_lo (o := Layout.oPkRoot) (l := 16) (by rw [oR]; decide) (by decide) (by rw [oR, o1]; omega)
  have hbq : ∀ q ∈ [(Arg.slot fR, 16, RA), (Arg.scr Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (Arg.scr Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)], ∀ c',
      RelCT isa (fun a b => E.C a ∧ E.C b) (.block (pieceBlock c' q.1 q.2.1)) fun _ _ => True := fun q hq c' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact E.blockCT (is₀ := pieceBlock 0 (.slot 0) 0) (by rfl) (by taint_decide) fun _ h => h
    · exact E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h
    · exact E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h
  have pD : ∀ t, E.C t → Covers [⟨at' E.S (oMb + 32), 32⟩] t.wr := fun _ hc' => E.covers_scr hc' (by rw [om]; decide)
  have wD : Region.Disjoint ⟨at' E.S (oMb + 32), 32⟩ (workR E.S) :=
    Levels.disj_scr E.S (by rw [om, o1]; omega) (by rw [om]; decide) (by rw [o1]; omega)
  have kD : Region.Disjoint (below E.SP 16) ⟨at' E.S (oMb + 32), 32⟩ :=
    E.stkScr.sub_right (Levels.sub_scr E.S (by rw [om]; decide))
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.X86_64.Sha2.hashM f
      ([(Arg.slot fR, 16, RA), (Arg.scr Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (Arg.scr Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)].map fun q => (q.1, q.2.1))
      (.scr (oMb + 2 * Spec.SlhDsa.sha2_128s.n))) t E.C := fun t hc =>
    E.hashM_ok hH hS hWb hF rfl hD hhash hq (by simp) phdr pctx (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg
      (by simp; omega) (dst := .scr (oMb + 2 * 16)) (D := at' E.S (oMb + 32)) (show oMb + 2 * 16 < 2 ^ 31 by decide)
      (fun _ _ => rfl) pD wD kD (E.workFree (by rw [om, o1]; omega) (by rw [om, o1]; omega)) hc fun _ c _ _ _ => c
  have m0 := E.mv_arg (a := .imm 0) (show 0 < 2 ^ 31 by decide) (d := .rsi) (by decide) fun _ _ => rfl
  have m68 := E.mv_arg (a := .imm (2 * 16 + 36)) (show 2 * 16 + 36 < 2 ^ 31 by decide) (d := .rsi) (by decide)
    fun _ _ => rfl
  have mB := E.mv_scr (show oMb < 2 ^ 31 by decide) (d := .rdx) (by decide)
  have l68 := E.mv_arg (a := .imm (2 * 16 + 36)) (show 2 * 16 + 36 < 2 ^ 31 by decide) (d := .rcx) (by decide)
    fun _ _ => rfl
  have mD := E.mv_scr (show Layout.oDigest < 2 ^ 31 by decide) (d := .rdx) (by decide)
  have mg : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.X86_64.Sha2.mgfPrep Spec.SlhDsa.sha2_128s fR)) t E.C :=
    fun t hc => E.mgf_ok (p := Spec.SlhDsa.sha2_128s) rfl hfR hRv pR.cov sR hc fun _ c _ _ _ => c
  refine Levels.relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct hH hS hWb hF rfl hq hbq (by simp) phdr pctx (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg
      (show oMb + 2 * 16 < 2 ^ 31 by decide) (fun _ _ => rfl) pD wD kD fun c' => by
        exact E.blockCT (is₀ := scrA .rdi 0 ++ [.mov .rsi (.mem (stk 0)), .alu .add .rsi (.mem (stk 0)),
          .alu .add .rsi (.imm 0)] ++ (Arg.scr 0).mov .rdx ++ scrA .rcx 0) (by rfl) (by taint_decide) fun _ h => h)
    hM hM ?_
  refine Levels.relSeq (B₁ := E.C) (B₂ := E.C) (E.mgf_ct hfR hRv) mg mg ?_
  refine Levels.relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine Levels.relSeq (B₁ := E.HS hH (0 + (2 * 16 + 36))) (B₂ := E.HS hH (0 + (2 * 16 + 36)))
    (E.upd_ct hH hS hWb m0 mB l68 (by decide) pB.cov pB.work pB.stk
      (E.blockCT (is₀ := pieceBlock 0 (.scr 0) 0) (by rfl) (by taint_decide) fun _ h => h))
    (fun _ h => E.upd_hs hH hS hWb m0 mB l68 (by decide) pB.cov pB.work pB.stk h)
    (fun _ h => E.upd_hs hH hS hWb m0 mB l68 (by decide) pB.cov pB.work pB.stk h) ?_
  exact E.fin_ct hH hS hWb hF m68 mD (fun _ hc' => E.covers_scr hc' (by rw [oD]; decide))
    (Levels.disj_scr E.S (by rw [oD, o1]; omega) (by rw [oD]; decide) (by rw [o1]; omega))
    (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oD]; decide)))
    (E.blockCT (is₀ := scrA .rdi 0 ++ [.mov32 .rsi (.imm 0)] ++ (Arg.scr 0).mov .rdx ++ scrA .rcx 0) (by rfl)
      (by taint_decide) fun _ h => h)

end

end HEnv

end VG.Proof.SlhDsa.X86_64.Sha2Hash
