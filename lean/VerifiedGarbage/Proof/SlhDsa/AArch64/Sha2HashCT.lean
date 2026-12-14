module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Hash
public import VerifiedGarbage.Proof.SlhDsa.AArch64.TopHash
public import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Mid
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Hash
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.TopHash
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenCT
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Mid
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on AArch64: the hashes of the message, constant time

Two runs whose states are both in a context `HEnv.C` (which for `sign` and
`verify` holds of both runs' states) leak the same while the hashes of the
message run: the moves of the streaming functions' arguments access no
memory (`moves_ct`), the padded key and MGF1's seed are checked by the taint
analysis from `x19` (and `R`'s register), and each call of a streaming
function by its contract (`init_rel`, `upd_rel`, `fin_rel`), whose arguments
both runs' correctness determines from the context alone.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sha2Hash

open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout movV lea)
open VG.Impl.SlhDsa.AArch64.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.SlhDsa.AArch64 (moveInstr moves_ct movV_moves)
open VG.Proof.SlhDsa.AArch64.KeyGen (taintR relSeq)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (StreamOK UpdArgs FinArgs init_rel upd_rel fin_rel)

theorem lea_moves (d b : Reg) (o : Nat) : (lea d b o).all moveInstr = true := by
  unfold lea
  split
  · rfl
  · rw [List.all_append, movV_moves]; rfl

namespace HEnv

variable (E : HEnv)

section
variable {H : Impl.Pbkdf2.Md.AArch64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

/-- A state of the context whose streaming state has absorbed `c` bytes. -/
def HS (c : Nat) (t : State) : Prop := E.C t ∧ ∃ m, hH.SH.Repr t.mem (at' E.S oHs) m ∧ m.length = c

/-- After the arguments of a call of `update`. -/
abbrev UB (A : Addr) (l c : Nat) (s : State) : Prop :=
  UpdArgs hH s (at' E.S oHs) A (at' E.S oHw) l ∧ s.gpr .x1 = BitVec.ofNat 64 c ∧ s.sp = E.SP

include hS hWb in
theorem upd_args {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .x2 A) (h3 : E.Mv len .x3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (hc : E.C t) :
    WP isa (.block (lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw)) t (E.UB hH A l c) := by
  have e : lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw =
      ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs [(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .x0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact h3
    · exact E.mv_lea (d := .x4) (by decide) (by rw [oHw_eq]; omega))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  have v : ∀ x ∈ ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3, e4⟩ := v
  have sk : below t₁.sp 16 = below E.SP 16 := E.stk_eq c₁
  have ua : UpdArgs hH t₁ (at' E.S oHs) A (at' E.S oHw) l :=
    { x0 := e0, x2 := e2, x3 := by rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len], x4 := e4,
      cd := hp.cov t₁ c₁,
      cw := Covers.pair (by rw [hS]; exact E.covers_scr c₁ (by rw [oHs_eq]; omega))
        (E.covers_scr c₁ (by rw [oHw_eq]; omega)),
      st_sc := E.st_sc hH hS hWb,
      d_st := hp.work.sub_right (E.st_sub hS),
      d_sc := hp.work.sub_right (E.sc_sub hH hWb),
      sp16 := by rw [E.sp c₁]; exact E.sp16,
      stk_st := by
        rw [sk]; exact (E.stkScr.sub_right (E.sub_scr (o := oHs) (l := 256) (by have := oHs_eq; omega))).sub_right
          (E.st_sub hS),
      stk_d := by rw [sk]; exact hp.stk,
      stk_sc := by rw [sk]; exact E.stk_scr (o := oHw) (l := hH.Wb) (by have := oHw_eq; omega) }
  exact ⟨ua, e1, E.sp c₁⟩

include hS hWb in
/-- `update`, from a state of `HS`. -/
theorem upd_hs {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .x2 A) (h3 : E.Mv len .x3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (ht : E.HS hH c t) :
    WP isa (.seq (.block (lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw)) (.call H.updN H.updC)) t
      (E.HS hH (c + l)) := by
  obtain ⟨hc, m, hR, hm⟩ := ht
  exact E.upd_ok hH hS hWb h1 h2 h3 hp hc hR hm fun t' c' hR' _ =>
    ⟨c', _, hR', by rw [List.length_append, bytesAt_len, hm]⟩

include hS hWb in
/-- A call of `update`, in two runs. -/
theorem upd_ct {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .x2 A) (h3 : E.Mv len .x3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) (m1 : cnt.all moveInstr = true) (m2 : src.all moveInstr = true)
    (m3 : len.all moveInstr = true) :
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (.seq (.block (lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw)) (.call H.updN H.updC))
      fun _ _ => True :=
  relSeq (B₁ := E.UB hH A l c) (B₂ := E.UB hH A l c)
    (moves_ct (by simp only [List.all_append, lea_moves, m1, m2, m3, Bool.and_self]))
    (fun _ ha => E.upd_args hH hS hWb h1 h2 h3 hp ha.1) (fun _ hb => E.upd_args hH hS hWb h1 h2 h3 hp hb.1)
    (upd_rel hH fun _ _ ⟨⟨a1, s1, p1⟩, ⟨a2, s2, p2⟩⟩ => ⟨a1, a2, s1.trans s2.symm, p1.trans p2.symm⟩)

include hS in
theorem init_args {t : State} (hc : E.C t) :
    WP isa (.block (lea .x0 .x19 oHs)) t fun t₁ => E.C t₁ ∧ t₁.gpr .x0 = at' E.S oHs := by
  rw [← List.append_nil (lea .x0 .x19 oHs)]
  exact (E.mv_lea (d := .x0) (by decide) (o := oHs) (by rw [oHs_eq]; omega)).2 t hc [] _
    fun t₁ o₁ e₁ => WP.block_nil ⟨E.ctx_only hc o₁ (by decide), e₁⟩

include hH hS in
/-- `init`, in two runs. -/
theorem init_ct :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.seq (.block (lea .x0 .x19 oHs)) (.call H.initN H.initC))
      fun _ _ => True :=
  relSeq (B₁ := fun t => E.C t ∧ t.gpr .x0 = at' E.S oHs) (B₂ := fun t => E.C t ∧ t.gpr .x0 = at' E.S oHs)
    (moves_ct (lea_moves _ _ _)) (fun _ h => E.init_args (H := H) hS h) (fun _ h => E.init_args (H := H) hS h)
    (init_rel hH fun s s' ⟨⟨c, d⟩, ⟨c', d'⟩⟩ => ⟨d, d', by rw [hS]; exact E.covers_scr c (by rw [oHs_eq]; omega),
      by rw [hS]; exact E.covers_scr c' (by rw [oHs_eq]; omega), by rw [E.sp c, E.sp c']⟩)

include hS in
/-- `init`, to `HS 0`. -/
theorem init_hs {t : State} (hc : E.C t) :
    WP isa (.seq (.block (lea .x0 .x19 oHs)) (.call H.initN H.initC)) t (E.HS hH 0) :=
  E.init_ok hH hS hc fun _ c' hR _ => ⟨c', [], hR, rfl⟩

/-- After the arguments of a call of `finalize`. -/
abbrev FB (D : Addr) (c : Nat) (s : State) : Prop :=
  FinArgs hH s (at' E.S oHs) D (at' E.S oHw) ∧ s.gpr .x1 = BitVec.ofNat 64 c ∧ s.sp = E.SP

include hS hWb in
theorem fin_args (hF : H.F = 32) {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .x2 D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 16).Disjoint ⟨D, 32⟩) {t : State}
    (hc : E.C t) : WP isa (.block (lea .x0 .x19 oHs ++ cnt ++ dst ++ lea .x3 .x19 oHw)) t (E.FB hH D c) := by
  have e : lea .x0 .x19 oHs ++ cnt ++ dst ++ lea .x3 .x19 oHw =
      ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs [(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .x0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact E.mv_lea (d := .x3) (by decide) (by rw [oHw_eq]; omega))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  have v : ∀ x ∈ ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3⟩ := v
  have sk : below t₁.sp 16 = below E.SP 16 := E.stk_eq c₁
  have fa : FinArgs hH t₁ (at' E.S oHs) D (at' E.S oHw) :=
    { x0 := e0, x2 := e2, x3 := e3,
      cw := Covers.cons (by rw [hS]; exact E.covers_scr c₁ (by rw [oHs_eq]; omega))
        (Covers.pair (by rw [hF]; exact hDc t₁ c₁) (E.covers_scr c₁ (by rw [oHw_eq]; omega))),
      st_o := by rw [hF]; exact (hDw.sub_right (E.st_sub hS)).symm,
      st_sc := E.st_sc hH hS hWb,
      o_sc := by rw [hF]; exact hDw.sub_right (E.sc_sub hH hWb),
      sp16 := by rw [E.sp c₁]; exact E.sp16,
      stk_st := by
        rw [sk]; exact (E.stkScr.sub_right (E.sub_scr (o := oHs) (l := 256) (by have := oHs_eq; omega))).sub_right
          (E.st_sub hS),
      stk_o := by rw [sk, hF]; exact hDk,
      stk_sc := by rw [sk]; exact E.stk_scr (o := oHw) (l := hH.Wb) (by have := oHw_eq; omega) }
  exact ⟨fa, e1, E.sp c₁⟩

include hS hWb in
/-- A call of `finalize`, in two runs. -/
theorem fin_ct (hF : H.F = 32) {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .x2 D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 16).Disjoint ⟨D, 32⟩)
    (m1 : cnt.all moveInstr = true) (m2 : dst.all moveInstr = true) :
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (.seq (.block (lea .x0 .x19 oHs ++ cnt ++ dst ++ lea .x3 .x19 oHw)) (.call H.finN H.finC)) fun _ _ => True :=
  relSeq (B₁ := E.FB hH D c) (B₂ := E.FB hH D c)
    (moves_ct (by simp only [List.all_append, lea_moves, m1, m2, Bool.and_self]))
    (fun _ ha => E.fin_args hH hS hWb hF h1 h2 hDc hDw hDk ha.1)
    (fun _ hb => E.fin_args hH hS hWb hF h1 h2 hDc hDw hDk hb.1)
    (fin_rel hH fun _ _ ⟨⟨a1, s1, p1⟩, ⟨a2, s2, p2⟩⟩ => ⟨a1, a2, s1.trans s2.symm, p1.trans p2.symm⟩)

/-- What a piece of a message needs for the constant-time proof: its moves,
its region, and that its moves access no memory. -/
abbrev PieceM (q : List Instr × Nat × Addr) : Prop :=
  E.Mv q.1 .x2 q.2.2 ∧ E.Piece q.2.2 q.2.1 ∧ q.1.all moveInstr = true

include hS hWb in
theorem pieces_ct {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa}, (∀ q ∈ qs, E.PieceM q) → c + (qs.map (·.2.1)).sum < 2 ^ 64 →
    RelCT isa (fun a b => E.HS hH (c + (qs.map (·.2.1)).sum) a ∧ E.HS hH (c + (qs.map (·.2.1)).sum) b) K
      (fun _ _ => True) →
    RelCT isa (fun a b => E.HS hH c a ∧ E.HS hH c b)
      (Impl.SlhDsa.AArch64.Sha2.sPieces f c (qs.map fun q => (q.1, q.2.1)) K) fun _ _ => True := by
  subst hf
  induction qs with
  | nil =>
    intro c K _ _ hK
    simp only [List.map_nil, Impl.SlhDsa.AArch64.Sha2.sPieces]
    simpa using hK
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K hq hsum hK
    obtain ⟨hmv, hp, hm⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum hK
    simp only [List.map_cons, Impl.SlhDsa.AArch64.Sha2.sPieces, Impl.SlhDsa.AArch64.Sha2.sUpd,
      Impl.SlhDsa.AArch64.Sha2.imm]
    have m1 := E.mv_imm (d := .x1) (by decide) (show c < 2 ^ 64 by omega)
    have m3 := E.mv_imm (d := .x3) (by decide) (show l < 2 ^ 64 by omega)
    refine relSeq (B₁ := E.HS hH (c + l)) (B₂ := E.HS hH (c + l))
      (E.upd_ct hH hS hWb m1 hmv m3 hp (movV_moves _ _) hm (movV_moves _ _))
      (fun _ h => E.upd_hs hH hS hWb m1 hmv m3 hp h) (fun _ h => E.upd_hs hH hS hWb m1 hmv m3 hp h)
      (ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) (by rw [Nat.add_assoc]; exact hK))

include hS hWb in
/-- `hashM`, in two runs. -/
theorem hashM_ct {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (hF : H.F = 32)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)} (hq : ∀ q ∈ qs, E.PieceM q) (hsum : (qs.map (·.2.1)).sum + 2 < 4096)
    (pctx : E.Piece (E.val .x22) (E.val .x23).toNat) (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .x2 D) (hdm : dst.all moveInstr = true)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 16).Disjoint ⟨D, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b)
      (Impl.SlhDsa.AArch64.Sha2.hashM f (qs.map fun q => (q.1, q.2.1)) dst) fun _ _ => True := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl23 := (E.val .x23).isLt
  have hl21 := (E.val .x21).isLt
  unfold Impl.SlhDsa.AArch64.Sha2.hashM
  simp only [es, hcs]
  subst hf
  simp only [Impl.SlhDsa.AArch64.Sha2.sInit]
  refine relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine E.pieces_ct hH hS hWb rfl qs 0 hq (by omega) ?_
  rw [Nat.zero_add, hcs]
  simp only [Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, Impl.SlhDsa.AArch64.Sha2.imm]
  -- the moves
  have mh1 := E.mv_imm (d := .x1) (by decide) (show c < 2 ^ 64 by omega)
  have mh2 := E.mv_lea (d := .x2) (by decide) (o := Layout.oHdr) (by simp only [Layout.oHdr, Layout.oTop]; omega)
  have mh3 := E.mv_imm (d := .x3) (by decide) (show 2 < 2 ^ 64 by omega)
  have mc1 := E.mv_imm (d := .x1) (by decide) (show c + 2 < 2 ^ 64 by omega)
  have mc2 := E.mv_reg0 (d := .x2) (by decide) r22
  have mc3 : E.Mv [.addImm .x .x3 .x23 0] .x3 (BitVec.ofNat 64 (E.val .x23).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .x3) (by decide) r23
  have mm1 : E.Mv [.addImm .x .x1 .x23 (c + 2)] .x1 (BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat)) := by
    have := E.mv_reg (d := .x1) (by decide) r23 (c := c + 2) (by omega)
    have ev : E.val .x23 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  have mm2 := E.mv_reg0 (d := .x2) (by decide) r20
  have mm3 : E.Mv [.addImm .x .x3 .x21 0] .x3 (BitVec.ofNat 64 (E.val .x21).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .x3) (by decide) r21
  have mf1 : E.Mv [.addImm .x .x1 .x23 (c + 2), .add .x .x1 .x1 .x21] .x1
      (BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat + (E.val .x21).toNat)) := by
    have := E.mv_sum (c := c + 2) (by omega) r23 r21
    have ev : E.val .x23 + BitVec.ofNat 64 (c + 2) + E.val .x21 =
        BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat + (E.val .x21).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  refine relSeq (B₁ := E.HS hH (c + 2)) (B₂ := E.HS hH (c + 2))
    (E.upd_ct hH hS hWb mh1 mh2 mh3 phdr (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs hH hS hWb mh1 mh2 mh3 phdr h) (fun _ h => E.upd_hs hH hS hWb mh1 mh2 mh3 phdr h) ?_
  refine relSeq (B₁ := E.HS hH (c + 2 + (E.val .x23).toNat)) (B₂ := E.HS hH (c + 2 + (E.val .x23).toNat))
    (E.upd_ct hH hS hWb mc1 mc2 mc3 pctx (movV_moves _ _) rfl rfl)
    (fun _ h => E.upd_hs hH hS hWb mc1 mc2 mc3 pctx h) (fun _ h => E.upd_hs hH hS hWb mc1 mc2 mc3 pctx h) ?_
  refine relSeq (B₁ := E.HS hH (c + 2 + (E.val .x23).toNat + (E.val .x21).toNat))
    (B₂ := E.HS hH (c + 2 + (E.val .x23).toNat + (E.val .x21).toNat))
    (E.upd_ct hH hS hWb mm1 mm2 mm3 pmsg rfl rfl rfl)
    (fun _ h => E.upd_hs hH hS hWb mm1 mm2 mm3 pmsg h) (fun _ h => E.upd_hs hH hS hWb mm1 mm2 mm3 pmsg h) ?_
  exact E.fin_ct hH hS hWb hF mf1 hdst hDc hDw hDk rfl hdm

end

/-- The two blocks of the padded key, in two runs. -/
theorem padKey_ct {w : BitVec 16} (hw : w = 0x3636 ∨ w = 0x5c5c) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.AArch64.Sha2.padKey Spec.SlhDsa.sha2_128s w))
      fun _ _ => True := by
  have hr : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ r ∈ [Reg.x19], x.gpr r = y.gpr r := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [E.x19 hx, E.x19 hy]⟩
  rcases hw with rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- MGF1's seed, in two runs. -/
theorem mgf_ct {r : Reg} (hr : r = .x24 ∨ r = .x25) (hR : r ∈ E.R) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.AArch64.Sha2.mgfPrep Spec.SlhDsa.sha2_128s r))
      fun _ _ => True := by
  have h : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ q ∈ [Reg.x19, r], x.gpr q = y.gpr q := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [E.x19 hx, E.x19 hy]
      · rw [E.cst hx _ hR, E.cst hy _ hR]⟩
  rcases hr with rfl | rfl <;> exact taintR _ h (by taint_decide)

section
variable {H : Impl.Pbkdf2.Md.AArch64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

include hS hWb in
/-- `hashR` of SLH-DSA-SHA2-128s, in two runs. -/
theorem hashR_ct {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R) (r24 : .x24 ∈ E.R)
    (r25 : .x25 ∈ E.R)
    (prnd : E.Piece (E.val .x24) 16) (pctx : E.Piece (E.val .x22) (E.val .x23).toNat)
    (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (hlen : 82 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → Covers [⟨E.val .x25, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .x25, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 16).Disjoint ⟨E.val .x25, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.AArch64.Sha2.hashR Spec.SlhDsa.sha2_128s f)
      fun _ _ => True := by
  have pK : E.Piece (at' E.S oKp) 64 := E.piece_scr (by rw [oKp_eq, oHs_eq]; omega)
  have pI : E.Piece (at' E.S oIh) 32 := E.piece_scr (by rw [oIh_eq, oHs_eq]; omega)
  have pk : ∀ {w : BitVec 16} {pb : Byte}, (∀ i < 8, (repV w).extractLsb' (8 * i) 8 = pb) → ∀ t, E.C t →
      WP isa (.block (Impl.SlhDsa.AArch64.Sha2.padKey Spec.SlhDsa.sha2_128s w)) t E.C := fun hpb t hc =>
    E.padKey_ok (p := Spec.SlhDsa.sha2_128s) rfl hpb hc rfl fun _ c _ _ => c
  have l23 := (E.val .x23).isLt
  have l21 := (E.val .x21).isLt
  unfold Impl.SlhDsa.AArch64.Sha2.hashR
  subst hf
  have e : ([(lea .x2 .x19 oKp, 64), ([.addImm .x .x2 .x24 0], Spec.SlhDsa.sha2_128s.n)] :
      List (List Instr × Nat)) =
      ([(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ ([(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)] :
      List (List Instr × Nat × Addr)), E.PieceM q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨E.mv_lea (d := .x2) (o := oKp) (by decide) (by rw [oKp_eq]; omega), pK, lea_moves .x2 .x19 oKp⟩
    · exact ⟨E.mv_reg0 (by decide) r24, prnd, rfl⟩
  have hsq : ((([(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)] :
      List (List Instr × Nat × Addr)).map (·.2.1)).sum) = 80 := rfl
  have dI : E.Mv (lea .x2 .x19 oIh) .x2 (at' E.S oIh) := E.mv_lea (d := .x2) (by decide) (by rw [oIh_eq]; omega)
  have cI : ∀ t, E.C t → Covers [⟨at' E.S oIh, 32⟩] t.wr := fun _ hc' => E.covers_scr hc' (by rw [oIh_eq]; omega)
  have wI : Region.Disjoint ⟨at' E.S oIh, 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by rw [oIh_eq, oHs_eq]; omega)) (by rw [oIh_eq]; omega) (by rw [oHs_eq]; omega)
  have kI : (below E.SP 16).Disjoint ⟨at' E.S oIh, 32⟩ := E.stk_scr (by rw [oIh_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.AArch64.Sha2.hashM f
      (([(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1)) (lea .x2 .x19 oIh)) t E.C := fun t hc =>
    E.hashM_ok hH hS hWb rfl hF hD hhash r20 r21 r22 r23 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI cI wI kI
      (E.workFree (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oHs_eq]; omega)) hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct (.inl rfl)) (pk repV_ipad) (pk repV_ipad) ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct hH hS hWb rfl hF r20 r21 r22 r23 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI
      (lea_moves _ _ _) cI wI kI) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct (.inr rfl)) (pk repV_opad) (pk repV_opad) ?_
  simp only [Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin,
    Impl.SlhDsa.AArch64.Sha2.imm]
  have m0 := E.mv_imm (d := .x1) (by decide) (show 0 < 2 ^ 64 by decide)
  have m64 := E.mv_imm (d := .x1) (by decide) (show 64 < 2 ^ 64 by decide)
  have m96 := E.mv_imm (d := .x1) (by decide) (show 96 < 2 ^ 64 by decide)
  have mK := E.mv_lea (d := .x2) (by decide) (o := oKp) (by rw [oKp_eq]; omega)
  have l64 := E.mv_imm (d := .x3) (by decide) (show 64 < 2 ^ 64 by decide)
  have l32 := E.mv_imm (d := .x3) (by decide) (show 32 < 2 ^ 64 by decide)
  have mR := E.mv_reg0 (d := .x2) (by decide) r25
  refine relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine relSeq (B₁ := E.HS hH (0 + 64)) (B₂ := E.HS hH (0 + 64))
    (E.upd_ct hH hS hWb m0 mK l64 pK (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs hH hS hWb m0 mK l64 pK h) (fun _ h => E.upd_hs hH hS hWb m0 mK l64 pK h) ?_
  refine relSeq (B₁ := E.HS hH (0 + 64 + 32)) (B₂ := E.HS hH (0 + 64 + 32))
    (E.upd_ct hH hS hWb m64 dI l32 pI (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs hH hS hWb m64 dI l32 pI h) (fun _ h => E.upd_hs hH hS hWb m64 dI l32 pI h) ?_
  exact E.fin_ct hH hS hWb hF m96 mR hRc (E.dis_work hRs) hRk (movV_moves _ _) rfl

include hS hWb in
/-- `hashD` of SLH-DSA-SHA2-128s, in two runs. -/
theorem hashD_ct {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hr2 : r = .x24 ∨ r = .x25)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .x22) (E.val .x23).toNat) (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (hlen : 50 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.AArch64.Sha2.hashD Spec.SlhDsa.sha2_128s f r)
      fun _ _ => True := by
  have oP : Layout.oPkSeed = 1728 := rfl
  have oR : Layout.oPkRoot = 1760 := rfl
  have oD : Layout.oDigest = 1792 := rfl
  have hr14 : r ≠ .x14 := by rcases hr2 with rfl | rfl <;> decide
  have pB : E.Piece (at' E.S oMb) 68 := E.piece_scr (by rw [oMb_eq, oHs_eq]; omega)
  unfold Impl.SlhDsa.AArch64.Sha2.hashD
  subst hf
  have e : ([([.addImm .x .x2 r 0], Spec.SlhDsa.sha2_128s.n), (lea .x2 .x19 Layout.oPkSeed, Spec.SlhDsa.sha2_128s.n),
      (lea .x2 .x19 Layout.oPkRoot, Spec.SlhDsa.sha2_128s.n)] : List (List Instr × Nat)) =
      ([([.addImm .x .x2 r 0], 16, E.val r), (lea .x2 .x19 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .x2 .x19 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ ([([.addImm .x .x2 r 0], 16, E.val r), (lea .x2 .x19 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (lea .x2 .x19 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)), E.PieceM q :=
    fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr, pR, rfl⟩
      · exact ⟨E.mv_lea (d := .x2) (o := Layout.oPkSeed) (by decide) (by rw [oP]; omega),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by rw [oP, oHs_eq]; omega), lea_moves .x2 .x19 Layout.oPkSeed⟩
      · exact ⟨E.mv_lea (d := .x2) (o := Layout.oPkRoot) (by decide) (by rw [oR]; omega),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by rw [oR, oHs_eq]; omega), lea_moves .x2 .x19 Layout.oPkRoot⟩
  have hsq : ((([([.addImm .x .x2 r 0], 16, E.val r), (lea .x2 .x19 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (lea .x2 .x19 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
      (·.2.1)).sum) = 48 := rfl
  have dM : E.Mv (lea .x2 .x19 (oMb + 2 * Spec.SlhDsa.sha2_128s.n)) .x2 (at' E.S (oMb + 32)) :=
    E.mv_lea (d := .x2) (by decide) (by rw [oMb_eq]; decide)
  have cM : ∀ t, E.C t → Covers [⟨at' E.S (oMb + 32), 32⟩] t.wr := fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega)
  have wM : Region.Disjoint ⟨at' E.S (oMb + 32), 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by rw [oMb_eq, oHs_eq]; omega)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega)
  have kM : (below E.SP 16).Disjoint ⟨at' E.S (oMb + 32), 32⟩ := E.stk_scr (by rw [oMb_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.AArch64.Sha2.hashM f
      (([([.addImm .x .x2 r 0], 16, E.val r), (lea .x2 .x19 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .x2 .x19 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1)) (lea .x2 .x19 (oMb + 2 * Spec.SlhDsa.sha2_128s.n))) t E.C := fun t hc =>
    E.hashM_ok hH hS hWb rfl hF hD hhash r20 r21 r22 r23 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM cM wM kM
      (E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) hc fun _ c _ _ => c
  have mg : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.AArch64.Sha2.mgfPrep Spec.SlhDsa.sha2_128s r)) t E.C :=
    fun t hc => E.mgf_ok (p := Spec.SlhDsa.sha2_128s) rfl hr hr14 pR sR hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct hH hS hWb rfl hF r20 r21 r22 r23 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM
      (lea_moves _ _ _) cM wM kM) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.mgf_ct hr2 hr) mg mg ?_
  simp only [Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin,
    Impl.SlhDsa.AArch64.Sha2.imm]
  have m0 := E.mv_imm (d := .x1) (by decide) (show 0 < 2 ^ 64 by decide)
  have m68 := E.mv_imm (d := .x1) (by decide) (show 2 * Spec.SlhDsa.sha2_128s.n + 36 < 2 ^ 64 by decide)
  have mB := E.mv_lea (d := .x2) (by decide) (o := oMb) (by rw [oMb_eq]; omega)
  have l68 := E.mv_imm (d := .x3) (by decide) (show 2 * Spec.SlhDsa.sha2_128s.n + 36 < 2 ^ 64 by decide)
  have mD := E.mv_lea (d := .x2) (by decide) (o := Layout.oDigest) (by rw [oD]; omega)
  refine relSeq (B₁ := E.HS hH 0) (B₂ := E.HS hH 0) (E.init_ct hH hS)
    (fun _ h => E.init_hs hH hS h) (fun _ h => E.init_hs hH hS h) ?_
  refine relSeq (B₁ := E.HS hH (0 + 68)) (B₂ := E.HS hH (0 + 68))
    (E.upd_ct hH hS hWb m0 mB l68 pB (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs hH hS hWb m0 mB l68 pB h) (fun _ h => E.upd_hs hH hS hWb m0 mB l68 pB h) ?_
  exact E.fin_ct hH hS hWb hF m68 mD (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by rw [oD, oHs_eq]; omega)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) (movV_moves _ _) (lea_moves _ _ _)

end

end HEnv

/-! ## `thash4`'s table -/

section
open VG.Impl.SlhDsa.AArch64.Thash4Sha2 (prep midPrep midBlock oArgs oTab oKey oScr)
open VG.Proof.SlhDsa.AArch64.Sha2Mid (MB midBlock_ok midPrep_ok ce_gpr)
open VG.Proof.Sha3.AArch64 (wp_str)

/-- What the code around the calls keeps, in one run. -/
abbrev PK (S : Addr) (sp : BitVec 64) (t : State) : Prop :=
  t.gpr .x19 = S ∧ t.sp = sp ∧ (⟨S, 65536⟩ : Region) ∈ t.wr

theorem saveArgs_ok {S : Addr} {sp : BitVec 64} {t : State} (h : PK S sp t) :
    WP isa (.block [.str .x .x0 .x19 oArgs, .str .x .x1 .x19 (oArgs + 8), .str .x .x2 .x19 (oArgs + 16)]) t
      (PK S sp) := by
  obtain ⟨h19, hsp, hw⟩ := h
  have oA : oArgs = 3104 := rfl
  have hin : ∀ (u : State) (d : Nat), u.wr = t.wr → oArgs ≤ d → d + 8 ≤ oArgs + 24 →
      InRegions u.wr (S + BitVec.ofNat 64 d) 8 :=
    fun u d hu h₁ h₂ => ⟨⟨S, 65536⟩, by rw [hu]; exact hw, Offset.contains_base _ (by omega) (by omega)⟩
  refine wp_str (a := S + BitVec.ofNat 64 oArgs) ⟨by omega, by omega⟩ (by rw [h19]) (hin t _ rfl (by omega) (by omega))
    fun t₁ u₁ => ?_
  refine wp_str (a := S + BitVec.ofNat 64 (oArgs + 8)) ⟨by omega, by omega⟩ (by rw [u₁.gpr, h19])
    (hin t₁ _ u₁.wr (by omega) (by omega)) fun t₂ u₂ => ?_
  refine wp_str (a := S + BitVec.ofNat 64 (oArgs + 16)) ⟨by omega, by omega⟩ (by rw [u₂.gpr, u₁.gpr, h19])
    (hin t₂ _ (by rw [u₂.wr, u₁.wr]) (by omega) (by omega)) fun t₃ u₃ => WP.block_nil ?_
  exact ⟨by rw [u₃.gpr, u₂.gpr, u₁.gpr, h19], by rw [u₃.sp, u₂.sp, u₁.sp, hsp], by rw [u₃.wr, u₂.wr, u₁.wr]; exact hw⟩

/-- The call's precondition and regions, after `midBlock`. -/
theorem mid_call_pre {s t : State} {S : Addr} {key : Nat} (h : MB s S key t) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) :
    Proof.Sha256.compressAArch64.pre (t.callEntry.withRegions [⟨S + BitVec.ofNat 64 oKey, 64 * 1⟩]
        [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩]) ∧
      Covers ([⟨S + BitVec.ofNat 64 oKey, 64 * 1⟩] ++ [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩])
        (t.rd ++ t.wr) ∧
      Covers [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩] t.wr := by
  obtain ⟨_, h0, h1, h2, h3, _, _⟩ := h
  have oK : oKey = 640 := rfl
  have oT : oTab = 3072 := rfl
  have oS : oScr = 768 := rfl
  have hl : (1 : BitVec 64).toNat = 1 := rfl
  have hcov : ∀ r ∈ ([⟨S + BitVec.ofNat 64 oKey, 64 * 1⟩] : List Region) ++
      [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩],
      ∃ r' ∈ t.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨S, 65536⟩, hw, oKey, rfl, by show oKey + 64 * 1 ≤ 65536; omega⟩
    · exact ⟨⟨S, 65536⟩, hw, oTab, rfl, by show oTab + 32 ≤ 65536; omega⟩
    · exact ⟨⟨S, 65536⟩, hw, oScr, rfl, by show oScr + 112 ≤ 65536; omega⟩
  refine ⟨?_, Covers.of_sub fun r hr => by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩,
    Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [State.withRegions_rd, ce_gpr _ _ (show Reg.x1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.x2 ∉ linkRegs by decide),
      h1, h2, hl]
  · rw [State.withRegions_wr, ce_gpr _ _ (show Reg.x0 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.x3 ∉ linkRegs by decide),
      h0, h3]
  · rw [ce_gpr _ _ (show Reg.x0 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.x3 ∉ linkRegs by decide), h0, h3]
    exact Offset.disjoint _ (by omega) (by omega) (by omega)
  · rw [ce_gpr _ _ (show Reg.x1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.x2 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.x0 ∉ linkRegs by decide), h0, h1, h2, hl]
    exact Offset.disjoint _ (by omega) (by omega) (by omega)
  · rw [ce_gpr _ _ (show Reg.x1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.x2 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.x3 ∉ linkRegs by decide), h1, h2, h3, hl]
    exact Offset.disjoint _ (by omega) (by omega) (by omega)

/-- `prep` in two runs: its timing depends only on `scratch`. -/
theorem prep_ct (C : Proof.Sha256.AArch64.Compress) :
    TreeBase.PrepCT (prep Layout.oPkSeed C.name C.code) := by
  intro A₁ A₂ S sp hfit h₁ h₂
  have oP : Layout.oPkSeed = 1728 := rfl
  have tO : VG.Proof.SlhDsa.AArch64.tabOff = 3072 := rfl
  have hA : ∀ a, A₁ a → PK S sp a := fun a ha => h₁ a ha
  have hB : ∀ b, A₂ b → PK S sp b := fun b hb => h₂ b hb
  have ag : ∀ {X Y : State → Prop}, (∀ a, X a → PK S sp a) → (∀ b, Y b → PK S sp b) →
      ∀ x y, (X x ∧ Y y) → x.sp = y.sp ∧ ∀ r ∈ [Reg.x19], x.gpr r = y.gpr r := fun hX hY x y ⟨hx, hy⟩ =>
    ⟨by rw [(hX x hx).2.1, (hY y hy).2.1], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hX x hx).1, (hY y hy).1]⟩
  unfold prep
  refine relSeq (B₁ := PK S sp) (B₂ := PK S sp) (taintR [.x19] (ag hA hB) (by taint_decide))
    (fun a ha => saveArgs_ok (hA a ha)) (fun b hb => saveArgs_ok (hB b hb)) ?_
  have mid : ∀ t, PK S sp t → WP isa (midPrep Layout.oPkSeed C.name C.code) t (PK S sp) := fun t ⟨h19, hsp, hw⟩ =>
    WP.mono (midPrep_ok hw hfit C h19 (by omega) (by omega) (by omega))
      fun u ⟨_, w, sp', g, _⟩ => ⟨by rw [g _ (by decide) (by decide), h19], by rw [sp', hsp], by rw [w]; exact hw⟩
  refine relSeq (B₁ := PK S sp) (B₂ := PK S sp) ?_ mid mid
    (taintR [.x19] (ag (fun _ h => h) (fun _ h => h)) (by taint_decide))
  unfold midPrep
  refine relSeq (B₁ := fun u => ∃ t, PK S sp t ∧ MB t S Layout.oPkSeed u)
    (B₂ := fun u => ∃ t, PK S sp t ∧ MB t S Layout.oPkSeed u) (taintR [.x19] (ag (fun _ h => h) (fun _ h => h))
      (by taint_decide))
    (fun t ht => WP.mono (midBlock_ok ht.2.2 hfit ht.1 (by omega) (by omega) (by omega)) fun u hu => ⟨t, ht, hu⟩)
    (fun t ht => WP.mono (midBlock_ok ht.2.2 hfit ht.1 (by omega) (by omega) (by omega)) fun u hu => ⟨t, ht, hu⟩) ?_
  refine RelCT.call C.verified.1 C.verified.2.1 [⟨S + BitVec.ofNat 64 oKey, 64 * 1⟩]
    [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩] fun u v ⟨⟨t₁, ht₁, hu⟩, ⟨t₂, ht₂, hv⟩⟩ => ?_
  have hwu : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [hu.1.wr]; exact ht₁.2.2
  have hwv : (⟨S, 65536⟩ : Region) ∈ v.wr := by rw [hv.1.wr]; exact ht₂.2.2
  obtain ⟨p₁, c₁, w₁⟩ := mid_call_pre hu hwu
  obtain ⟨p₂, c₂, w₂⟩ := mid_call_pre hv hwv
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), hu.2.1, hv.2.1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), hu.2.2.1, hv.2.2.1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), hu.2.2.2.1, hv.2.2.2.1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), hu.2.2.2.2.1, hv.2.2.2.2.1]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.1.sp, hv.1.sp, ht₁.2.1, ht₂.2.1]

end

end VG.Proof.SlhDsa.AArch64.Sha2Hash
