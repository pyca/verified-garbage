module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Prep
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChain
public import VerifiedGarbage.Impl.SlhDsa.X86_64.VerifyChainsSha2
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the steps of a group, apart from what lays the group out and takes its results.

/-!
# SLH-DSA (SHA2) on x86-64: the steps of a group of a signature's chains

`VI` is what holds before step `j` of `Vec.vgroup`: a lane holds the value of
its chain at `j`, or the signature's if the chain's digit is above `j`
(`val`). `vsteps_ok` takes it from the least digit to 15.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Ver

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (WOTS_HASH sha2_128s chain)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (zf_eq sext_ofNat eval_ne)

variable {V : Vec} {S sig : Addr} {idx : Nat} {dg : Nat → Byte} {π : Nat → Nat} {pkSeed a16 : List Byte} {t₀ : State}

/-! ## The state after the table -/

/-- The chains run from `t₀`: `scratch` is at `S`, with the digits `dg` and
the table `π` of chains, the signature at `sig`, for the key pair `idx`. -/
structure From (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State) : Prop where
  bx : t₀.gpr .rbx = S
  r12 : t₀.gpr .r12 = BitVec.ofNat 64 idx
  r13 : t₀.gpr .r13 = sig
  hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t₀.wr
  hsr : (⟨sig, sha2_128s.xmssSigLen⟩ : Region) ∈ t₀.rd
  hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64
  hfit : sig.toNat + sha2_128s.xmssSigLen ≤ 2 ^ 64
  hss : Region.Disjoint ⟨sig, sha2_128s.xmssSigLen⟩ ⟨S, 2 ^ 16⟩
  hidx : idx < 65536
  hD : ∀ c < 35, (dg c).toNat ≤ 15
  dig : ∀ c < 35, t₀.mem (at' S (Layout.oDigits + c)) = dg c
  env : X86_64.Env sha2_128s t₀.mem S pkSeed a16
  perm : ∀ i < 35, t₀.mem (at' S (Impl.SlhDsa.X86_64.Verify.oPerm + i)) = BitVec.ofNat 8 (π i)
  hπ : ∀ i < 35, π i < 35

/-- What the lanes and the steps of a group change: the rows. -/
def OF (S : Addr) : List Region := [⟨S, 1600⟩]

/-- What a state in a group has of `t₀`, before it. -/
structure VB (S : Addr) (t₀ u : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, u.gpr r = t₀.gpr r
  rd : u.rd = t₀.rd
  wr : u.wr = t₀.wr
  frame : Frame (OF S) t₀.mem u.mem

/-- The shared words that no step changes. -/
structure ShK (E : Env) (a16 : List Byte) : Prop where
  w0 : E.sh uW0 = a16.getD 3 0 ++ a16.getD 8 0 ++ a16.getD 9 0 ++ a16.getD 10 0
  w1 : E.sh uW1 = a16.getD 11 0 ++ a16.getD 12 0 ++ a16.getD 13 0 ++ a16.getD 14 0
  w2 : E.sh uW2 = a16.getD 15 0 ++ BitVec.ofNat 8 WOTS_HASH ++ (0 : Byte) ++ (0 : Byte)
  pad : E.sh uPad = 0x8000
  len : E.sh uLen = 816

/-- A state in the group from place `c₀`, whose rows are `δ` bytes into `scratch`. -/
structure GG (V : Vec) (S : Addr) (a16 : List Byte) (t₀ : State) (δ c₀ : Nat) (u : State) : Prop where
  vb : VB S t₀ u
  rdy : Rdy V δ u
  sh : ShK (envOf V u) a16
  r11 : u.gpr .r11 = BitVec.ofNat 64 c₀

/-- `VB` and `Rdy` through code that keeps the rows' address and the callee-saved registers. -/
theorem VB.step (H : Ok V) (hbx : t₀.gpr .rbx = S) {δ : Nat} {u u' : State} (h : VB S t₀ u) (hy : Rdy V δ u)
    (hg : ∀ r, r ∈ calleeSaved ∨ r = .r8 → u'.gpr r = u.gpr r) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (hf : Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem) : VB S t₀ u' ∧ Rdy V δ u' := by
  have hm := rows_le H
  refine ⟨⟨fun r hr => (hg r (.inl hr)).trans (h.gpr r hr), hrd.trans h.rd, hwr.trans h.wr, h.frame.trans (hf.sub fun q hq => ?_)⟩,
    ⟨hy.hδ, by rw [hg _ (by decide), hg _ (by decide)]; exact hy.r8,
      by rw [hg _ (by decide), hwr]; exact hy.scr⟩⟩
  rw [List.mem_singleton.mp hq, hy.r8, h.gpr _ (by decide), hbx]
  exact ⟨⟨S, 1600⟩, List.mem_cons_self .., Offset.sub_base S (by have := hy.hδ; omega_using [this, hm])⟩

/-- The registers that a group changes. -/
abbrev gtmp : List Reg := [.rax, .rcx, .rdx, .rsi, .r10, .r9]

theorem gtmp_cs {r : Reg} (h : r ∈ calleeSaved) : r ∉ gtmp := by
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem GG.bx {δ c₀ : Nat} {u : State} (F : From S sig idx dg π pkSeed a16 t₀) (h : GG V S a16 t₀ δ c₀ u) : u.gpr .rbx = S :=
  (h.vb.gpr _ (by decide)).trans F.bx

theorem GG.r8 {δ c₀ : Nat} {u : State} (F : From S sig idx dg π pkSeed a16 t₀) (h : GG V S a16 t₀ δ c₀ u) : u.gpr .r8 = at' S δ := by
  rw [h.rdy.r8, h.bx F]

/-- `GG` through code that changes `gtmp`, and the rows but for these shared words. -/
theorem GG.step (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u u' : State} (h : GG V S a16 t₀ δ c₀ u)
    (hg : ∀ r, r ∉ gtmp → u'.gpr r = u.gpr r) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (hf : Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem) (hs : ∀ k < 8, k ≠ uHash → k ≠ uStep → rw' V u' 23 k = rw' V u 23 k) :
    GG V S a16 t₀ δ c₀ u' := by
  obtain ⟨a, b⟩ := h.vb.step H F.bx h.rdy (fun r hr => hg r (by
    rcases hr with hr | rfl; exacts [gtmp_cs hr, by decide])) hrd hwr hf
  exact ⟨a, b, ⟨(hs _ (by decide) (by decide) (by decide)).trans h.sh.w0, (hs _ (by decide) (by decide) (by decide)).trans h.sh.w1,
      (hs _ (by decide) (by decide) (by decide)).trans h.sh.w2, (hs _ (by decide) (by decide) (by decide)).trans h.sh.pad,
      (hs _ (by decide) (by decide) (by decide)).trans h.sh.len⟩, by rw [hg _ (by decide)]; exact h.r11⟩

theorem GG.upd (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u u' : State} (h : GG V S a16 t₀ δ c₀ u) {d : Reg}
    {v : BitVec 64} (w : Upd u u' d v) (hd : d ∈ gtmp) : GG V S a16 t₀ δ c₀ u' :=
  have g : ∀ r, r ∉ gtmp → u'.gpr r = u.gpr r := fun r hr => w.other r fun e => hr (e ▸ hd)
  h.step H F g w.rd w.wr (by rw [w.mem]; exact Frame.refl _ _) fun k _ _ _ => by unfold rw'; rw [w.mem, g _ (by decide)]

theorem GG.same (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u u' : State} (h : GG V S a16 t₀ δ c₀ u) {r j : Nat}
    {v : Word} (e : RowSet V u u' r j v) (hr : r = 23 → j = uHash ∨ j = uStep) : GG V S a16 t₀ δ c₀ u' :=
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  h.step H F (fun _ _ => by rw [e.gpr]) e.rd e.wr e.frame fun k hk h₁ h₂ => by
    rw [e.rw' (by decide) (Nat.lt_of_lt_of_le hk hG)]
    refine ite_eq_right fun c => ?_
    rcases hr c.1.symm with x | x
    · exact h₁ (c.2.trans x)
    · exact h₂ (c.2.trans x)

/-- The rows' words through a change of a register. -/
theorem urw {u u' : State} {d : Reg} {v : BitVec 64} (w : Upd u u' d v) (hd : d ∈ gtmp) (r j : Nat) : rw' V u' r j = rw' V u r j := by
  unfold rw'; rw [w.mem, w.other _ fun e => by subst e; revert hd; decide]

/-- The hash value after `PK.seed`'s block, in the groups. -/
theorem VB.mid (F : From S sig idx dg π pkSeed a16 t₀) {u : State} (h : VB S t₀ u) :
    Spec.Sha256.stateAt u.mem (S + BitVec.ofNat 64 1600) =
      Proof.Sha256.md.compressList Spec.Sha256.H0 (pkSeed ++ Spec.SlhDsa.toByte 0 (64 - pkSeed.length)) 1 := by
  refine (sha2Fam.tab_frame (pk := pkSeed) F.env.rc h.frame fun q h₁ h₂ r hr => ?_ : MidTable pkSeed u.mem S)
  simp only [OF, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact Offset.disjoint_base S h₁ (by omega_using [h₂])

/-! ## The chains' values -/

/-- The signature's value of chain `c`. -/
def sgv (t₀ : State) (sig : Addr) (c : Nat) : List Byte := bytesAt t₀.mem (sig + BitVec.ofNat 64 (c * 16)) 16

/-- The value at `j` of a chain from `x` at `d`; `x` before `d`. -/
def val (pkSeed a16 : List Byte) (idx c d : Nat) (x : List Byte) (j : Nat) : List Byte :=
  chain sha2_128s x d (j - d) pkSeed (adrsOf a16 0 idx c 0)

theorem val_lo {c d j : Nat} {x : List Byte} (h : j ≤ d) : val pkSeed a16 idx c d x j = x := by
  unfold val; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem val_succ {c d j : Nat} {x : List Byte} (h16 : a16.length = 16) (hpk : pkSeed.length = 16) (h : d ≤ j) :
    val pkSeed a16 idx c d x (j + 1) =
      sha2Th pkSeed (pkSeed ++ fld a16 WOTS_HASH idx c j ++ val pkSeed a16 idx c d x j) 16 := by
  have e : adrsOf a16 0 idx c 0 = fld a16 WOTS_HASH idx c 0 := by
    simp only [adrsOf, fld, List.append_assoc]; rfl
  unfold val
  rw [show j + 1 - d = (j - d) + 1 by omega_using [h], e]
  simp only [chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [VG.Proof.SlhDsa.setHashAddress_fld h16, show d + (j - d) = j by omega_using [h]]
  exact (sz.fam.tw.F _ _ _ hpk (fld_length h16 _ _ _ _)).symm

/-- Lane `l`'s chain, in the group from place `c₀`, and its digit. -/
abbrev cOf (π : Nat → Nat) (c₀ l : Nat) : Nat := π (min (c₀ + l) 34)
abbrev dOf (dg : Nat → Byte) (π : Nat → Nat) (c₀ l : Nat) : Nat := (dg (cOf π c₀ l)).toNat

theorem From.c_lt (F : From S sig idx dg π pkSeed a16 t₀) (c₀ l : Nat) : cOf π c₀ l < 35 := F.hπ _ (by omega_using [])
theorem From.d_le (F : From S sig idx dg π pkSeed a16 t₀) (c₀ l : Nat) : dOf dg π c₀ l ≤ 15 := F.hD _ (F.c_lt c₀ l)

/-! ## A step -/

/-- The lanes' chains, digits and signature values, for the lanes below `n`. -/
structure Lanes (V : Vec) (sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (t₀ : State) (c₀ n : Nat) (u : State) : Prop where
  kps : ∀ l < n, rw' V u 20 l = BitVec.ofNat 32 idx <<< 16
  chs : ∀ l < n, rw' V u 21 l = BitVec.ofNat 32 (cOf π c₀ l) <<< 16
  digs : ∀ l < n, rw' V u 22 l = -BitVec.ofNat 32 (dOf dg π c₀ l)
  sigs : ∀ l < n, vb (col V (u.gpr .r8) u.mem l) 16 = sgv t₀ sig (cOf π c₀ l)

/-- Before step `j`, or after the last if `j` is 15. -/
structure VI (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State)
    (δ c₀ j : Nat) (u : State) : Prop where
  gg : GG V S a16 t₀ δ c₀ u
  rsi : u.gpr .rsi = BitVec.ofNat 64 j
  hash : (envOf V u).sh uHash = BitVec.ofNat 32 j <<< 16
  ust : (envOf V u).sh uStep = BitVec.ofNat 32 j
  lanes : Lanes V sig idx dg π t₀ c₀ (4 * V.G) u
  vals : ∀ l < 4 * V.G, vb (col V (u.gpr .r8) u.mem l) 0 =
    val pkSeed a16 idx (cOf π c₀ l) (dOf dg π c₀ l) (sgv t₀ sig (cOf π c₀ l)) j

theorem Lanes.congr {c₀ n : Nat} {u u' : State} (h : Lanes V sig idx dg π t₀ c₀ n u)
    (e : ∀ r, 16 ≤ r → r < 23 → ∀ l < n, rw' V u' r l = rw' V u r l) : Lanes V sig idx dg π t₀ c₀ n u' :=
  ⟨fun l hl => (e _ (by decide) (by decide) l hl).trans (h.kps l hl), fun l hl => (e _ (by decide) (by decide) l hl).trans (h.chs l hl),
    fun l hl => (e _ (by decide) (by decide) l hl).trans (h.digs l hl), fun l hl => (vb_congr fun k hk =>
      e (16 + k) (Nat.le_add_right ..) (by omega_using [hk]) l hl).trans (h.sigs l hl)⟩

/-- The scalar end of a step: the next step's words. -/
theorem setStep_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ j : Nat} {u : State} (h : GG V S a16 t₀ δ c₀ u)
    (hr : u.gpr .rsi = BitVec.ofNat 64 j) (hj : j ≤ 15) :
    WP isa (.block V.setStep) u fun u' => GG V S a16 t₀ δ c₀ u' ∧ (∀ g, g ≠ .rax → u'.gpr g = u.gpr g) ∧
      (∀ r < 23, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l) ∧ (envOf V u').sh uHash = BitVec.ofNat 32 j <<< 16 ∧
      (envOf V u').sh uStep = BitVec.ofNat 32 j ∧ u'.zf = some (decide (j = 15)) ∧ u'.cf = some (decide (j < 15)) := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  unfold Vec.setStep
  refine wp_rowSet H h.rdy (r := 23) (j := uStep) (by decide) (hw _ (by decide)) fun u₁ e₁ => ?_
  have p₁ := h.same H F e₁ fun _ => .inr rfl
  refine wp_mov fun u₂ w₂ => wp_shl (by decide) (by decide) fun u₃ w₃ => ?_
  have p₃ := (p₁.upd H F w₂ (by decide)).upd H F w₃ (by decide)
  refine wp_rowSet H p₃.rdy (r := 23) (j := uHash) (by decide) (hw _ (by decide)) fun u₄ e₄ => ?_
  have p₄ := p₃.same H F e₄ fun _ => .inl rfl
  have x₃ : (u₃.gpr .rax).setWidth 32 = BitVec.ofNat 32 j <<< 16 := by
    rw [w₃.gpr, w₂.gpr, e₁.gpr, hr]; exact shl16_trunc j
  have g₄ : ∀ g, g ≠ .rax → u₄.gpr g = u.gpr g := fun g hg => by rw [e₄.gpr, w₃.other g hg, w₂.other g hg, e₁.gpr]
  have R : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₄ r l = if r = 23 ∧ l = uHash then BitVec.ofNat 32 j <<< 16 else
      if r = 23 ∧ l = uStep then BitVec.ofNat 32 j else rw' V u r l := fun r hr' l hl => by
    rw [e₄.rw' hr' hl, urw w₃ (by decide), urw w₂ (by decide), e₁.rw' hr' hl, x₃, hr, BitVec.setWidth_ofNat_of_le (by decide)]
  refine wp_cmpv fun u₅ r₅ g₅ z₅ c₅ => WP.block_nil ?_
  have q : ∀ r l, rw' V u₅ r l = rw' V u₄ r l := fun r l => by unfold rw'; rw [g₅, r₅.mem]
  have h15 : BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 15 := by decide
  refine ⟨p₄.step H F (fun _ _ => by rw [g₅]) r₅.rd r₅.wr (by rw [r₅.mem]; exact Frame.refl _ _) fun k _ _ _ => q _ _,
    fun g hg => by rw [g₅, g₄ g hg], fun r hr' l hl => ?_, ?_, ?_, ?_, ?_⟩
  · rw [q, R r (by omega_using [hr']) l hl, ite_eq_right (by omega_using [hr']), ite_eq_right (by omega_using [hr'])]
  · exact (q _ _).trans ((R 23 (by decide) uHash (hw _ (by decide))).trans rfl)
  · exact (q _ _).trans ((R 23 (by decide) uStep (hw _ (by decide))).trans rfl)
  · rw [z₅, g₄ _ (by decide), hr, h15, zf_eq (by omega_using [hj]) (by decide)]
  · rw [c₅, g₄ _ (by decide), hr, h15, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj]),
      Nat.mod_eq_of_lt (by decide)]

/-! ### Restoring the signature's values -/

def restoreOps : List VOp :=
  [.load .xmm9 22, .shared .xmm8 uStep, .add .xmm9 .xmm9 .xmm8, .sar .xmm9 .xmm9] ++
  (List.range 4).flatMap fun k =>
    [.load .xmm8 (16 + k), .xor .xmm8 .xmm8 (var 0 k), .and .xmm8 .xmm8 .xmm9, .xor (var 0 k) (var 0 k) .xmm8, .store k (var 0 k)]

theorem restore_code (V : Vec) : V.restore = restoreOps.flatMap (VOp.code V 0) := by
  have c : (List.range 4).flatMap (fun k => ([V.load .xmm8 (V.row (16 + k)), V.xor .xmm8 .xmm8 (var 0 k),
      V.and .xmm8 .xmm8 .xmm9, V.xor (var 0 k) (var 0 k) .xmm8, V.store (V.row k) (var 0 k)] : List Instr)) =
    ((List.range 4).flatMap fun k => ([.load .xmm8 (16 + k), .xor .xmm8 .xmm8 (var 0 k), .and .xmm8 .xmm8 .xmm9,
      .xor (var 0 k) (var 0 k) .xmm8, .store k (var 0 k)] : List VOp)).flatMap (VOp.code V 0) := rfl
  rw [Vec.restore, c, restoreOps, List.flatMap_append]
  rfl

theorem restoreOps_wf : ∀ o ∈ restoreOps, o.Wf := by decide

/-- The mask of the lanes whose digit is above the step. -/
def rmask (E : Env) (m : Nat → Word) : Word := (m 22 + E.sh uStep).sshiftRight 31

theorem restore_sem {E E' : Env} (a : Ag E E') {L L₁ : Lane} {H : Spec.Sha256.HashValue} (hm : ∀ k, (h : k < 8) → E.mid k = H[k])
    (h : Before H (msg E L.m) L.m 8 L₁) :
    let L' := sem E' (finalOps ++ restoreOps) L₁
    let v := Spec.Sha256.compress H (msg E L.m)
    (∀ k, (h : k < 4) → L'.m k = v[k] ^^^ ((L.m (16 + k) ^^^ v[k]) &&& rmask E L.m)) ∧ ∀ r, 16 ≤ r → L'.m r = L.m r := by
  intro L' v
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := h.1
  have v0 : L₁.x .xmm0 = (Spec.Sha256.rounds H (msg E L.m) 64)[0] := h0
  have v1 : L₁.x .xmm1 = (Spec.Sha256.rounds H (msg E L.m) 64)[1] := h1
  have v2 : L₁.x .xmm2 = (Spec.Sha256.rounds H (msg E L.m) 64)[2] := h2
  have v3 : L₁.x .xmm3 = (Spec.Sha256.rounds H (msg E L.m) 64)[3] := h3
  have km : rmask E' L₁.m = rmask E L.m := by
    unfold rmask; rw [h.2.2 22 (by decide), a.sh uStep (by decide)]
  refine ⟨fun k hk => ?_, fun r hr => (sem_keep E' _ (by decide) L₁ hr).trans (h.2.2 r hr)⟩
  rw [← km, ← h.2.2 _ (Nat.le_add_right 16 k)]
  show _ = (Vector.zipWith (· + ·) (Spec.Sha256.rounds H (msg E L.m) 64) H)[k] ^^^ ((_ ^^^ (Vector.zipWith (· + ·) (Spec.Sha256.rounds H (msg E L.m) 64) H)[k]) &&& _)
  rw [Vector.getElem_zipWith, ← hm k (by omega_using [hk]), ← a.mid k]
  match k, hk with
  | 0, _ => rw [← v0]; rfl
  | 1, _ => rw [← v1]; rfl
  | 2, _ => rw [← v2]; rfl
  | 3, _ => rw [← v3]; rfl

theorem rmask_tab : ∀ d < 16, ∀ t < 16, ((-BitVec.ofNat 32 d + BitVec.ofNat 32 t).sshiftRight 31 : Word) =
    if t < d then 0xffffffff else 0 := by decide

/-- Step `j`, inlined. -/
theorem vstep_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ j : Nat} (hj : j < 15) {u : State}
    (h : VI V S sig idx dg π pkSeed a16 t₀ δ c₀ j u) :
    WP isa V.vstep.inline u fun u' => VI V S sig idx dg π pkSeed a16 t₀ δ c₀ (j + 1) u' ∧ u'.zf = some (decide (j + 1 = 15)) := by
  have hb := rowsLen H
  have hG : 8 ≤ 4 * V.G := by omega_using [hb]
  have hmid := h.gg.vb.mid F
  generalize hHV : Spec.Sha256.stateAt u.mem (S + BitVec.ofNat 64 1600) = HV at hmid
  have hm : ∀ k, (hk : k < 8) → (envOf V u).mid k = HV[k] := fun k hk => by
    subst hHV
    simp only [envOf, Spec.Sha256.stateAt, Vector.getElem_ofFn]
    rw [h.gg.bx F, Offset.add_add]
  have hpk : pkSeed.length = 16 := F.env.pk_length
  have h16 := F.env.a16_length
  show WP isa (.seq V.hash (.block (V.restore ++ ([.alu .add .rsi (.imm 1)] ++ V.setStep)))) u _
  rw [restore_code]
  refine hash_vec H (st_of h.gg.rdy) hm restoreOps_wf rfl fun u₁ E' L₁ L' x a t b eL => ?_
  have q := fun l => restore_sem a hm (b l)
  -- The rows.
  have low : ∀ r < 23, ∀ l < 4 * V.G, rw' V u₁ r l = (L' l).m r := t.m
  have hi : ∀ r, 16 ≤ r → r < 23 → ∀ l < 4 * V.G, rw' V u₁ r l = rw' V u r l := fun r h₁ h₂ l hl => by
    rw [low r h₂ l hl, eL l]; exact (q l).2 r h₁
  have p₁ : GG V S a16 t₀ δ c₀ u₁ := h.gg.step H F
    (fun r hr => x.gpr r fun c => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c ⊢; rcases c with c | c | c | c <;> simp [c]))
    x.rd x.wr x.frame fun k hk _ _ => (t.sh k (by omega_using [hk])).trans (a.sh k hk)
  refine wp_addi fun u₂ w₂ => ?_
  have p₂ := p₁.upd H F w₂ (by decide)
  have r₂ : u₂.gpr .rsi = BitVec.ofNat 64 (j + 1) := by
    rw [w₂.gpr, x.gpr _ (by decide), h.rsi, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide,
      ← BitVec.ofNat_add]
  refine WP.mono (setStep_ok H F p₂ r₂ (by omega_using [hj])) fun u₃ ⟨p₃, g₃, R₃, h₃, s₃, z₃, _⟩ => ⟨⟨p₃, ?_, h₃, s₃, ?_, fun l hl => ?_⟩, z₃⟩
  · rw [g₃ _ (by decide)]; exact r₂
  · exact h.lanes.congr fun r h₁ h₂ l hl => (R₃ r h₂ l hl).trans ((urw w₂ (by decide) r l).trans (hi r h₁ h₂ l hl))
  have hd := F.d_le c₀ l
  have hc := F.c_lt c₀ l
  generalize hv : Spec.Sha256.compress HV (msg (envOf V u) (col V (u.gpr .r8) u.mem l)) = v at *
  have new : ∀ k, (hk : k < 4) → col V (u₃.gpr .r8) u₃.mem l (0 + k) =
      v[k] ^^^ ((col V (u.gpr .r8) u.mem l (16 + k) ^^^ v[k]) &&& rmask (envOf V u) (col V (u.gpr .r8) u.mem l)) := fun k hk => by
    refine (R₃ (0 + k) (by omega_using [hk]) l hl).trans ((urw w₂ (by decide) _ l).trans ((low _ (by omega_using [hk]) l hl).trans ?_))
    rw [eL l, Nat.zero_add]; subst hv; exact (q l).1 k hk
  have hmk : rmask (envOf V u) (col V (u.gpr .r8) u.mem l) = if j < dOf dg π c₀ l then 0xffffffff else 0 := by
    rw [rmask, h.ust, show col V (u.gpr .r8) u.mem l 22 = _ from h.lanes.digs l hl]
    exact rmask_tab _ (by omega_using [hd]) j (by omega_using [hj])
  by_cases c : j < dOf dg π c₀ l
  · rw [val_lo (by omega_using [c]), ← h.lanes.sigs l hl]
    refine vb_congr fun k hk => (new k hk).trans ?_
    rw [hmk, ite_eq_left c]; exact sel_ones _ _
  · rw [val_succ h16 hpk (by omega_using [c]), ← h.vals l hl]
    refine msg_hash hpk h16 ⟨h.gg.sh.w0, h.gg.sh.w1, h.gg.sh.w2, h.hash, h.gg.sh.pad, h.gg.sh.len⟩ F.hidx (by omega_using [hc])
      (by omega_using [hj]) (h.lanes.kps l hl) (h.lanes.chs l hl) hmid fun k hk => (new k hk).trans ?_
    rw [hmk, ite_eq_right c, hv]; exact sel_zero _ _

end VG.Proof.SlhDsa.X86_64.WotsSha2.Ver
