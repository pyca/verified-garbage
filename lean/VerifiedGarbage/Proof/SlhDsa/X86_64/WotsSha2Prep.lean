module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Loop
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the code before the steps of a group of chains, apart from the steps' proof.

/-!
# SLH-DSA (SHA2) on x86-64: before the steps of a group of chains

`Vec.prep` establishes `SInv` at 0 steps: the rows' address, the shared words
of the messages, `SK.seed` in every lane, and each lane's key pair address,
chain address and digit.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (WOTS_PRF WOTS_HASH sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (Entry Base Sz cv sext_ofNat)

variable {V : Vec} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## Instructions -/

theorem wp_mov32m {d : Reg} {m : MemOp} {a : Addr} {is : List Instr} {s : State} {Q : State → Prop} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 4) (k : ∀ s', Upd s s' d ((s.mem.readW a 32).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 d (.mem m) :: is)) s Q := by
  refine WP.cons (s' := s.setReg d ((s.mem.readW a 32).setWidth 64)) ?_ (k _ (Upd.setReg _ _ _))
  simp [exec, readSrc32, State.load32, ha, hin, State.setReg32]

theorem wp_bswap {d : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (bswap64 (s.gpr d)) → WP isa (.block is) s' Q) : WP isa (.block (.bswap d :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

theorem wp_ori {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.gpr d ||| v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .or d (.imm v) :: is)) s Q := WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

theorem wp_andi {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.gpr d &&& v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q := WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

theorem wp_lea {d : Reg} {n : String} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.syms n) → WP isa (.block is) s' Q) : WP isa (.block (.leaSym d n :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

/-! ## What the preparation keeps -/

/-- What holds from the rows' address on. -/
structure PI (V : Vec) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (δ i : Nat) (m₀ : Mem) (u : State) : Prop where
  base : Base hE u
  rdy : Rdy V δ u
  r13 : u.gpr .r13 = BitVec.ofNat 64 i
  frame : Frame [⟨S, 1600⟩] m₀ u.mem

/-- The registers of the preparation. -/
def Tmp (d : Reg) : Prop := d = .rax ∨ d = .rcx ∨ d = .rdx ∨ d = .r14 ∨ d = .r10

theorem Tmp.ne {d : Reg} (h : Tmp d) : ∀ r, r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15, .r8, .r9, .r13] → r ≠ d := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem base_sub {r : Reg} (h : r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15]) : r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15, .r8, .r9, .r13] :=
  List.mem_append_left [Reg.r8, .r9, .r13] h

theorem PI.upd {δ i : Nat} {m₀ : Mem} {u u' : State} (h : PI V hE δ i m₀ u) {d : Reg} {v : BitVec 64} (w : Upd u u' d v)
    (hd : Tmp d) : PI V hE δ i m₀ u' :=
  have g := fun r hr => w.other r (hd.ne r hr)
  ⟨h.base.regs w.mem w.rd w.wr fun r hr => g r (base_sub hr),
    ⟨h.rdy.hδ, by rw [g _ (by decide), g _ (by decide)]; exact h.rdy.r8,
      by rw [g _ (by decide), w.wr]; exact h.rdy.scr⟩, by rw [g _ (by decide)]; exact h.r13, by rw [w.mem]; exact h.frame⟩

theorem PI.same (H : Ok V) {δ i : Nat} {m₀ : Mem} {u u' : State} (h : PI V hE δ i m₀ u) (e : Same V u u') : PI V hE δ i m₀ u' :=
  ⟨e.base H h.rdy h.base, ⟨h.rdy.hδ, by rw [e.gpr]; exact h.rdy.r8,
    by rw [e.gpr, e.wr]; exact h.rdy.scr⟩, by rw [e.gpr]; exact h.r13, h.frame.trans (rows_scr H h.rdy h.base.rbx e.frame)⟩

/-- The rows' words. -/
abbrev rw' (V : Vec) (u : State) (r j : Nat) : Word := rowW V (u.gpr .r8) u.mem r j

theorem Upd.rw' {u u' : State} {d : Reg} {v : BitVec 64} (w : Upd u u' d v) (hd : Tmp d) (r j : Nat) : rw' V u' r j = rw' V u r j := by
  unfold WotsSha2.rw'; rw [w.mem, w.other _ (hd.ne _ (by decide))]

theorem RowSet.rw' {u u' : State} {r j : Nat} {v : Word} (e : RowSet V u u' r j v) {r' j' : Nat} (hr : r' < 24) (hj : j' < 4 * V.G) :
    rw' V u' r' j' = if r' = r ∧ j' = j then v else rw' V u r' j' := by
  unfold WotsSha2.rw'; rw [e.gpr]; exact e.rows r' hr j' hj

/-! ## The rows' address -/

theorem round64 (x : BitVec 64) (hx : x.toNat + 63 < 2 ^ 64) : ∃ δ < 64,
    (x + BitVec.signExtend 64 (63 : BitVec 32)) &&& BitVec.signExtend 64 (BitVec.ofInt 32 (-64)) = x + BitVec.ofNat 64 δ := by
  refine ⟨63 - (x.toNat + 63) % 64, by omega_using [], ?_⟩
  have e : ∀ y : BitVec 64, y &&& BitVec.signExtend 64 (BitVec.ofInt 32 (-64)) = (y >>> 6) <<< 6 := fun y => by
    have ht : ∀ i < 64, (BitVec.signExtend 64 (BitVec.ofInt 32 (-64))).getLsbD i = decide (6 ≤ i) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, ht i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : 6 ≤ i
    · simp [c, hi, show ¬ i < 6 by omega_using [c], show 6 + (i - 6) = i by omega_using [c]]
    · simp [c, show i < 6 by omega_using [c]]
  rw [e, show BitVec.signExtend 64 (63 : BitVec 32) = BitVec.ofNat 64 63 from by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  generalize x.toNat = n at *
  omega

theorem rowsAddr_ok {i : Nat} {u : State} (hb : Base hE u) (h13 : u.gpr .r13 = BitVec.ofNat 64 i) :
    WP isa (.block [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm 63), .alu .and .r8 (.imm (BitVec.ofInt 32 (-64)))]) u fun u' => ∃ δ, PI V hE δ i u.mem u' := by
  have hS := hE.scr_fit
  refine wp_mov fun u₁ w₁ => wp_addi fun u₂ w₂ => wp_andi fun u₃ w₃ => WP.block_nil ?_
  obtain ⟨δ, hδ, e⟩ := round64 S (by omega_using [hS])
  have g : ∀ r, r ≠ .r8 → u₃.gpr r = u.gpr r := fun r h₁ => by
    rw [w₃.other r h₁, w₂.other r h₁, w₁.other r h₁]
  have hm : u₃.mem = u.mem := by rw [w₃.mem, w₂.mem, w₁.mem]
  have hw : u₃.wr = u.wr := by rw [w₃.wr, w₂.wr, w₁.wr]
  have hbx : u₃.gpr .rbx = S := (g _ (by decide)).trans hb.rbx
  refine ⟨δ, hb.regs hm (by rw [w₃.rd, w₂.rd, w₁.rd]) hw fun r hr => g r ?_, ⟨hδ, ?_, ?_⟩,
    (g _ (by decide)).trans h13, by rw [hm]; exact Frame.refl _ _⟩
  · rintro rfl; revert hr; decide
  · rw [hbx, w₃.gpr, w₂.gpr, w₁.gpr, hb.rbx]; exact e
  · rw [hbx]
    have := hE.inScr (s := u₃) (by rw [hw, hb.wr]) (o := 0) (n := 1632) (by decide)
    rwa [show at' S 0 = S from BitVec.add_zero _] at this

/-! ## The bytes in memory -/

theorem readW_ext (m : Mem) (a : Addr) {k : Nat} (hk : k < 8) :
    (m.readW a 64).extractLsb' (8 * k) 8 = m (a + BitVec.ofNat 64 k) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hk]
  simp only [Mem.readW]
  rfl

theorem bytesAt_get {m : Mem} {a : Addr} {n : Nat} {l : List Byte} (h : bytesAt m a n = l) {k : Nat} (hk : k < n) :
    m (a + BitVec.ofNat 64 k) = l.getD k 0 := by
  subst h
  simp [bytesAt, List.getD_eq_getElem?_getD, hk]

/-- The words the code computes from bytes 3 and 8 to 15 of `a16`. -/
theorem word0 (b0 b1 b2 b3 b4 b5 b6 b7 c : Byte) :
    (((c.setWidth 64 : BitVec 64) <<< 24 ||| (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 : BitVec 64) >>> 40).setWidth 32 : Word) =
      c ++ b0 ++ b1 ++ b2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem word1 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    (((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 : BitVec 64) >>> 8).setWidth 32 : Word) = b3 ++ b4 ++ b5 ++ b6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem word2 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    (((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 : BitVec 64) <<< 24 ||| BitVec.signExtend 64 (0x50000 : BitVec 32)).setWidth 32 : Word) =
      b7 ++ BitVec.ofNat 8 WOTS_PRF ++ (0 : Byte) ++ (0 : Byte) := by
  have hc : ∀ i < 32, (BitVec.signExtend 64 (0x50000 : BitVec 32)).getLsbD i = ((0 : Byte) ++ BitVec.ofNat 8 WOTS_PRF ++ (0 : Byte) ++ (0 : Byte) : Word).getLsbD i := by
    decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hc i hi]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- Eight bytes, read and reversed. -/
theorem bswap64_get {m : Mem} {a : Addr} {f : Nat → Byte} (h : ∀ k < 8, m (a + BitVec.ofNat 64 k) = f k) :
    bswap64 (m.readW a 64) = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 ++ f 6 ++ f 7 := by
  have e : ∀ k, (hk : k < 8) → (m.readW a 64).extractLsb' (8 * k) 8 = f k := fun k hk => (readW_ext m a hk).trans (h k hk)
  unfold bswap64
  rw [← e 0 (by decide), ← e 1 (by decide), ← e 2 (by decide), ← e 3 (by decide), ← e 4 (by decide), ← e 5 (by decide),
    ← e 6 (by decide), ← e 7 (by decide)]

theorem bswap32_get {m : Mem} {a : Addr} {f : Nat → Byte} (h : ∀ k < 4, m (a + BitVec.ofNat 64 k) = f k) :
    bswap32 (m.readW a 32) = f 0 ++ f 1 ++ f 2 ++ f 3 := by
  have e : ∀ k, (hk : k < 4) → (m.readW a 32).extractLsb' (8 * k) 8 = f k := fun k hk => (Mem.readW_byte m a hk).symm.trans (h k hk)
  unfold bswap32
  rw [← e 0 (by decide), ← e 1 (by decide), ← e 2 (by decide), ← e 3 (by decide)]

/-! ## The shared words -/

/-- What the row of shared words holds before the steps. -/
structure Sh0 (V : Vec) (a16 : List Byte) (u : State) : Prop where
  sh : Shared (envOf V u) a16 WOTS_PRF 0
  ust : (envOf V u).sh uStep = 0
  uon : (envOf V u).sh uOnes = 0xffffffff

theorem Sh0.congr {u u' : State} (h : Sh0 V a16 u) (e : ∀ k < 8, rw' V u' 23 k = rw' V u 23 k) : Sh0 V a16 u' :=
  ⟨⟨(e _ (by decide)).trans h.sh.w0, (e _ (by decide)).trans h.sh.w1, (e _ (by decide)).trans h.sh.w2,
    (e _ (by decide)).trans h.sh.hash, (e _ (by decide)).trans h.sh.pad, (e _ (by decide)).trans h.sh.len⟩,
    (e _ (by decide)).trans h.ust, (e _ (by decide)).trans h.uon⟩

theorem trunc_id (v : Word) : ((v.setWidth 64 : BitVec 64).setWidth 32 : Word) = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem prepShared_ok (H : Ok V) {δ i : Nat} {m₀ : Mem} {u : State} (h : PI V hE δ i m₀ u) :
    WP isa (.block V.prepShared) u fun u' => PI V hE δ i m₀ u' ∧ u'.gpr .r14 = 0 ∧ Sh0 V a16 u' := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  have ha : ∀ k < 16, u.mem (at' S 3312 + BitVec.ofNat 64 k) = a16.getD k 0 := fun k hk =>
    bytesAt_get ((h.base.env sz).adrsA 0 (by decide)) hk
  unfold Vec.prepShared
  refine wp_movm (a := at' S 3320) (by rw [at_off, h.base.rbx]; rfl) (hE.inScr' h.base.rd h.base.wr (by decide)) fun u₁ w₁ => ?_
  refine wp_bswap fun u₂ w₂ => ?_
  have p₂ := (h.upd w₁ (Or.inl rfl)).upd w₂ (Or.inl rfl)
  refine wp_movzx8 (a := at' S 3315) (by rw [at_off, p₂.base.rbx]; rfl) (hE.inScr' p₂.base.rd p₂.base.wr (by decide)) fun u₃ w₃ => ?_
  refine wp_shl (by decide) (by decide) fun u₄ w₄ => wp_mov fun u₅ w₅ => wp_shr (by decide) (by decide) fun u₆ w₆ =>
    wp_or fun u₇ w₇ => ?_
  have p₇ := ((((p₂.upd w₃ (.inr (.inl rfl))).upd w₄ (.inr (.inl rfl))).upd w₅ (.inr (.inr (.inl rfl)))).upd w₆
    (.inr (.inr (.inl rfl)))).upd w₇ (.inr (.inl rfl))
  let f := fun k => a16.getD (8 + k) 0
  have hax : u₂.gpr .rax = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 ++ f 6 ++ f 7 := by
    rw [w₂.gpr, w₁.gpr]
    refine bswap64_get fun k hk => ?_
    rw [show at' S 3320 + BitVec.ofNat 64 k = at' S 3312 + BitVec.ofNat 64 (8 + k) by
      rw [Offset.add_add, Offset.add_add]; exact congrArg _ (congrArg _ (by omega_using []))]
    exact ha _ (by omega_using [hk])
  have hc : u₂.mem (at' S 3315) = a16.getD 3 0 := by
    rw [w₂.mem, w₁.mem, show at' S 3315 = at' S 3312 + BitVec.ofNat 64 3 from (Offset.add_add S 3312 3).symm]; exact ha 3 (by decide)
  have hcx : (u₇.gpr .rcx).setWidth 32 = a16.getD 3 0 ++ f 0 ++ f 1 ++ f 2 := by
    rw [w₇.gpr, w₆.gpr, w₅.gpr, w₄.other _ (by decide), w₃.other _ (by decide), hax, w₆.other _ (by decide),
      w₅.other _ (by decide), w₄.gpr, w₃.gpr, hc]
    exact word0 _ _ _ _ _ _ _ _ _
  have hax₇ : u₇.gpr .rax = u₂.gpr .rax := by
    rw [w₇.other _ (by decide), w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide)]
  refine wp_rowSet H p₇.rdy (r := 23) (j := uW0) (by decide) (hw _ (by decide)) fun u₈ e₈ => ?_
  refine wp_mov fun u₉ w₉ => wp_shr (by decide) (by decide) fun u₁₀ w₁₀ => ?_
  have p₁₀ := ((p₇.same H e₈.toSame).upd w₉ (.inr (.inr (.inl rfl)))).upd w₁₀ (.inr (.inr (.inl rfl)))
  have hdx : (u₁₀.gpr .rdx).setWidth 32 = f 3 ++ f 4 ++ f 5 ++ f 6 := by
    rw [w₁₀.gpr, w₉.gpr, e₈.gpr, hax₇, hax]; exact word1 _ _ _ _ _ _ _ _
  refine wp_rowSet H p₁₀.rdy (r := 23) (j := uW1) (by decide) (hw _ (by decide)) fun u₁₁ e₁₁ => ?_
  refine wp_shl (by decide) (by decide) fun u₁₂ w₁₂ => wp_ori fun u₁₃ w₁₃ => ?_
  have p₁₃ := ((p₁₀.same H e₁₁.toSame).upd w₁₂ (.inl rfl)).upd w₁₃ (.inl rfl)
  have hx2 : (u₁₃.gpr .rax).setWidth 32 = f 7 ++ BitVec.ofNat 8 WOTS_PRF ++ (0 : Byte) ++ (0 : Byte) := by
    rw [w₁₃.gpr, w₁₂.gpr, e₁₁.gpr, w₁₀.other _ (by decide), w₉.other _ (by decide), e₈.gpr, hax₇, hax]
    exact word2 _ _ _ _ _ _ _ _
  refine wp_rowSet H p₁₃.rdy (r := 23) (j := uW2) (by decide) (hw _ (by decide)) fun u₁₄ e₁₄ => ?_
  refine wp_mov32i fun u₁₅ w₁₅ => ?_
  have p₁₅ := (p₁₃.same H e₁₄.toSame).upd w₁₅ (.inr (.inr (.inr (.inl rfl))))
  refine wp_rowSet H p₁₅.rdy (r := 23) (j := uHash) (by decide) (hw _ (by decide)) fun u₁₆ e₁₆ => ?_
  have p₁₆ := p₁₅.same H e₁₆.toSame
  refine wp_rowSet H p₁₆.rdy (r := 23) (j := uStep) (by decide) (hw _ (by decide)) fun u₁₇ e₁₇ => ?_
  refine wp_mov32i fun u₁₈ w₁₈ => ?_
  have p₁₈ := (p₁₆.same H e₁₇.toSame).upd w₁₈ (.inl rfl)
  refine wp_rowSet H p₁₈.rdy (r := 23) (j := uPad) (by decide) (hw _ (by decide)) fun u₁₉ e₁₉ => ?_
  refine wp_mov32i fun u₂₀ w₂₀ => ?_
  have p₂₀ := (p₁₈.same H e₁₉.toSame).upd w₂₀ (.inl rfl)
  refine wp_rowSet H p₂₀.rdy (r := 23) (j := uLen) (by decide) (hw _ (by decide)) fun u₂₁ e₂₁ => ?_
  refine wp_mov32i fun u₂₂ w₂₂ => ?_
  have p₂₂ := (p₂₀.same H e₂₁.toSame).upd w₂₂ (.inl rfl)
  refine wp_rowSet H p₂₂.rdy (r := 23) (j := uOnes) (by decide) (hw _ (by decide)) fun u₂₃ e₂₃ => WP.block_nil ?_
  have R : ∀ k < 8, rw' V u₂₃ 23 k = if k = uOnes then 0xffffffff else if k = uLen then 816 else if k = uPad then 0x8000 else
      if k = uStep then 0 else if k = uHash then 0 else if k = uW2 then f 7 ++ BitVec.ofNat 8 WOTS_PRF ++ (0 : Byte) ++ (0 : Byte) else
      if k = uW1 then f 3 ++ f 4 ++ f 5 ++ f 6 else if k = uW0 then a16.getD 3 0 ++ f 0 ++ f 1 ++ f 2 else rw' V u₇ 23 k := fun k hk => by
    have l := hw k hk
    have n : 23 < 24 := by decide
    rw [e₂₃.rw' n l, Upd.rw' w₂₂ (.inl rfl), e₂₁.rw' n l, Upd.rw' w₂₀ (.inl rfl), e₁₉.rw' n l, Upd.rw' w₁₈ (.inl rfl),
      e₁₇.rw' n l, e₁₆.rw' n l, Upd.rw' w₁₅ (.inr (.inr (.inr (.inl rfl)))), e₁₄.rw' n l, Upd.rw' w₁₃ (.inl rfl), Upd.rw' w₁₂ (.inl rfl),
      e₁₁.rw' n l, Upd.rw' w₁₀ (.inr (.inr (.inl rfl))), Upd.rw' w₉ (.inr (.inr (.inl rfl))), e₈.rw' n l,
      w₂₂.gpr, w₂₀.gpr, w₁₈.gpr, e₁₆.gpr, w₁₅.gpr, hx2, hdx, hcx]
    simp only [true_and, trunc_id]
  have h14 : u₂₃.gpr .r14 = 0 := by
    rw [e₂₃.gpr, w₂₂.other _ (by decide), e₂₁.gpr, w₂₀.other _ (by decide), e₁₉.gpr, w₁₈.other _ (by decide), e₁₇.gpr, e₁₆.gpr, w₁₅.gpr]
    rfl
  exact ⟨p₂₂.same H e₂₃.toSame, h14, ⟨⟨R _ (by decide), R _ (by decide), R _ (by decide), (R _ (by decide)).trans rfl,
    R _ (by decide), R _ (by decide)⟩, R _ (by decide), R _ (by decide)⟩⟩

/-! ## `SK.seed` -/

/-- A stored row. -/
theorem wp_rowStore (H : Ok V) {δ : Nat} {s : State} (h : Rdy V δ s) {r : Nat} (hr : r < 23) {x : XReg} (hx : Nt x) :
    WP isa (.block [V.store (V.row r) x]) s fun s' => Same V s s' ∧ ∀ r' < 24, ∀ j < 4 * V.G,
      (r' = 23 → j < 8) → rw' V s' r' j = if r' = r then s.zdword x j else rw' V s r' j := by
  refine WP.mono (St.store H (st_of h) hr hx (row_ea V s r)) fun s' ⟨e, t⟩ => ⟨e, fun r' hr' j hj h8 => ?_⟩
  by_cases c : r' = 23
  · subst c
    rw [ite_eq_right (by omega_using [hr])]
    exact t.sh j (Nat.lt_of_lt_of_le (h8 rfl) (by decide))
  · refine (t.m r' (by omega_using [hr', c]) j hj).trans ?_
    unfold upd; rfl

/-- Word `w` of `SK.seed`. -/
def seedW (l : List Byte) (w : Nat) : Word :=
  l.getD (4 * w) 0 ++ l.getD (4 * w + 1) 0 ++ l.getD (4 * w + 2) 0 ++ l.getD (4 * w + 3) 0

/-- A word of `SK.seed` in every lane, from any state where the code can read it. -/
theorem seed_ok (H : Ok V) {δ w : Nat} (hw : w < 4) {u : State} (hy : Rdy V δ u) (hbx : u.gpr .rbx = S)
    (hin : InRegions (u.rd ++ u.wr) (at' S (3168 + 4 * w)) 4) (hs : SkAt sha2_128s u.mem S skSeed) :
    WP isa (.block (V.prepSeed w)) u fun u' => SameX V u u' ∧ (∀ g, g ≠ .rax → u'.gpr g = u.gpr g) ∧
      ∀ r < 24, ∀ j < 4 * V.G, (r = 23 → j < 8) → rw' V u' r j = if r = w then seedW skSeed w else rw' V u r j := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have h0 : 0 < 4 * V.G := by omega_using [hG]
  have ho : ∀ k < 4, u.mem (at' S (3168 + 4 * w) + BitVec.ofNat 64 k) = skSeed.getD (4 * w + k) 0 := fun k hk => by
    rw [Offset.add_add, Nat.add_assoc, ← Offset.add_add]; exact bytesAt_get hs (by show _ < 16; omega_using [hw, hk])
  have up : ∀ {v v' : State} {x : BitVec 64}, Upd v v' .rax x → SameX V v v' := fun w =>
    ⟨fun g hg => w.other g fun e => hg (by rw [e]; decide), w.rd, w.wr, w.syms, by rw [w.mem]; exact Frame.refl _ _⟩
  have rd : ∀ {v v' : State}, Rdy V δ v → SameX V v v' → Rdy V δ v' := fun h x =>
    ⟨h.hδ, by rw [x.gpr _ (by decide), x.gpr _ (by decide)]; exact h.r8, by rw [x.gpr _ (by decide), x.wr]; exact h.scr⟩
  unfold Vec.prepSeed
  refine wp_mov32m (a := at' S (3168 + 4 * w)) (by rw [at_off, hbx]; rfl) hin fun u₁ w₁ => wp_bswap32 fun u₂ w₂ => ?_
  have x₂ := (up w₁).trans (up w₂)
  have hx : (u₂.gpr .rax).setWidth 32 = seedW skSeed w := by
    rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id]; exact bswap32_get (f := fun k => skSeed.getD (4 * w + k) 0) ho
  refine wp_rowSet H (rd hy x₂) (r := w) (j := 0) (by omega_using [hw]) h0 fun u₃ e₃ => ?_
  have x₃ := x₂.trans e₃.toSame.x
  rw [hx] at e₃
  have hbc := H.bcst (d := .xmm8) (row_ea V u₃ w)
    (inRegions_rw ((rd hy x₃).row H (k := 4) (at_lt H (r := w) (j := 0) (by omega_using [hw]) h0)))
  refine WP.block_append (M := isa) (l₁ := [V.bcst .xmm8 (V.row w)]) (l₂ := [V.store (V.row w) .xmm8]) (WP.mono hbc fun u₄ v₄ => ?_)
  have x₄ := x₃.trans (Same.x (V := V) (s := u₃) (s' := u₄) ⟨v₄.gpr, v₄.rd, v₄.wr, v₄.syms, by rw [v₄.mem]; exact Frame.refl _ _⟩)
  refine WP.mono (wp_rowStore H (rd hy x₄) (r := w) (by omega_using [hw]) (x := .xmm8) (by decide)) fun u₅ ⟨e₅, r₅⟩ =>
    ⟨x₄.trans e₅.x, fun g hg => by rw [e₅.gpr, v₄.gpr, e₃.gpr, w₂.other g hg, w₁.other g hg], fun r hr j hj h8 => ?_⟩
  rw [r₅ r hr j hj h8]
  by_cases c : r = w
  · rw [ite_eq_left c, ite_eq_left c, v₄.val j hj]
    exact (e₃.rw' (r' := w) (j' := 0) (by omega_using [hw]) h0).trans (ite_eq_left ⟨rfl, rfl⟩)
  · rw [ite_eq_right c, ite_eq_right c]
    have : rw' V u₄ r j = rw' V u₃ r j := by unfold WotsSha2.rw'; rw [v₄.gpr, v₄.mem]
    rw [this, e₃.rw' hr hj, ite_eq_right (fun x => c x.1), Upd.rw' w₂ (.inl rfl), Upd.rw' w₁ (.inl rfl)]

theorem prepSeed_ok (H : Ok V) {δ i w : Nat} (hw : w < 4) {m₀ : Mem} {u : State} (h : PI V hE δ i m₀ u) :
    WP isa (.block (V.prepSeed w)) u fun u' => PI V hE δ i m₀ u' ∧ u'.gpr .r14 = u.gpr .r14 ∧
      ∀ r < 24, ∀ j < 4 * V.G, (r = 23 → j < 8) → rw' V u' r j = if r = w then seedW skSeed w else rw' V u r j :=
  WP.mono (seed_ok H hw h.rdy h.base.rbx (hE.inScr' h.base.rd h.base.wr (by omega_using [hw])) (h.base.sk sz)) fun u' ⟨x, g, R⟩ =>
    ⟨⟨SameH.base H h.rdy h.base ⟨fun r hr => x.gpr r fun c => hr (.tail _ c), x.rd, x.wr, x.syms, x.frame⟩,
      ⟨h.rdy.hδ, by rw [x.gpr _ (by decide), x.gpr _ (by decide)]; exact h.rdy.r8, by rw [x.gpr _ (by decide), x.wr]; exact h.rdy.scr⟩,
      (x.gpr _ (by decide)).trans h.r13, h.frame.trans (rows_scr H h.rdy h.base.rbx x.frame)⟩, g _ (by decide), R⟩

/-! ## The lanes' addresses and digits -/

theorem shl16_trunc (n : Nat) : ((BitVec.ofNat 64 n <<< 16).setWidth 32 : Word) = BitVec.ofNat 32 n <<< 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ea_digitOp (s : State) {c : Nat} (hb : s.gpr .rbx = S) (hc : s.gpr .rax = BitVec.ofNat 64 c) :
    s.ea digitOp = at' S (Layout.oDigits + c) := by
  have e : BitVec.ofInt 64 (Layout.oDigits : Int) = BitVec.ofNat 64 Layout.oDigits := BitVec.ofInt_natCast ..
  simp only [State.ea, digitOp, hb, hc, e, BitVec.mul_one]
  rw [Offset.add_add]
  exact congrArg _ (congrArg _ (Nat.add_comm ..))

theorem ea_lane (s : State) {j : Nat} (r : Nat) (h : s.gpr .r10 = BitVec.ofNat 64 j) :
    s.ea (V.lane r) = s.gpr .r8 + BitVec.ofNat 64 (V.at r j) := by
  have e : BitVec.ofInt 64 (V.at r 0 : Int) = BitVec.ofNat 64 (V.at r 0) := BitVec.ofInt_natCast ..
  have m : BitVec.ofNat 64 j * BitVec.ofNat 64 4 = BitVec.ofNat 64 (j * 4) := BitVec.ofNat_mul .. |>.symm
  simp only [State.ea, Vec.lane, h, e, m]
  rw [Offset.add_add]
  exact congrArg _ (congrArg _ (by unfold Vec.at; omega_using []))

theorem low2 : ∀ j < 16, BitVec.ofNat 64 j &&& BitVec.signExtend 64 (3 : BitVec 32) = BitVec.ofNat 64 (j % 4) := by decide
theorem high2 : ∀ j < 16, BitVec.ofNat 64 j >>> 2 = BitVec.ofNat 64 (j / 4) := by decide

/-- After the first `j` lanes, from `u₀`. -/
structure LI (V : Vec) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (δ i : Nat) (m₀ : Mem) (u₀ : State) (n : Nat)
    (u : State) : Prop where
  pi : PI V hE δ i m₀ u
  r14 : u.gpr .r14 = u₀.gpr .r14
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  low : ∀ r < 24, r ≠ 20 → r ≠ 21 → r ≠ 22 → ∀ j < 4 * V.G, rw' V u r j = rw' V u₀ r j
  kps : ∀ j < n, rw' V u 20 j = BitVec.ofNat 32 (kp + j % 4) <<< 16
  chs : ∀ j < n, rw' V u 21 j = BitVec.ofNat 32 (i + j / 4) <<< 16
  digs : ∀ j < n, i + j / 4 < 35 → rw' V u 22 j = BitVec.ofNat 32 (digitAt σ.mem S (i + j / 4))

theorem prepLane_ok (H : Ok V) {δ i : Nat} (hi : i < 35) {m₀ : Mem} {u₀ u : State} {n : Nat} (hn : n < 4 * V.G)
    (h : LI V hE δ i m₀ u₀ n u) : WP isa (.block V.prepLane) u fun u' =>
      LI V hE δ i m₀ u₀ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hb := rowsLen H
  have hG : 4 * V.G ≤ 16 := by omega_using [hb]
  unfold Vec.prepLane
  refine wp_mov fun u₁ w₁ => wp_andi fun u₂ w₂ => wp_add fun u₃ w₃ => wp_shl (by decide) (by decide) fun u₄ w₄ => ?_
  have p₄ := (((h.pi.upd w₁ (.inl rfl)).upd w₂ (.inl rfl)).upd w₃ (.inl rfl)).upd w₄ (.inl rfl)
  have t₄ : u₄.gpr .r10 = BitVec.ofNat 64 n := by
    rw [w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide)]; exact h.r10
  have v₄ : (u₄.gpr .rax).setWidth 32 = BitVec.ofNat 32 (kp + n % 4) <<< 16 := by
    rw [w₄.gpr, w₃.gpr, w₂.gpr, w₁.gpr, w₂.other _ (by decide), w₁.other _ (by decide), h.pi.base.r12, h.r10,
      low2 n (by omega_using [hn, hG]), ← BitVec.ofNat_add, Nat.add_comm]
    exact shl16_trunc _
  refine wp_rowSetAt H p₄.rdy (r := 20) (j := n) (by decide) hn (ea_lane _ _ t₄) fun u₅ e₅ => ?_
  have p₅ := p₄.same H e₅.toSame
  have t₅ : u₅.gpr .r10 = BitVec.ofNat 64 n := by rw [e₅.gpr]; exact t₄
  refine wp_mov fun u₆ w₆ => wp_shr (by decide) (by decide) fun u₇ w₇ => wp_add fun u₈ w₈ => ?_
  have p₈ := ((p₅.upd w₆ (.inl rfl)).upd w₇ (.inl rfl)).upd w₈ (.inl rfl)
  have t₈ : u₈.gpr .r10 = BitVec.ofNat 64 n := by
    rw [w₈.other _ (by decide), w₇.other _ (by decide), w₆.other _ (by decide)]; exact t₅
  have x₈ : u₈.gpr .rax = BitVec.ofNat 64 (i + n / 4) := by
    rw [w₈.gpr, w₇.gpr, w₆.gpr, w₇.other _ (by decide), w₆.other _ (by decide), p₅.r13, t₅,
      high2 n (by omega_using [hn, hG]), ← BitVec.ofNat_add, Nat.add_comm]
  refine wp_movzx8 (ea_digitOp u₈ p₈.base.rbx x₈) (hE.inScr' p₈.base.rd p₈.base.wr (by
    show 30368 + _ + 1 ≤ _; omega_using [hi, hn, hG])) fun u₉ w₉ => ?_
  have p₉ := p₈.upd w₉ (.inr (.inl rfl))
  have t₉ : u₉.gpr .r10 = BitVec.ofNat 64 n := (w₉.other _ (by decide)).trans t₈
  have v₉ : i + n / 4 < 35 → (u₉.gpr .rcx).setWidth 32 = BitVec.ofNat 32 (digitAt σ.mem S (i + n / 4)) := fun hc => by
    rw [w₉.gpr, p₈.base.digit sz (show i + n / 4 < sha2_128s.len from hc), digitAt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (by decide)
  refine wp_rowSetAt H p₉.rdy (r := 22) (j := n) (by decide) hn (ea_lane _ _ t₉) fun u₁₀ e₁₀ => ?_
  have p₁₀ := p₉.same H e₁₀.toSame
  refine wp_shl (by decide) (by decide) fun u₁₁ w₁₁ => ?_
  have p₁₁ := p₁₀.upd w₁₁ (.inl rfl)
  have t₁₁ : u₁₁.gpr .r10 = BitVec.ofNat 64 n := by rw [w₁₁.other _ (by decide), e₁₀.gpr]; exact t₉
  have v₁₁ : (u₁₁.gpr .rax).setWidth 32 = BitVec.ofNat 32 (i + n / 4) <<< 16 := by
    rw [w₁₁.gpr, e₁₀.gpr, w₉.other _ (by decide), x₈]; exact shl16_trunc _
  refine wp_rowSetAt H p₁₁.rdy (r := 21) (j := n) (by decide) hn (ea_lane _ _ t₁₁) fun u₁₂ e₁₂ => ?_
  have p₁₂ := p₁₁.same H e₁₂.toSame
  refine wp_addi fun u₁₃ w₁₃ => ?_
  have p₁₃ := p₁₂.upd w₁₃ (.inr (.inr (.inr (.inr rfl))))
  have t₁₃ : u₁₃.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₁₃.gpr, e₁₂.gpr, t₁₁, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide, ← BitVec.ofNat_add]
  refine wp_cmpi fun u₁₄ g₁₄ m₁₄ rd₁₄ wr₁₄ sy₁₄ z₁₄ => WP.block_nil ⟨?_, by
    rw [z₁₄, t₁₃, sext_ofNat (by omega_using [hG]), Wots4.zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]⟩
  have p₁₄ : PI V hE δ i m₀ u₁₄ := p₁₃.same H ⟨g₁₄, rd₁₄, wr₁₄, sy₁₄, by rw [m₁₄]; exact Frame.refl _ _⟩
  have R : ∀ r < 24, ∀ j < 4 * V.G, rw' V u₁₄ r j = if r = 21 ∧ j = n then BitVec.ofNat 32 (i + n / 4) <<< 16 else
      if r = 22 ∧ j = n then (u₉.gpr .rcx).setWidth 32 else
      if r = 20 ∧ j = n then BitVec.ofNat 32 (kp + n % 4) <<< 16 else rw' V u r j := fun r hr j hj => by
    have e : rw' V u₁₄ r j = rw' V u₁₃ r j := by unfold WotsSha2.rw'; rw [g₁₄, m₁₄]
    rw [e, Upd.rw' w₁₃ (.inr (.inr (.inr (.inr rfl)))), e₁₂.rw' hr hj, Upd.rw' w₁₁ (.inl rfl), e₁₀.rw' hr hj,
      Upd.rw' w₉ (.inr (.inl rfl)), Upd.rw' w₈ (.inl rfl), Upd.rw' w₇ (.inl rfl), Upd.rw' w₆ (.inl rfl),
      e₅.rw' hr hj, Upd.rw' w₄ (.inl rfl), Upd.rw' w₃ (.inl rfl), Upd.rw' w₂ (.inl rfl), Upd.rw' w₁ (.inl rfl), v₄, v₁₁]
  refine ⟨p₁₄, ?_, by rw [g₁₄]; exact t₁₃, fun r hr h₀ h₁ h₂ j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hc => ?_⟩
  · rw [g₁₄, w₁₃.other _ (by decide), e₁₂.gpr, w₁₁.other _ (by decide), e₁₀.gpr, w₉.other _ (by decide), w₈.other _ (by decide),
      w₇.other _ (by decide), w₆.other _ (by decide), e₅.gpr, w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide)]; exact h.r14
  · rw [R r hr j hj, ite_eq_right (fun c => h₁ c.1), ite_eq_right (fun c => h₂ c.1), ite_eq_right (fun c => h₀ c.1)]
    exact h.low r hr h₀ h₁ h₂ j hj
  all_goals
    rw [R _ (by decide) j (by omega_using [hj, hn])]
    simp only [true_and, false_and, ite_false, show ¬ (20 = 22) by decide, show ¬ (20 = 21) by decide, show ¬ (21 = 22) by decide,
      show ¬ (21 = 20) by decide, show ¬ (22 = 21) by decide, show ¬ (22 = 20) by decide]
    by_cases c : j = n
  · subst c; exact ite_eq_left rfl
  · rw [ite_eq_right c]; exact h.kps j (by omega_using [hj, c])
  · subst c; exact ite_eq_left rfl
  · rw [ite_eq_right c]; exact h.chs j (by omega_using [hj, c])
  · subst c; rw [ite_eq_left rfl]; exact v₉ hc
  · rw [ite_eq_right c]; exact h.digs j (by omega_using [hj, c]) hc

/-! ## All of it -/

theorem list16 {l : List Byte} (h : l.length = 16) : (List.range 16).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem (by simp [h])
  intro k h₁ h₂
  simp [List.getD_eq_getElem?_getD, h₂]

theorem vb_seed {m : Nat → Word} {l : List Byte} (hl : l.length = 16) (h : ∀ w < 4, m w = seedW l w) : vb m 0 = l := by
  have b : ∀ a b c d : Byte, Spec.Sha256.wordBytes (a ++ b ++ c ++ d : Word) = [a, b, c, d] := fun a b c d => by
    unfold Spec.Sha256.wordBytes
    have e₀ : (a ++ b ++ c ++ d : Word).extractLsb' 24 8 = a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      iterate 8 (rcases i with _ | i; · simp)
      omega
    have e₁ : (a ++ b ++ c ++ d : Word).extractLsb' 16 8 = b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      iterate 8 (rcases i with _ | i; · simp)
      omega
    have e₂ : (a ++ b ++ c ++ d : Word).extractLsb' 8 8 = c := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      iterate 8 (rcases i with _ | i; · simp)
      omega
    have e₃ : (a ++ b ++ c ++ d : Word).extractLsb' 0 8 = d := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      iterate 8 (rcases i with _ | i; · simp)
      omega
    rw [e₀, e₁, e₂, e₃]
  refine Eq.trans ?_ (list16 hl)
  show Spec.Sha256.wordBytes (m 0) ++ (Spec.Sha256.wordBytes (m 1) ++ (Spec.Sha256.wordBytes (m 2) ++ (Spec.Sha256.wordBytes (m 3) ++ []))) = _
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold seedW
  rw [b, b, b, b]; rfl

/-- Before the lanes: the rows' address, the shared words, and `SK.seed`. -/
structure Prepped (V : Vec) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (δ i : Nat) (m₀ : Mem) (u : State) : Prop where
  pi : PI V hE δ i m₀ u
  r14 : u.gpr .r14 = 0
  r10 : u.gpr .r10 = 0
  sh : Sh0 V a16 u
  seed : ∀ w < 4, ∀ j < 4 * V.G, rw' V u w j = seedW skSeed w

theorem prep_ok (H : Ok V) {i : Nat} {u : State} (hb : Base hE u) (h13 : u.gpr .r13 = BitVec.ofNat 64 i) :
    WP isa (.block V.prep) u fun u' => ∃ δ, Prepped V hE δ i u.mem u' := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  unfold Vec.prep
  rw [List.append_assoc, List.append_assoc]
  refine WP.block_append (WP.mono (rowsAddr_ok (V := V) hb h13) fun u₁ ⟨δ, p₁⟩ => ?_)
  refine WP.block_append (WP.mono (prepShared_ok H p₁) fun u₂ ⟨p₂, r14₂, s₂⟩ => ?_)
  refine WP.block_append (WP.mono (Wots4.wp_range_flatMap (P := fun n v => PI V hE δ i u.mem v ∧ v.gpr .r14 = 0 ∧ Sh0 V a16 v ∧
      ∀ w < n, ∀ j < 4 * V.G, rw' V v w j = seedW skSeed w) 4 ⟨p₂, r14₂, s₂, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun n hn v ⟨p, r, s, d⟩ => WP.mono (prepSeed_ok H hn p) fun v' ⟨p', r', R⟩ => ⟨p', r'.trans r, s.congr fun k hk => ?_,
      fun w hw j hj => ?_⟩) fun u₃ ⟨p₃, r14₃, s₃, d₃⟩ => ?_)
  · rw [R 23 (by decide) k (Nat.lt_of_lt_of_le hk hG) (fun _ => hk), ite_eq_right (by omega_using [hn])]
  · rw [R w (by omega_using [hw, hn]) j hj (fun c => by omega_using [c, hw, hn])]
    by_cases c : w = n
    · rw [ite_eq_left c, c]
    · rw [ite_eq_right c]; exact d w (by omega_using [hw, c]) j hj
  refine wp_mov32i fun u₄ w₄ => WP.block_nil ⟨δ, p₃.upd w₄ (.inr (.inr (.inr (.inr rfl)))), (w₄.other _ (by decide)).trans r14₃, w₄.gpr,
    s₃.congr fun k _ => Upd.rw' w₄ (.inr (.inr (.inr (.inr rfl)))) _ _, fun w hw j hj =>
      (Upd.rw' w₄ (.inr (.inr (.inr (.inr rfl)))) _ _).trans (d₃ w hw j hj)⟩

/-- The lanes' addresses and digits. -/
theorem lanes_ok (H : Ok V) {δ i : Nat} (hi : i < 35) {m₀ : Mem} {u₃ : State} (h : Prepped V hE δ i m₀ u₃) :
    WP isa (.loop (.block V.prepLane) .ne) u₃ (SInv V hE δ i m₀ 0) := by
  have hb := rowsLen H
  have hG : 8 ≤ 4 * V.G := by omega_using [hb]
  refine WP.mono (WP.loop (M := isa) (Q := LI V hE δ i m₀ u₃ (4 * V.G)) (Inv := fun (n : Nat) (v : State) => 1 ≤ n ∧ n ≤ 4 * V.G ∧
    LI V hE δ i m₀ u₃ (4 * V.G - n) v) (fun n v hv => ?_) (4 * V.G) u₃ ⟨by omega_using [hG], Nat.le_refl _, by
      rw [Nat.sub_self]
      exact ⟨h.pi, rfl, h.r10, fun _ _ _ _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) fun u₄ q => ?_
  · obtain ⟨h₁, h₂, hv⟩ := hv
    refine WP.mono (prepLane_ok H hi (by omega_using [h₁, h₂]) hv) fun v' ⟨hv', z⟩ => ?_
    by_cases c : n = 1
    · subst c
      rw [show 4 * V.G - 1 + 1 = 4 * V.G by omega_using [hG]] at hv' z
      exact Or.inl ⟨by rw [Wots4.eval_ne z, decide_eq_true rfl]; rfl, hv'⟩
    · refine Or.inr ⟨by rw [Wots4.eval_ne z, decide_eq_false (by omega_using [c, h₁, h₂])]; rfl, n - 1, by omega_using [h₁],
        ⟨by omega_using [c, h₁], by omega_using [h₂], ?_⟩⟩
      rw [show 4 * V.G - (n - 1) = 4 * V.G - n + 1 by omega_using [c, h₁, h₂]]; exact hv'
  have s₄ := h.sh.congr (u' := u₄) fun k hk => q.low 23 (by decide) (by decide) (by decide) (by decide) k (Nat.lt_of_lt_of_le hk hG)
  exact ⟨q.pi.base, q.pi.rdy, q.pi.r13, q.r14.trans h.r14, s₄.sh, s₄.ust, s₄.uon, q.kps, q.chs, q.digs,
    fun j hj => vb_seed (by rw [← (h.pi.base.sk sz : SkAt sha2_128s u₃.mem S skSeed)]; simp [bytesAt]; rfl) fun w hw =>
      (q.low w (by omega_using [hw]) (by omega_using [hw]) (by omega_using [hw]) (by omega_using [hw]) j hj).trans (h.seed w hw j hj),
    fun _ _ _ h => absurd h (Nat.not_lt_zero _), q.pi.frame⟩

end VG.Proof.SlhDsa.X86_64.WotsSha2
