module

public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Impl.SlhDsa.X86.Xmss
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Covers

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `xmssTree`: the setting

What the proof of `xmssTree` (`Impl/SlhDsa/X86/Xmss.lean`) works with: the
parameter sets (`PS`); from the entry state `s₀` (`Ent`: the precondition),
`scratch`, the signature `sig` (argument 0), and `PK.seed`, the tree's
address `a16`, `SK.seed` and the message as `s₀` holds them (`pkOf`, `aOf`,
`skOf`, `msgOf`); the regions the body may change (`W`); and what every state
of the body keeps (`Ctx`): `ebx`, `esp` (16 below the entry's), the
permissions, and memory but within `W` as the leaf's push left it, from which
`Env`, `SK.seed` and the arguments follow (`Ctx.env`, `Ctx.sk`, `Ctx.arg`).
A call from such a state pushes its arguments below it, and its callee's
regions are those of `Regions` (`callee_regions`, `callee_cov`). Also the
single instructions on bytes (`wp_movzx8`, `wp_store8`), a block as two
pieces (`Piece.block_append`), and the geometry of `scratch` and of the
stack below `esp`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.XmssT

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)

/-! ## The parameter sets -/

/-- What the proof needs of a parameter set: SHAKE-128s, SHAKE-128f,
SHAKE-256s or SHA2-128s. -/
structure PS (p : Params) : Prop where
  cases : (p.n = 16 ∧ p.len = 35 ∧ p.hp = 9) ∨ (p.n = 16 ∧ p.len = 35 ∧ p.hp = 3) ∨
    (p.n = 32 ∧ p.len = 67 ∧ p.hp = 8)
  lgw : p.lgw = 4
  fam : Proof.SlhDsa.Fam7 p

theorem PS.of {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : PS p := by
  rcases h with rfl | rfl | rfl
  · exact ⟨.inl ⟨rfl, by decide, rfl⟩, rfl, .inl rfl⟩
  · exact ⟨.inr (.inl ⟨rfl, by decide, rfl⟩), rfl, .inl rfl⟩
  · exact ⟨.inr (.inr ⟨rfl, by decide, rfl⟩), rfl, .inl rfl⟩

theorem PS.sha2 : PS sha2_128s := ⟨.inl ⟨rfl, by decide, rfl⟩, rfl, .inr rfl⟩

section PSFacts
variable {p : Params} (hp : PS p)
include hp

theorem PS.n32 : p.n ≤ 32 := by rcases hp.cases with h | h | h <;> omega_using [h.1]
theorem PS.n16 : 16 ≤ p.n := by rcases hp.cases with h | h | h <;> omega_using [h.1]
theorem PS.n4 : p.n % 4 = 0 := by rcases hp.cases with h | h | h <;> omega_using [h.1]
theorem PS.nv : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by rcases hp.cases with h | h | h <;> omega_using [h.1]
theorem PS.len : p.len = 2 * p.n + 3 := by rcases hp.cases with h | h | h <;> omega_using [h.1, h.2.1]
theorem PS.hp9 : p.hp ≤ 9 := by rcases hp.cases with h | h | h <;> omega_using [h.2.2]
theorem PS.hp3 : 3 ≤ p.hp := by rcases hp.cases with h | h | h <;> omega_using [h.2.2]
theorem PS.pow : 2 ^ p.hp ≤ 512 := by
  rcases hp.cases with h | h | h <;> rw [h.2.2] <;> decide
theorem PS.pow8 : 8 ≤ 2 ^ p.hp := by
  rcases hp.cases with h | h | h <;> rw [h.2.2] <;> decide
theorem PS.pow4 : 2 ^ p.hp % 4 = 0 := by
  rcases hp.cases with h | h | h <;> rw [h.2.2] <;> decide
theorem PS.sigLe : p.xmssSigLen ≤ 2400 := by
  rcases hp.cases with h | h | h <;> rw [Params.xmssSigLen, h.1, h.2.1, h.2.2] <;> decide
theorem PS.lnLe : p.len * p.n ≤ 2144 := by
  rcases hp.cases with h | h | h <;> rw [h.1, h.2.1] <;> decide
theorem PS.hpn : p.hp * p.n % 4 = 0 := by
  rcases hp.cases with h | h | h <;> rw [h.1, h.2.2] <;> decide

end PSFacts

theorem sigLen_eq (p : Params) : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen, Nat.add_mul]

/-! ## The entry state's values -/

section
variable (p : Params) (stack : Nat) (s₀ : State)

/-- The signature, argument 0. -/
abbrev sigA : Addr := (arg s₀ 0).setWidth 64

/-- `PK.seed`, `a16`, `SK.seed` and the message, as the entry state holds them. -/
def pkOf : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0)) p.n
def aOf : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0 + p.n)) 16
def skOf : List Byte := bytesAt s₀.mem (at' (scrA s₀) Layout.oSkSeed) p.n
def msgOf : List Byte := bytesAt s₀.mem (at' (scrA s₀) Layout.oMsg) p.n

/-- The regions the body changes: `changes`, the signature, and the stack
below the leaf's frame. -/
def W : List Region :=
  changes p (scrA s₀) ++ [⟨sigA s₀, p.xmssSigLen⟩, below (s₀.gpr .esp - 16) (stack - 16)]

end

/-- `Env` determines `PK.seed` and `a16`. -/
theorem env_unique {p : Params} {m : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a) :
    pk = bytesAt m (at' S (Layout.laneA 0)) p.n ∧ a = bytesAt m (at' S (Layout.laneA 0 + p.n)) 16 :=
  ⟨(h.seedA 0 (by decide)).symm, (h.adrsA 0 (by decide)).symm⟩

/-! ## Geometry of `scratch` -/

theorem eLA (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl
theorem eLB (k : Nat) : Layout.laneB k = 3808 + 2208 * k := rfl
theorem eN : Layout.oN = 12640 := rfl
theorem eRoots : Layout.oRoots = 29280 := rfl
theorem eDig : Layout.oDigits = 30368 := rfl
theorem eMsg : Layout.oMsg = 30496 := rfl
theorem eFidx : Layout.oFidx = 31328 := rfl
theorem eK : Layout.oKeccak = 31648 := rfl
theorem eT : Layout.oSigTmp = 32160 := rfl
theorem eSk : Layout.oSkSeed = 3168 := rfl
theorem eVar (f i : Nat) : Layout.oVar f i = 2400 + 128 * f + 8 * i := rfl
theorem eSlots : Layout.nodeSlots = 520 := rfl

/-- The bytes of `scratch` no function changes: the table, the keys, and
each lane's `PK.seed` and `a16` (`Layout.laneA k`, `Layout.laneB k`). -/
def Free (n o l : Nat) : Prop :=
  (1600 ≤ o ∧ o + l ≤ 2368) ∨ (3168 ≤ o ∧ o + l ≤ 3296) ∨
    (∃ k < 4, 3296 + 128 * k ≤ o ∧ o + l ≤ 3296 + 128 * k + n + 16) ∨
    (∃ k < 4, 3808 + 2208 * k ≤ o ∧ o + l ≤ 3808 + 2208 * k + n + 16)

theorem Free.le {n o l : Nat} (hn : n ≤ 32) (hf : Free n o l) : 1600 ≤ o ∧ o + l ≤ 12640 ∧ (o + l ≤ 2368 ∨ 3168 ≤ o) := by
  rcases hf with h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;> omega_arith

theorem changes_disj {p : Params} (hn : p.n ≤ 32) (S : Addr) {o l : Nat} (hf : Free p.n o l) :
    ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  obtain ⟨h₁, h₂, h₃⟩ := hf.le hn
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := Offset.disjoint S (d := o) (n := l) (e := 0) (k := 1600) (by omega_arith) (by omega_arith)
      (by omega_arith)
    rwa [show S + BitVec.ofNat 64 0 = S from BitVec.add_zero S] at h
  · exact Offset.disjoint S (by omega_arith) (by omega_arith) (by omega_arith)
  · exact Offset.disjoint S (by simp only [Layout.oVars]; omega_arith) (by omega_arith)
      (by simp only [Layout.oVars]; omega_arith)
  · exact Offset.disjoint S (by simp only [Layout.oFrame, Layout.oVars]; omega_arith) (by omega_arith)
      (by simp only [Layout.oFrame, Layout.oVars]; omega_arith)
  · rw [eLA]
    refine Offset.disjoint S ?_ (by omega_arith) (by simp only [Layout.strideA]; omega_arith)
    simp only [Layout.strideA]
    rcases hf with h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · omega_arith
    · omega_arith
    · rcases (show k ≤ k' ∨ k' + 1 ≤ k by omega_arith) with h' | h' <;> omega_arith
    · omega_arith
  · rw [eLB]
    refine Offset.disjoint S ?_ (by omega_arith) (by simp only [Layout.strideB]; omega_arith)
    simp only [Layout.strideB]
    rcases hf with h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · omega_arith
    · omega_arith
    · omega_arith
    · rcases (show k ≤ k' ∨ k' + 1 ≤ k by omega_arith) with h' | h' <;> omega_arith
  all_goals
    refine Offset.disjoint S ?_ (by omega_arith) ?_
    all_goals simp only [eDig, eN, eRoots, eMsg, eFidx, eK, eSlots]; omega_arith

/-- `changes` lies below `oSigTmp`. -/
theorem changes_low {p : Params} (hn : p.n ≤ 32) (S : Addr) :
    ∀ r ∈ changes p S, Region.Sub r ⟨S, Layout.oSigTmp⟩ := by
  intro r hr
  simp only [changes, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Region.sub_prefix (by rw [eT]; omega_arith)
  · exact Offset.sub_base S (by rw [eT]; omega_arith)
  · exact Offset.sub_base S (by rw [eT]; simp only [Layout.oVars]; omega_arith)
  · exact Offset.sub_base S (by rw [eT]; simp only [Layout.oFrame, Layout.oVars]; omega_arith)
  · exact Offset.sub_base S (by rw [eT, eLA]; simp only [Layout.strideA]; omega_arith)
  · exact Offset.sub_base S (by rw [eT, eLB]; simp only [Layout.strideB]; omega_arith)
  all_goals exact Offset.sub_base S (by simp only [eT, eDig, eN, eRoots, eMsg, eFidx, eK, eSlots]; omega_arith)

/-- A region of `scratch` below `oSigTmp` is apart from the signature. -/
theorem sig_scr {S sig : Addr} {X : Nat} (h : Region.Disjoint ⟨sig, X⟩ ⟨S, Layout.oSigTmp⟩) {o l : Nat}
    (hl : o + l ≤ Layout.oSigTmp) : Region.Disjoint ⟨at' S o, l⟩ ⟨sig, X⟩ :=
  (h.sub_right (Offset.sub_base S hl)).symm

/-- `Env` through a frame of `changes` and regions apart from `scratch`. -/
theorem env_keep {p : Params} (hn : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a : List Byte} {rs : List Region}
    (he : Env p m S pk a) (hf : Frame (changes p S ++ rs) m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨S, Layout.oSigTmp⟩ r) : Env p m' S pk a := by
  have hkeep : ∀ {o l : Nat}, Free p.n o l → bytesAt m' (at' S o) l = bytesAt m (at' S o) l := fun {o l} h => by
    obtain ⟨h₁, h₂, -⟩ := h.le hn
    refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_arith)
    rcases List.mem_append.mp hr with hr | hr
    · exact changes_disj hn S h r hr
    · exact (hd r hr).sub_left (Offset.sub_base S (by rw [eT]; omega_arith))
  refine ⟨(famOf p).tab_frame he.rc hf fun q h₁ h₂ r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact changes_disj hn S (o := q) (l := 1) (.inl ⟨h₁, by omega_arith⟩) r hr
    · exact (hd r hr).sub_left (Offset.sub_base S (by rw [eT]; omega_arith))
  · rw [← he.seedA k hk, eLA]; exact hkeep (.inr (.inr (.inl ⟨k, hk, by omega_arith, by omega_arith⟩)))
  · rw [← he.seedB k hk, eLB]; exact hkeep (.inr (.inr (.inr ⟨k, hk, by omega_arith, by omega_arith⟩)))
  · rw [← he.adrsA k hk, eLA]; exact hkeep (.inr (.inr (.inl ⟨k, hk, by omega_arith, by omega_arith⟩)))
  · rw [← he.adrsB k hk, eLB]; exact hkeep (.inr (.inr (.inr ⟨k, hk, by omega_arith, by omega_arith⟩)))

/-- A region of `scratch` at offset `o`, through the 32-bit pointer. -/
theorem addr_scr {S : BitVec 32} (hfit : S.toNat + 65536 ≤ 2 ^ 32) {o : Nat} (ho : o < 65536) :
    addr S o = at' (S.setWidth 64) o := addr_eq (by omega_arith)

theorem in_scr {S : Addr} {rs : List Region} (hw : (⟨S, 65536⟩ : Region) ∈ rs) {o l : Nat} (h : o + l ≤ 65536) :
    InRegions rs (at' S o) l := ⟨_, hw, Offset.contains_base S h (by omega_arith)⟩

theorem in_scr' {S : Addr} {rd wr : List Region} (hw : (⟨S, 65536⟩ : Region) ∈ wr) {o l : Nat}
    (h : o + l ≤ 65536) : InRegions (rd ++ wr) (at' S o) l :=
  ⟨_, List.mem_append_right _ hw, Offset.contains_base S h (by omega_arith)⟩

/-! ## The stack -/

/-- `E - 16 - k` is `E - (16 + k)`. -/
theorem sub16 (E : BitVec 32) (k : Nat) : E - 16 - BitVec.ofNat 32 k = E - BitVec.ofNat 32 (16 + k) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]; rfl

/-- `n` bytes at `E - a` within `m` bytes at `E - b`. -/
theorem bsub {E : BitVec 32} {a b n m : Nat} (ha : a ≤ b) (hb : b ≤ E.toNat) (h : b - a + n ≤ m) :
    Region.Sub ⟨(E - BitVec.ofNat 32 a).setWidth 64, n⟩ ⟨(E - BitVec.ofNat 32 b).setWidth 64, m⟩ := by
  rw [Taint.sub_setWidth (by omega_arith), Taint.sub_setWidth hb]
  exact Offset.sub_below _ ha h

/-- `n` bytes at `E - a` apart from `k` bytes at `E - b`. -/
theorem bdisj {E : BitVec 32} {a b n k : Nat} (ha : a ≤ E.toNat) (hb : b ≤ E.toNat)
    (h : a ≥ b + n ∨ b ≥ a + k) (hn : n ≤ 2 ^ 32) (hk : k ≤ 2 ^ 32) :
    Region.Disjoint ⟨(E - BitVec.ofNat 32 a).setWidth 64, n⟩ ⟨(E - BitVec.ofNat 32 b).setWidth 64, k⟩ := by
  rw [Taint.sub_setWidth ha, Taint.sub_setWidth hb]
  have hE := E.isLt
  have hs := Offset.sep_below (E.setWidth 64) (max a b) (a := a) (n := n) (b := b) (k := k) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
  exact fun x h₁ h₂ => hs x h₁ h₂

/-- The stack below `E - k` within the stack below `E`. -/
theorem below_in {E : BitVec 32} {k a b : Nat} (h : k + a ≤ b) (hb : b ≤ E.toNat) :
    Region.Sub (below (E - BitVec.ofNat 32 k) a) (below E b) := below_inner (by omega_arith) hb

/-! ## Single instructions on bytes -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movzx d, byte [b + o]` -/
theorem wp_movzx8 {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 1)
    (k : ∀ s', Upd s s' d ((s.mem (addr B o)).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setReg d _) (by simp [reduceExec, State.load8, ea_mk, hb, hin]) (k _ (Upd.setReg _ _ _))

/-- `mov byte [b + o], r` -/
theorem wp_store8 {b : Reg} {r : Reg8} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hout : InRegions s.wr (addr B o) 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store8 ⟨b, o⟩ r :: is)) s Q := by
  refine cons (s' := { s with mem := s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  simp [reduceExec, State.store8, ea_mk, hb, hout]

/-- `mov d, [b + o]`, as `wp_ldm` with the address given. -/
theorem wp_ldm' {d b : Reg} {B : BitVec 32} {o : Nat} {a : Addr} (hb : s.gpr b = B) (ha : addr B o = a)
    (hin : InRegions (s.rd ++ s.wr) a 4)
    (k : ∀ s', Upd s s' d (s.mem.readW a 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.mem ⟨b, o⟩) :: is)) s Q :=
  wp_ldm hb (by rw [ha]; exact hin) fun s' u => k s' (by rw [← ha]; exact u)

end

/-! ## A block as two pieces -/

theorem Piece.block_append {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop}
    {l₁ l₂ : List Instr} (h : Piece Pre Pub A B (.seq (.block l₁) (.block l₂))) :
    Piece Pre Pub A B (.block (l₁ ++ l₂)) where
  wp s₀ s h₀ ha := WP.block_append (WP.seq_iff.mp (h.wp s₀ s h₀ ha))
  ct s₀ s₀' h₀ h₀' hp := RelCT.block_append (h.ct s₀ s₀' h₀ h₀' hp)

/-- The entry state: `xmssContract`'s precondition, for a parameter set
the proof is for and a stack that has room for the calls. -/
structure Ent (p : Params) (stack : Nat) (s₀ : State) : Prop where
  R : Regions 2 stack s₀ [] ⟨sigA s₀, p.xmssSigLen⟩
  env : Env p s₀.mem (scrA s₀) (pkOf p s₀) (aOf p s₀)
  idx : (arg s₀ 1).toNat ≤ 2 ^ 30
  ps : PS p
  st : 36 ≤ stack

theorem Ent.of {p : Params} {stack : Nat} {s₀ : State} (hps : PS p) (hst : 36 ≤ stack)
    (h : (xmssContract p stack).pre s₀) : Ent p stack s₀ := by
  obtain ⟨hR, ⟨pk, a, he⟩, hi⟩ := h
  obtain ⟨e₁, e₂⟩ := env_unique he
  subst e₁ e₂
  exact ⟨hR, he, hi, hps, hst⟩

section
variable {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀)
include he

theorem Ent.fit : (s₀.gpr .ebx).toNat + 65536 ≤ 2 ^ 32 := he.R.scr_fit

theorem Ent.sigFit : (arg s₀ 0).toNat + p.xmssSigLen ≤ 2 ^ 32 := by
  have := he.R.out_fit; simp only [BitVec.toNat_setWidth] at this
  have h32 := (arg s₀ 0).isLt
  rwa [Nat.mod_eq_of_lt (by omega_arith)] at this

theorem Ent.sp : stack ≤ (s₀.gpr .esp).toNat := he.R.sp
theorem Ent.sp' : (s₀.gpr .esp).toNat + 12 ≤ 2 ^ 32 := he.R.sp'
theorem Ent.n32 : p.n ≤ 32 := he.ps.n32

/-- The stack below the entry's `esp` is apart from `scratch`. -/
theorem Ent.stkS {r : Region} (h : Region.Sub r (below (s₀.gpr .esp) stack)) :
    r.Disjoint ⟨scrA s₀, scratchLen⟩ := he.R.stk_scr.sub_left h

theorem Ent.stkO {r : Region} (h : Region.Sub r (below (s₀.gpr .esp) stack)) :
    r.Disjoint ⟨sigA s₀, p.xmssSigLen⟩ := he.R.stk_out.sub_left h

theorem Ent.stkA {r : Region} (h : Region.Sub r (below (s₀.gpr .esp) stack)) :
    r.Disjoint (argsR s₀ 2) := he.R.stk_args.sub_left h

/-- The leaf's frame is within the stack. -/
theorem Ent.frameSub : Region.Sub (frameR s₀) (below (s₀.gpr .esp) stack) :=
  below_sub (by have := he.st; omega_arith) he.sp

/-- The body's stack is within the stack. -/
theorem Ent.wstkSub : Region.Sub (below (s₀.gpr .esp - 16) (stack - 16)) (below (s₀.gpr .esp) stack) :=
  below_in (k := 16) (by have := he.st; omega_arith) he.sp

/-- Every region of `W` is apart from the arguments. -/
theorem Ent.wArgs : ∀ r ∈ W p stack s₀, (argsR s₀ 2).Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact he.R.args_scr.sub_right fun x hx =>
      Region.sub_prefix (base := scrA s₀) (by rw [eT]; decide) x (changes_low he.n32 _ r hr x hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact he.R.args_out
    · exact (he.stkA he.wstkSub).symm

end

/-! ## The body's states -/

/-- What every state of the body keeps. -/
structure Ctx (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  bx : s.gpr .ebx = s₀.gpr .ebx
  sp : s.gpr .esp = s₀.gpr .esp - 16
  rd : s.rd = s₀.rd
  wr : s.wr = frameR s₀ :: s₀.wr
  fr : Frame (W p stack s₀) (P0 s₀).mem s.mem

theorem Ctx.init {p : Params} {stack : Nat} (s₀ : State) : Ctx p stack s₀ (P0 s₀) :=
  ⟨pushed_gpr _ _ (by decide), Proof.MlKem.X86.P0_esp s₀, pushed_rd _ _, Proof.MlKem.X86.P0_wr s₀, Frame.refl _ _⟩

theorem Ctx.step {p : Params} {stack : Nat} {s₀ s s' : State} (hc : Ctx p stack s₀ s)
    (hb : s'.gpr .ebx = s.gpr .ebx) (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    {rs : List Region} (hf : Frame rs s.mem s'.mem) (hsub : ∀ r ∈ rs, ∃ R ∈ W p stack s₀, Region.Sub r R) :
    Ctx p stack s₀ s' :=
  ⟨by rw [hb, hc.bx], by rw [hs, hc.sp], by rw [hrd, hc.rd], by rw [hwr, hc.wr], hc.fr.trans (hf.sub hsub)⟩

section
variable {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ s)
include he hc

/-- What the body changes, from the entry state: `W` and the leaf's frame. -/
theorem Ctx.frame0 : Frame (changes p (scrA s₀) ++ [⟨sigA s₀, p.xmssSigLen⟩,
    below (s₀.gpr .esp - 16) (stack - 16), frameR s₀]) s₀.mem s.mem := by
  have hp := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; have := he.sp; have := he.st; omega_arith)
  rw [Proof.MlKem.X86.saveRegs_len] at hp
  refine (hp.mono fun r hr => ?_).trans (hc.fr.mono fun r hr => ?_)
  · simp only [List.mem_singleton] at hr; subst hr; simp
  · simp only [W, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

omit hc in
/-- The regions the body changes, other than `changes`, are apart from
`scratch` below `oSigTmp`. -/
theorem Ent.restS : ∀ r ∈ [⟨sigA s₀, p.xmssSigLen⟩, below (s₀.gpr .esp - 16) (stack - 16), frameR s₀],
    Region.Disjoint ⟨scrA s₀, Layout.oSigTmp⟩ r := by
  have hsub : Region.Sub ⟨scrA s₀, Layout.oSigTmp⟩ ⟨scrA s₀, scratchLen⟩ :=
    Region.sub_prefix (by rw [eT]; decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact he.R.out_scr.symm
  · exact (he.stkS he.wstkSub).symm.sub_left hsub
  · exact (he.stkS he.frameSub).symm.sub_left hsub

theorem Ctx.env : Env p s.mem (scrA s₀) (pkOf p s₀) (aOf p s₀) :=
  env_keep he.n32 he.env (hc.frame0 he) he.restS

/-- The bytes of `scratch` no function changes. -/
theorem Ctx.keep {o l : Nat} (hf : Free p.n o l) :
    bytesAt s.mem (at' (scrA s₀) o) l = bytesAt s₀.mem (at' (scrA s₀) o) l := by
  obtain ⟨h₁, h₂, -⟩ := hf.le he.n32
  refine Proof.MlKem.bytesAt_frame (hc.frame0 he) (fun r hr => ?_) (by omega_arith)
  rcases List.mem_append.mp hr with hr | hr
  · exact changes_disj he.n32 _ hf r hr
  · exact (he.restS r hr).symm.sub_right (Offset.sub_base _ (by rw [eT]; omega_arith)) |>.symm

theorem Ctx.sk : SkAt p s.mem (scrA s₀) (skOf p s₀) := by
  unfold SkAt skOf
  have := he.n32
  exact hc.keep he (.inr (.inl ⟨by rw [eSk], by rw [eSk]; omega_arith⟩))

/-- The arguments. -/
theorem Ctx.arg {i : Nat} (hi : i < 2) : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  refine (hc.frame0 he).readW (r := argsR s₀ 2)
    (Proof.MlKem.X86.arg_contains hi (by have := he.sp'; omega_arith)) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact he.wArgs r (List.mem_append_left _ hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact he.R.args_out
    · exact (he.stkA he.wstkSub).symm
    · exact (he.stkA he.frameSub).symm

end

/-- Argument `i`, as the body addresses it. -/
theorem addr_arg (s₀ : State) (i : Nat) : addr (s₀.gpr .esp - 16) (20 + 4 * i) = argAddr s₀ i := by
  rw [← Proof.MlKem.X86.P0_esp]; exact Proof.MlKem.X86.P0_argAddr s₀ i

theorem arg_in {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ s) {i : Nat}
    (hi : i < 2) : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := by
  refine ⟨argsR s₀ 2, List.mem_append_left _ ?_, Proof.MlKem.X86.arg_contains hi (by have := he.sp'; omega_arith)⟩
  rw [hc.rd, he.R.rd_eq]; exact List.mem_cons_self ..

/-! ## Calls -/

section Call
variable {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
  {rs : List Reg}
include he hc

omit he in
/-- The callee's stack pointer. -/
theorem callee_esp : (pushed rs v).callEntry.gpr .esp = s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * rs.length) := by
  rw [callEntry_esp', hc.sp, sub16]; congr 2; omega_arith

omit hc in
/-- A region of the stack below the body's, within the stack. -/
theorem stk_sub {a l : Nat} (h₁ : 16 ≤ a) (h₂ : a ≤ stack) (h₃ : l ≤ a) :
    Region.Sub ⟨(s₀.gpr .esp - BitVec.ofNat 32 a).setWidth 64, l⟩ (below (s₀.gpr .esp) stack) :=
  bsub h₂ he.sp (by omega_arith)

omit hc in
theorem sig_fit {d l : Nat} (hd : d + l ≤ p.xmssSigLen) : (sigA s₀ + BitVec.ofNat 64 d).toNat + l ≤ 2 ^ 32 := by
  have hf := he.sigFit
  have h32 := (arg s₀ 0).isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (arg s₀ 0).toNat)
    (by omega_arith), Nat.mod_eq_of_lt (a := d) (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

/-- The callee's regions, for `rs` pushed from `v` and a part of the signature
as its output. -/
theorem callee_regions {stk d l : Nat} (hst : 20 + 4 * rs.length + stk ≤ stack)
    (hd : d + l ≤ p.xmssSigLen) :
    Regions rs.length stk ((pushed rs v).callEntry.withRegions [below (s₀.gpr .esp - 16) (4 * rs.length)]
      [⟨scrA s₀, scratchLen⟩, ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩]) [] ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩ := by
  have cesp := callee_esp hc (rs := rs)
  have hsp := he.sp
  have hsub : Region.Sub ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩ ⟨sigA s₀, p.xmssSigLen⟩ := Offset.sub_base _ hd
  have eA : (below (s₀.gpr .esp - 16) (4 * rs.length) : Region) =
      ⟨(s₀.gpr .esp - BitVec.ofNat 32 (16 + 4 * rs.length)).setWidth 64, 4 * rs.length⟩ := by
    simp only [below]; rw [sub16]
  have sA : Region.Sub (below (s₀.gpr .esp - 16) (4 * rs.length)) (below (s₀.gpr .esp) stack) := by
    rw [eA]; exact stk_sub he (by omega_arith) (by omega_arith) (by omega_arith)
  have sR : Region.Sub ⟨(s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * rs.length)).setWidth 64, 4⟩
      (below (s₀.gpr .esp) stack) := stk_sub he (by omega_arith) (by omega_arith) (by omega_arith)
  have eB : below (s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * rs.length)) stk =
      ⟨(s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * rs.length + stk)).setWidth 64, stk⟩ := by
    simp only [below]; rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]
  have sB : Region.Sub (below (s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * rs.length)) stk)
      (below (s₀.gpr .esp) stack) := by
    rw [eB]; exact stk_sub he (by omega_arith) (by omega_arith) (by omega_arith)
  have hbx : (pushed rs v).callEntry.gpr .ebx = s₀.gpr .ebx := by rw [callEntry_gpr' _ _ (by decide), hc.bx]
  refine ⟨?_, ?_, ?_, ?_, ?_, sig_fit he hd, ?_, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  · show [below _ _] = [⟨argAddr _ 0, 4 * rs.length⟩]
    rw [argAddr_withRegions, callEntry_argAddr0, hc.sp]
  · show [_, _] = [(⟨((pushed rs v).callEntry.gpr .ebx).setWidth 64, scratchLen⟩ : Region), _]
    rw [hbx]
  · show stk ≤ ((pushed rs v).callEntry.gpr .esp).toNat
    rw [cesp, sub_toNat (by omega_arith)]; omega_arith
  · show ((pushed rs v).callEntry.gpr .esp).toNat + 4 + 4 * rs.length ≤ 2 ^ 32
    rw [cesp, sub_toNat (by omega_arith)]; have := he.sp'; omega_arith
  · show ((pushed rs v).callEntry.gpr .ebx).toNat + _ ≤ _
    rw [hbx]; exact he.R.scr_fit
  · show Region.Disjoint _ ⟨((pushed rs v).callEntry.gpr .ebx).setWidth 64, _⟩
    rw [hbx]; exact he.R.out_scr.sub_left hsub
  · show Region.Disjoint ⟨argAddr _ 0, _⟩ ⟨((pushed rs v).callEntry.gpr .ebx).setWidth 64, _⟩
    rw [argAddr_withRegions, callEntry_argAddr0, hc.sp, hbx]
    exact he.stkS sA
  · show Region.Disjoint ⟨argAddr _ 0, _⟩ _
    rw [argAddr_withRegions, callEntry_argAddr0, hc.sp]
    exact (he.stkO sA).sub_right hsub
  · show Region.Disjoint ⟨((pushed rs v).callEntry.gpr .esp).setWidth 64, 4⟩
      ⟨((pushed rs v).callEntry.gpr .ebx).setWidth 64, _⟩
    rw [cesp, hbx]; exact he.stkS sR
  · show Region.Disjoint ⟨((pushed rs v).callEntry.gpr .esp).setWidth 64, 4⟩ _
    rw [cesp]; exact (he.stkO sR).sub_right hsub
  · show Region.Disjoint (below ((pushed rs v).callEntry.gpr .esp) stk)
      ⟨((pushed rs v).callEntry.gpr .ebx).setWidth 64, _⟩
    rw [cesp, hbx]; exact he.stkS sB
  · show Region.Disjoint (below ((pushed rs v).callEntry.gpr .esp) stk) _
    rw [cesp]; exact (he.stkO sB).sub_right hsub
  · show Region.Disjoint (below ((pushed rs v).callEntry.gpr .esp) stk) ⟨argAddr _ 0, _⟩
    rw [argAddr_withRegions, callEntry_argAddr0, hc.sp, cesp, eB, sub16]
    exact bdisj (by omega_arith) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith)

/-- The callee's permissions are the caller's. -/
theorem callee_cov {d l : Nat} (hd : d + l ≤ p.xmssSigLen) :
    Covers ([below (s₀.gpr .esp - 16) (4 * rs.length)] ++ [⟨scrA s₀, scratchLen⟩, ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩])
        (v.rd ++ below (v.gpr .esp) (4 * rs.length) :: v.wr) ∧
      Covers [⟨scrA s₀, scratchLen⟩, ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩] (below (v.gpr .esp) (4 * rs.length) :: v.wr) := by
  have hw : Covers [⟨scrA s₀, scratchLen⟩, ⟨sigA s₀ + BitVec.ofNat 64 d, l⟩] (below (v.gpr .esp) (4 * rs.length) :: v.wr) :=
    Covers.of_sub fun r hr => by
      rw [hc.wr, he.R.wr_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨scrR s₀, by simp, 0, by simp, by simp⟩
      · exact ⟨⟨sigA s₀, p.xmssSigLen⟩, by simp, d, rfl, hd⟩
  refine ⟨fun a n ⟨r, hr, hc'⟩ => ?_, hw⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_singleton] at hr; subst hr
    refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
    rw [hc.sp]; exact hc'
  · obtain ⟨r', hr', hc''⟩ := hw a n ⟨r, hr, hc'⟩
    exact ⟨r', List.mem_append_right _ hr', hc''⟩

end Call

end VG.Proof.SlhDsa.X86.XmssT
