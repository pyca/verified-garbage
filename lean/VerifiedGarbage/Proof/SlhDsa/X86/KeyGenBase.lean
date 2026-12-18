module

-- separate module: the setting of key generation, which its prologue and its body both read, rebuilt only when it changes

public import VerifiedGarbage.Proof.MlKem.X86.Top
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.SlhDsa.X86.WotsMain
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), key generation: the setting

`keygen(seeds, sk, pk, scratch)` (`Impl.SlhDsa.X86.Shake.keyGen`, and
SHA2's `Impl.SlhDsa.X86.FnSha2.keyGenBody`) is a top-level function of
ML-KEM's setting (`Proof/MlKem/X86/Top.lean`): the layout `Y p` (`seeds`
read, `sk`, `pk` and `scratch` written, `kgStk p` bytes of stack: its frame
of 16 bytes, the frame of the call's two arguments, the return address and
`xmssTree`'s, 100 bytes for SHAKE and 108 for SHA2), which its contract implies (`pre_of`,
`pub_of`, `sat`). In its body `ebx` is `scratch`, and memory changes only
within the written arguments and the stack the call uses (`KC`). The blocks
of 32-bit code it is built of, within `scratch` (`copyS_ok`, `setFieldM_ok`)
and out of it (`out_ok`), and the facts of the layout the proofs use.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.KeyGen

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost satState)
open VG.Proof.MlKem.X86.Top (Lay TPre TPub E1 argR gR cR)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout copyWords setField setFieldR setFieldM at_)

/-! ## The parameter sets -/

/-- The SHAKE parameter sets with an implementation on x86. -/
def Sets (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s

/-- What the proofs use of a parameter set. -/
structure Ok (p : Params) : Prop where
  n4 : 4 * (p.n / 4) = p.n
  n32 : p.n ≤ 32
  n16 : 16 ≤ p.n
  d : 1 ≤ p.d ∧ p.d ≤ 22
  sig : p.xmssSigLen ≤ 2432

theorem Ok.of {p : Params} (hp : Sets p) : Ok p := by
  rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- SLH-DSA-SHA2-128s, whose key generation is SHAKE-128s's but for the
hash value after `PK.seed`'s block (`KeyGenSha2.lean`). -/
theorem Ok.sha2 : Ok sha2_128s := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- `Ok` of the SHAKE parameter sets and SLH-DSA-SHA2-128s. -/
theorem Ok.ofK {p : Params} (hp : Sets p ∨ p = sha2_128s) : Ok p := by
  rcases hp with hp | rfl
  · exact Ok.of hp
  · exact Ok.sha2

theorem Sets.fam {p : Params} (hp : Sets p) : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl

/-! ## The contract -/

/-- The bytes of stack below the stack pointer key generation uses: 128
for SHAKE, and 136 for SHA2, whose `thash4` takes 8 bytes more. -/
def kgStk (p : Params) : Nat :=
  match p.family with
  | .shake => 128
  | .sha2 => 136

theorem kgStk_ge (p : Params) : 128 ≤ kgStk p := by unfold kgStk; split <;> decide
theorem kgStk_le (p : Params) : kgStk p ≤ 136 := by unfold kgStk; split <;> decide
theorem kgStk_shake {p : Params} (h : p.family = .shake) : kgStk p = 128 := by simp only [kgStk, h]
theorem kgStk_sha2 {p : Params} (h : p.family = .sha2) : kgStk p = 136 := by simp only [kgStk, h]

/-- `seeds` (read), `sk`, `pk` and `scratch` (written); `kgStk p` bytes of stack. -/
def Y (p : Params) : Lay :=
  ⟨[(3 * p.n, false), (p.skLen, true), (p.pkLen, true), (scratchLen, true)], 3, kgStk p⟩

/-- Nothing beyond the arguments is public that the proofs need. -/
def lk (_ : State) : List Byte := []

theorem Y_n (p : Params) : (Y p).n = 4 := rfl
theorem Y_stk (p : Params) : (Y p).stk = kgStk p := rfl
theorem lt_n {p : Params} {i : Nat} (h : i < 4) : i < (Y p).n := by rw [Y_n]; exact h

/-- What the body may change. -/
abbrev WK (p : Params) (s₀ : State) : List Region := VG.Proof.MlKem.X86.Top.W (Y p) s₀

/-- An access within a writable region may also read. -/
theorem inRW {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) : InRegions (rd ++ wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem pre_of {p : Params} {s₀ : State} (h : (keyGenContract p X86.abi (kgStk p)).pre s₀) : TPre (Y p) s₀ := by
  obtain ⟨k, hk⟩ : ∃ k, kgStk p = k + 1 := ⟨kgStk p - 1, by have := kgStk_ge p; omega⟩
  rw [hk] at h
  sig_pre [keyGenContract, keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  sig_split h
  rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  have hs : (⟨(E0 s₀).setWidth 64 - BitVec.ofNat 64 (k + 1), k + 1⟩ : Region) = below (E0 s₀) (k + 1) := by
    simp only [below]; rw [Taint.sub_setWidth h1]
  rw [hs] at h20 h21 h22 h23 h24
  have e8 : scratchWords * 8 = scratchLen := rfl
  rw [e8] at h4 h7 h10 h12 h14 h18 h23 h
  have c4 : ∀ i, i < (Y p).n → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by
    rw [Y_n] at hi; omega
  have eS : (Y p).stk = k + 1 := by rw [Y_stk, hk]
  refine ⟨by rw [eS]; exact h1, by rw [Y_stk]; have := kgStk_ge p; omega, by rw [Y_n]; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by rw [eS]; exact h24, ?_, by rw [Y_n]; show (3 : Nat) < 4; decide⟩
  · intro i hi hw
    rcases c4 i hi with rfl | rfl | rfl | rfl
    · rw [h3]; exact List.mem_singleton_self _
    all_goals simp [Y, Lay.awr] at hw
  · intro i hi hw
    rw [h4]
    rcases c4 i hi with rfl | rfl | rfl | rfl
    · simp [Y, Lay.awr] at hw
    all_goals simp [argR, Lay.alen, Y]
  · rw [h4]; simp [gR, Lay.n, Y]
  · intro i hi j hj hne _
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> rcases c4 j hj with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | skip
    all_goals simp only [argR, Lay.alen, Y, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h5, h6, h7, h5.symm, h9, h10, h6.symm, h9.symm, h12, h7.symm, h10.symm, h12.symm]
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [argR, gR, Lay.n, Lay.alen, Y, List.getD_cons_zero,
      List.getD_cons_succ, List.length_cons, List.length_nil]
    · exact h8.symm
    · exact h11.symm
    · exact h13.symm
    · exact h14.symm
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [argR, Lay.alen, Y, List.getD_cons_zero, List.getD_cons_succ]
    · exact h15
    · exact h16
    · exact h17
    · exact h18
  · intro i hi
    rw [eS]
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [argR, Lay.alen, Y, List.getD_cons_zero, List.getD_cons_succ]
    · exact h20
    · exact h21
    · exact h22
    · exact h23
  · intro i hi
    rcases c4 i hi with rfl | rfl | rfl | rfl <;> simp only [Lay.alen, Y, List.getD_cons_zero, List.getD_cons_succ]
    · exact h25
    · exact h26
    · exact h27
    · exact h

theorem pub_of {p : Params} {k : Nat} {s₀ s₀' : State} (h : (keyGenContract p X86.abi k).pub s₀ s₀') :
    TPub (Y p) lk s₀ s₀' := by
  sig_pub [keyGenContract, keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, -, e₃, e₄, e₅, e₆⟩ := h
  refine ⟨e₁, fun i hi => ?_, rfl⟩
  rw [Y_n] at hi
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  exacts [e₃, e₄, e₅, e₆]

/-- Memory with the arguments `0`, `0x100`, `0x1000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5009 then 1 else if a = 0x500d then 0x10 else if a = 0x5012 then 1 else 0

/-- A state satisfying the precondition. -/
def kgSat (p : Params) : State :=
  satState satMem [⟨0, 3 * p.n⟩] [⟨0x100, p.skLen⟩, ⟨0x1000, p.pkLen⟩, ⟨0x10000, scratchWords * 8⟩, ⟨0x5004, 16⟩]

theorem sat {p : Params} (hp : Sets p ∨ p = sha2_128s) : ∃ s, (keyGenContract p X86.abi (kgStk p)).pre s := by
  refine ⟨kgSat p, ?_⟩
  rcases hp with (rfl | rfl | rfl) | rfl <;>
    sig_sat_check [keyGenContract, keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, kgSat, satState, satMem]

/-! ## Addresses -/

section
variable (s₀ : State)
/-- `scratch`, `seeds`, `sk` and `pk`, as addresses. -/
abbrev SA : Addr := (arg s₀ 3).setWidth 64
abbrev XA : Addr := (arg s₀ 0).setWidth 64
abbrev SKA : Addr := (arg s₀ 1).setWidth 64
abbrev PKA : Addr := (arg s₀ 2).setWidth 64
end

/-- `S + o`, as the model computes `[S + o]` within `scratch`. -/
theorem addr_scr {S : BitVec 32} (fit : S.toNat + scratchLen ≤ 2 ^ 32) {o : Nat} (ho : o < scratchLen) :
    addr S o = at' (S.setWidth 64) o :=
  Proof.MlKem.X86.ea_off (by simp only [scratchLen] at fit ho; omega)

/-- A part of `scratch` is in `rs` if `scratch` is. -/
theorem in_scr {S : Addr} {rs : List Region} (hw : (⟨S, scratchLen⟩ : Region) ∈ rs) {o l : Nat}
    (h : o + l ≤ scratchLen) : InRegions rs (at' S o) l :=
  ⟨_, hw, Offset.contains_base _ h (by simp only [scratchLen] at h; omega)⟩

/-- Parts of `scratch` at offsets `[d, d + a)` and `[e, e + b)` apart. -/
theorem disj_scr (S : Addr) {d a e b : Nat} (h : d + a ≤ e ∨ e + b ≤ d) (hd : d + a ≤ scratchLen)
    (he : e + b ≤ scratchLen) : Region.Disjoint ⟨at' S d, a⟩ ⟨at' S e, b⟩ :=
  Offset.disjoint _ h (by simp only [scratchLen] at hd; omega) (by simp only [scratchLen] at he; omega)

theorem sub_scr (S : Addr) {o l : Nat} (h : o + l ≤ scratchLen) : Region.Sub ⟨at' S o, l⟩ ⟨S, scratchLen⟩ :=
  Offset.sub_base _ h

/-- `bytesAt` at two addresses of memories that agree there, byte for byte. -/
theorem bytesAt_eq_of {m m' : Mem} {a b : Addr} {L : Nat}
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i)) : bytesAt m a L = bytesAt m' b L := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem bytesAt_split (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  rw [Proof.MlKem.bytesAt_add, Offset.add_add]

/-! ## What holds throughout the body -/

/-- In the body: `esp` and the permissions as the leaf's push left them,
`scratch` in `ebx`, and memory changed only within the written arguments
and the stack the call uses. -/
structure KC (p : Params) (s₀ s : State) : Prop where
  esp : s.gpr .esp = E1 s₀
  rd : s.rd = (P0 s₀).rd
  wr : s.wr = (P0 s₀).wr
  ebx : s.gpr .ebx = arg s₀ 3
  frame : Frame (WK p s₀) (P0 s₀).mem s.mem

namespace KC
variable {p : Params} {s₀ s : State}

theorem same {s' : State} (h : KC p s₀ s) (e₁ : s'.gpr .esp = s.gpr .esp) (e₂ : s'.gpr .ebx = s.gpr .ebx)
    (e₃ : s'.rd = s.rd) (e₄ : s'.wr = s.wr) {rs : List Region} (fr : Frame rs s.mem s'.mem)
    (hs : ∀ r ∈ rs, ∃ r' ∈ WK p s₀, Region.Sub r r') : KC p s₀ s' :=
  ⟨by rw [e₁, h.esp], by rw [e₃, h.rd], by rw [e₄, h.wr], by rw [e₂, h.ebx], h.frame.trans (fr.sub hs)⟩

theorem leafEnd (h : KC p s₀ s) : LeafEnd s₀ (WK p s₀) s := ⟨h.frame, h.esp, h.rd, h.wr⟩

end KC

section TPreFacts
variable {p : Params} {s₀ : State} (hp : TPre (Y p) s₀)
include hp

theorem sfit : (arg s₀ 3).toNat + scratchLen ≤ 2 ^ 32 := hp.fit 3 (lt_n (by decide))
theorem xfit : (arg s₀ 0).toNat + 3 * p.n ≤ 2 ^ 32 := hp.fit 0 (lt_n (by decide))
theorem skfit : (arg s₀ 1).toNat + 4 * p.n ≤ 2 ^ 32 := hp.fit 1 (lt_n (by decide))
theorem pkfit : (arg s₀ 2).toNat + 2 * p.n ≤ 2 ^ 32 := hp.fit 2 (lt_n (by decide))

/-- `scratch` is writable in the body. -/
theorem scrW {s : State} (hw : s.wr = (P0 s₀).wr) : (⟨SA s₀, scratchLen⟩ : Region) ∈ s.wr := by
  rw [hw, Proof.MlKem.X86.P0_wr]; exact List.mem_cons_of_mem _ (hp.wr 3 (lt_n (by decide)) rfl)

theorem skW {s : State} (hw : s.wr = (P0 s₀).wr) : (⟨SKA s₀, 4 * p.n⟩ : Region) ∈ s.wr := by
  rw [hw, Proof.MlKem.X86.P0_wr]; exact List.mem_cons_of_mem _ (hp.wr 1 (lt_n (by decide)) rfl)

theorem pkW {s : State} (hw : s.wr = (P0 s₀).wr) : (⟨PKA s₀, 2 * p.n⟩ : Region) ∈ s.wr := by
  rw [hw, Proof.MlKem.X86.P0_wr]; exact List.mem_cons_of_mem _ (hp.wr 2 (lt_n (by decide)) rfl)

theorem xR {s : State} (hr : s.rd = (P0 s₀).rd) : (⟨XA s₀, 3 * p.n⟩ : Region) ∈ s.rd := by
  rw [hr, pushed_rd]; exact hp.rd 0 (lt_n (by decide)) rfl

omit hp in
theorem scrInW : (⟨SA s₀, scratchLen⟩ : Region) ∈ WK p s₀ := VG.Proof.MlKem.X86.Top.TPre.argW (Y := Y p) (i := 3) (lt_n (by decide)) rfl
omit hp in
theorem skInW : (⟨SKA s₀, 4 * p.n⟩ : Region) ∈ WK p s₀ := VG.Proof.MlKem.X86.Top.TPre.argW (Y := Y p) (i := 1) (lt_n (by decide)) rfl
omit hp in
theorem pkInW : (⟨PKA s₀, 2 * p.n⟩ : Region) ∈ WK p s₀ := VG.Proof.MlKem.X86.Top.TPre.argW (Y := Y p) (i := 2) (lt_n (by decide)) rfl

theorem x_scr : Region.Disjoint ⟨XA s₀, 3 * p.n⟩ ⟨SA s₀, scratchLen⟩ := hp.disj 0 (lt_n (by decide)) 3 (lt_n (by decide)) (by decide) rfl
theorem sk_scr : Region.Disjoint ⟨SKA s₀, 4 * p.n⟩ ⟨SA s₀, scratchLen⟩ :=
  hp.disj 1 (lt_n (by decide)) 3 (lt_n (by decide)) (by decide) rfl
theorem pk_scr : Region.Disjoint ⟨PKA s₀, 2 * p.n⟩ ⟨SA s₀, scratchLen⟩ :=
  hp.disj 2 (lt_n (by decide)) 3 (lt_n (by decide)) (by decide) rfl
theorem sk_pk : Region.Disjoint ⟨SKA s₀, 4 * p.n⟩ ⟨PKA s₀, 2 * p.n⟩ :=
  hp.disj 1 (lt_n (by decide)) 2 (lt_n (by decide)) (by decide) rfl

/-- The seeds are apart from everything the body changes. -/
theorem xW : ∀ r ∈ WK p s₀, Region.Disjoint ⟨XA s₀, 3 * p.n⟩ r := hp.roW (i := 0) (lt_n (by decide)) rfl

/-- The seeds as the body reads them. -/
theorem seeds {s : State} (h : KC p s₀ s) {o l : Nat} (hl : o + l ≤ 3 * p.n) :
    bytesAt s.mem (XA s₀ + BitVec.ofNat 64 o) l = bytesAt s₀.mem (XA s₀ + BitVec.ofNat 64 o) l := by
  have hf := pushed_frame (rs := VG.Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; exact VG.Proof.MlKem.X86.Top.TPre.E0_big hp)
  rw [Proof.MlKem.X86.saveRegs_len] at hf
  have hx := xfit hp
  have hsub : Region.Sub ⟨XA s₀ + BitVec.ofNat 64 o, l⟩ ⟨XA s₀, 3 * p.n⟩ := Offset.sub_base _ hl
  rw [Proof.MlKem.bytesAt_frame h.frame (fun r hr => (xW hp r hr).sub_left hsub) (by omega),
    Proof.MlKem.bytesAt_frame hf (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact (((hp.stk_a 0 (lt_n (by decide))).sub_left (VG.Proof.MlKem.X86.Top.TPre.frame_sub hp)).symm).sub_left hsub) (by omega)]

end TPreFacts

/-! ## Blocks within `scratch` -/

/-- After a copy within `scratch` at `S`, from `d₁` to `d₂`. -/
structure CopyS (s t : State) (S : Addr) (d₁ d₂ len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  bytes : bytesAt t.mem (at' S d₂) len = bytesAt s.mem (at' S d₁) len
  frame : Frame [⟨at' S d₂, len⟩] s.mem t.mem

/-- `copyWords .ebx d₂ .ebx d₁ w` within `scratch`. -/
theorem copyS_ok {s : State} {S : BitVec 32} (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S)
    (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr) {d₁ d₂ w : Nat} (h₁ : d₁ + 4 * w ≤ scratchLen)
    (h₂ : d₂ + 4 * w ≤ scratchLen) (hd : d₁ + 4 * w ≤ d₂ ∨ d₂ + 4 * w ≤ d₁) :
    WP isa (.block (copyWords .ebx d₂ .ebx d₁ w)) s fun t => CopyS s t (S.setWidth 64) d₁ d₂ (4 * w) := by
  have hl : scratchLen = 65536 := rfl
  refine (Wots4.copyWords_ok (s := s) (t := .ebx) (src := .ebx) (D := at' (S.setWidth 64) d₂)
    (A := at' (S.setWidth 64) d₁) (by decide) (by decide) hb hb
    (fun j hj => by rw [addr_scr fit (by omega), Offset.add_add])
    (fun j hj => by rw [addr_scr fit (by omega), Offset.add_add])
    (fun j hj => by rw [Offset.add_add]; exact in_scr hw (by omega))
    (fun j hj => by rw [Offset.add_add]; exact inRW (in_scr hw (by omega)))
    (disj_scr _ (by omega) h₂ h₁) (by omega)).mono fun t c => ⟨c.gpr, c.rd, c.wr, ?_, c.frame⟩
  exact bytesAt_eq_of fun i hi => c.bytes i hi

/-- `setFieldM b d s e`: the field at `b + d` set to the word at `[s + e]`. -/
theorem setFieldM_ok {is : List Instr} {s : State} {Q : State → Prop} {b sr : Reg} (hb : b ≠ .eax) {B Sr : BitVec 32}
    (hB : s.gpr b = B) (hS : s.gpr sr = Sr) {d e : Nat} (hin : InRegions s.wr (addr B d) 4)
    (hsrc : InRegions (s.rd ++ s.wr) (addr Sr e) 4)
    (k : ∀ s', Wots4.FieldPost s s' (addr B d) (s.mem.readW (addr Sr e) 32).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (setFieldM b d sr e ++ is)) s Q := by
  simp only [setFieldM, at_, List.cons_append, List.nil_append]
  refine wp_ldm hS hsrc fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := B) (by rw [u₂.other _ hb, u₁.other _ hb, hB]) (by rw [u₂.wr, u₁.wr]; exact hin)
    fun s₃ u₃ => k s₃ ?_
  have hx : s₂.gpr .eax = bswap (BitVec.ofNat 32 (s.mem.readW (addr Sr e) 32).toNat) := by
    rw [u₂.gpr, u₁.gpr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
    by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, hx, u₂.mem, u₁.mem, Wots4.bytesAt_writeW32, Wots4.bswap_bytes _ (BitVec.isLt _)]
  · rw [u₃.mem, u₂.mem, u₁.mem]; exact Wots4.frame_writeW32 _ _ _

/-- The blocks of a `flatMap` over `range K`, one invariant at each. -/
theorem wp_flatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (wp_flatMap K h0 fun j hj => hs j (by omega)) fun t ht =>
      hs K (by omega) t ht)

/-! ## Copies out of `scratch` -/

/-- After `c` of `K` copies of `n` bytes from `scratch + o + 32 c` to `D + n c`. -/
def OutI (n : Nat) (s : State) (S D : Addr) (o K c : Nat) (t : State) : Prop :=
  (∀ g, g ≠ .eax → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ c' < c, bytesAt t.mem (D + BitVec.ofNat 64 (n * c')) n = bytesAt s.mem (at' S (o + 32 * c')) n) ∧
    Frame [⟨D, K * n⟩] s.mem t.mem

theorem out_ok {n : Nat} (hn : n ≤ 32) (h4 : 4 * (n / 4) = n) {s : State} {S D : BitVec 32} {r : Reg}
    (hr : r ≠ .eax) {o K : Nat} (hK : K ≤ 4) (ho : o + 32 * K ≤ scratchLen)
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S) (hd : s.gpr r = D)
    (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr) (hwD : (⟨D.setWidth 64, K * n⟩ : Region) ∈ s.wr)
    (hDf : D.toNat + K * n ≤ 2 ^ 32) (hdis : Region.Disjoint ⟨D.setWidth 64, K * n⟩ ⟨S.setWidth 64, scratchLen⟩) :
    WP isa (.block ((List.range K).flatMap fun c => copyWords r (n * c) .ebx (o + 32 * c) (n / 4))) s
      (OutI n s (S.setWidth 64) (D.setWidth 64) o K K) := by
  have hl : scratchLen = 65536 := rfl
  refine wp_flatMap (P := OutI n s (S.setWidth 64) (D.setWidth 64) o K) K
    ⟨fun _ _ => rfl, rfl, rfl, fun _ h => absurd h (by omega), Frame.refl _ _⟩
    fun c hc t ⟨hg, rd, w, kc, f⟩ => ?_
  have hbt : t.gpr .ebx = S := by rw [hg _ (by decide), hb]
  have hdt : t.gpr r = D := by rw [hg _ hr, hd]
  have hnc : n * c + n ≤ n * K := by
    have := Nat.mul_le_mul_left n (show c + 1 ≤ K by omega); rwa [Nat.mul_succ] at this
  have hnK : n * K = K * n := Nat.mul_comm n K
  have hD : ∀ {o' l : Nat}, o' + l ≤ K * n →
      Region.Disjoint ⟨D.setWidth 64 + BitVec.ofNat 64 o', l⟩ ⟨S.setWidth 64, scratchLen⟩ :=
    fun {o' l} h => hdis.sub_left (Offset.sub_base _ h)
  refine WP.mono (Wots4.copyWords_ok (s := t) (t := r) (src := .ebx) hr (by decide) hdt hbt
    (d₂ := n * c) (d₁ := o + 32 * c) (w := n / 4) (D := D.setWidth 64 + BitVec.ofNat 64 (n * c))
    (A := at' (S.setWidth 64) (o + 32 * c))
    (fun j hj => by rw [addr, Proof.MlKem.X86.ea_off (by omega), Offset.add_add])
    (fun j hj => by rw [addr_scr fit (by omega), Offset.add_add])
    (fun j hj => by
      rw [w, Offset.add_add]
      exact ⟨_, hwD, Offset.contains_base _ (by omega) (by omega)⟩)
    (fun j hj => by rw [rd, w, Offset.add_add]; exact inRW (in_scr hw (by omega)))
    (by
      rw [h4]
      exact (hD (o' := n * c) (l := n) (by omega)).sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun u cp => ?_
  rw [h4] at cp
  have hcs : bytesAt u.mem (D.setWidth 64 + BitVec.ofNat 64 (n * c)) n = bytesAt s.mem (at' (S.setWidth 64) (o + 32 * c)) n := by
    rw [bytesAt_eq_of (m' := t.mem) (b := at' (S.setWidth 64) (o + 32 * c)) fun q hq => cp.bytes q hq]
    exact Proof.MlKem.bytesAt_frame f (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hdis.sub_right (Offset.sub_base _ (by omega))).symm) (by omega)
  refine ⟨fun g h => by rw [cp.gpr _ h, hg _ h], by rw [cp.rd, rd], by rw [cp.wr, w], fun c' hc' => ?_, ?_⟩
  · by_cases e : c' = c
    · subst e; exact hcs
    · have : n * c' + n ≤ n * K := by
        have := Nat.mul_le_mul_left n (show c' + 1 ≤ K by omega); rwa [Nat.mul_succ] at this
      rw [Proof.MlKem.bytesAt_frame cp.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (by
          rcases Nat.lt_or_gt_of_ne e with h | h
          · have := Nat.mul_le_mul_left n (show c' + 1 ≤ c by omega); left; rw [Nat.mul_succ] at this; omega
          · have := Nat.mul_le_mul_left n (show c + 1 ≤ c' by omega); right; rw [Nat.mul_succ] at this; omega)
          (by omega) (by omega)) (by omega)]
      exact kc c' (by omega)
  · exact f.trans (cp.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)

/-! ## Bytes -/

/-- String `z` of the `c` strings of `n` bytes at `a`. -/
theorem chunk_bytesAt (m : Mem) (a : Addr) {n z c : Nat} (hz : z < c) :
    chunk (bytesAt m a (c * n)) n z = bytesAt m (a + BitVec.ofNat 64 (n * z)) n := by
  have hle : n * z + n ≤ c * n := by
    have := Nat.mul_le_mul_left n (show z + 1 ≤ c by omega); rw [Nat.mul_succ, Nat.mul_comm n c] at this
    exact this
  rw [chunk, Proof.MlKem.bytesAt_slice _ _ hle]

theorem bytesAt_four (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (4 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n ++
      bytesAt m (a + BitVec.ofNat 64 (n * 2)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 3)) n := by
  rw [show 4 * n = n + (n + (n + n)) by omega, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add]
  simp only [Offset.add_add, List.append_assoc, Nat.mul_zero, Nat.mul_one, BitVec.add_zero]
  rw [show n + n = n * 2 by omega, show n * 2 + n = n * 3 by omega]

theorem bytesAt_two (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (2 * n) = bytesAt m (a + BitVec.ofNat 64 (n * 0)) n ++ bytesAt m (a + BitVec.ofNat 64 (n * 1)) n := by
  rw [show 2 * n = n + n by omega, Proof.MlKem.bytesAt_add]
  simp only [Nat.mul_zero, Nat.mul_one, BitVec.add_zero]

/-- The root of the top layer's tree, at the address the code sets. -/
theorem root_adrs (p : Params) (skSeed pkSeed : List Byte) :
    xmssNode p skSeed 0 p.hp pkSeed (Proof.SlhDsa.treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0)) =
      xmssNode p skSeed 0 p.hp pkSeed (setLayerAddress adrsZero (p.d - 1)) := by
  refine Proof.SlhDsa.xmssNode_congr (p := p) skSeed pkSeed ?_ ?_ ?_ p.hp 0
  · simp [Proof.SlhDsa.treeAdrs, Proof.SlhDsa.layerTree, toByte]
  · simp [setLayerAddress, setBytes, adrsZero, toByte]
  · simp [Proof.SlhDsa.treeAdrs, Proof.SlhDsa.layerTree, setLayerAddress, setBytes, adrsZero, toByte_zero,
      toByte_length]

end VG.Proof.SlhDsa.X86.KeyGen
