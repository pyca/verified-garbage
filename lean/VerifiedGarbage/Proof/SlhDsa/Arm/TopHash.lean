module

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopLanes
public import VerifiedGarbage.Proof.MlKem.Arm.Keccak
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.SlhDsa.Arm.TopTaint
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop

/-!
# SLH-DSA (SHAKE) on ARMv7: `H_msg` and `PRF_msg`

`Impl.SlhDsa.Arm.Shake.hashM' p xs dst len` (`Impl/SlhDsa/Arm/Shake.lean`) zeroes the Keccak
state at `oStream`, absorbs the strings `xs` of `n` bytes each, then
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its header at `oHdr`, `ctx` and its length in
`r7` and `r8`, `M` and its length in `r5` and `r6`), pads and squeezes `len`
bytes to `dst` (`hashM_ok`): `SHAKE256(x₁ ‖ … ‖ M′, len)`. Each sponge
function is called as ML-KEM calls it (`Proof/MlKem/Arm/Keccak.lean`), after
the moves of its arguments (`absArgs_ok`, `padArgs_ok`, `sqzArgs_ok`), which
access no memory. The hash changes only the Keccak state and its working
space, `dst` and the 8 bytes below the stack pointer, and registers that are
not callee-saved (or `lr`). In two runs whose pointers and lengths agree, it
leaks the same (`hashM_ct`). As AArch64's (`Proof/SlhDsa/AArch64/TopHash.lean`);
signing and verification share it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Hash

open VG VG.Arm VG.Arm.Steps
open VG.Spec.Sha3 (bytesAt Repr stateAt absorb pad squeezeFrom rates)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg)
open VG.Proof.SlhDsa.Arm (at')
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.MlKem.Arm (Kept below regA AbsorbArgs PadArgs SqueezeArgs)

/-! ## Arguments -/

/-- The value an argument gives its register, in `s`. -/
def argVal (s : State) : Arg → BitVec 32
  | .reg r => s.gpr r
  | .scr o => s.gpr .r4 + BitVec.ofNat 32 o
  | .imm v => BitVec.ofNat 32 v
  | .ret => s.gpr .r0
  | .regImm r v => s.gpr r + BitVec.ofNat 32 v
  | .sum a b v => s.gpr a + s.gpr b + BitVec.ofNat 32 v

/-- The registers the moves of a sponge function's arguments write. -/
abbrev callRegs : List Reg := [.r0, .r1, .r2, .r3, .r12, .lr]

/-- An argument moved after others: one that reads no register they write. -/
def ArgOk : Arg → Prop
  | .reg r => r ∉ callRegs
  | .scr _ => True
  | .imm _ => True
  | _ => False

/-- An argument moved first: any but the sums. -/
def ArgMov : Arg → Prop
  | .regImm .. | .sum .. => False
  | _ => True

theorem ArgOk.mov {a : Arg} (h : ArgOk a) : ArgMov a := by
  cases a <;> first | trivial | exact h.elim

/-- `s'` differs from `s` in the registers `rs` alone. -/
structure Only (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  keep : Keep s s'
  mem : s'.mem = s.mem

theorem Only.refl (rs : List Reg) (s : State) : Only rs s s := ⟨fun _ _ => rfl, Keep.refl s, rfl⟩

theorem Only.trans {rs : List Reg} {s t u : State} (h₁ : Only rs s t) (h₂ : Only rs t u) : Only rs s u :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₁.keep.trans h₂.keep, h₂.mem.trans h₁.mem⟩

theorem Only.mono {rs rs' : List Reg} {s t : State} (h : Only rs s t) (hs : ∀ r ∈ rs, r ∈ rs') : Only rs' s t :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.keep, h.mem⟩

theorem Only.of_upd {rs : List Reg} {s t : State} {d : Reg} {v : BitVec 32} (u : Upd s t d v) (hd : d ∈ rs) :
    Only rs s t :=
  ⟨fun r hr => u.other r fun e => hr (e ▸ hd), upd_keep u, u.mem⟩

/-- What changes registers alone keeps of the callee-saved registers and the regions. -/
theorem Only.kept {rs : List Reg} {s t : State} (h : Only rs s t) (hr : ∀ r ∈ rs, r ∈ callRegs)
    (ws : List Region) : Kept ws s t :=
  ⟨fun r hp hl => h.gpr r fun hm => by
      have := hr r hm
      simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hl | revert hp; decide,
    h.keep.sp, h.keep.rd, h.keep.wr, by rw [h.mem]; exact Frame.refl _ _⟩

theorem kept_trans {rs : List Region} {s₁ s₂ s₃ : State} (h₁ : Kept rs s₁ s₂) (h₂ : Kept rs s₂ s₃) :
    Kept rs s₁ s₃ :=
  ⟨fun r hr h => by rw [h₂.cs r hr h, h₁.cs r hr h], by rw [h₂.sp, h₁.sp], by rw [h₂.rd, h₁.rd],
    by rw [h₂.wr, h₁.wr], h₁.frame.trans h₂.frame⟩

theorem kept_mono {rs rs' : List Region} {s s' : State} (h : Kept rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    Kept rs' s s' :=
  ⟨h.cs, h.sp, h.rd, h.wr, h.frame.mono hs⟩

theorem below_eq {s t : State} (h : t.sp = s.sp) (n : Nat) : below t n = below s n := by
  simp only [MlKem.Arm.below, h]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The move of an argument into `d`. -/
theorem argMov_ok {d : Reg} (hd : d ≠ .r4) {a : Arg} (ha : ArgMov a)
    (k : ∀ s', Upd s s' d (argVal s a) → WP isa (.block is) s' Q) :
    WP isa (.block (a.mov d ++ is)) s Q := by
  cases a with
  | reg r => exact wp_movr k
  | scr o => exact lea_ok (.inl hd) k
  | imm v => exact movI_ok k
  | ret => exact wp_movr k
  | regImm => exact ha.elim
  | sum => exact ha.elim

theorem argVal_of_only {rs : List Reg} {s s' : State} (h : Only rs s s') (hr : ∀ r ∈ rs, r ∈ callRegs)
    {a : Arg} (ha : ArgOk a) : argVal s' a = argVal s a := by
  cases a with
  | reg r => exact h.gpr r fun hm => ha (hr r hm)
  | scr o =>
    have : Reg.r4 ∉ rs := fun hm => by have := hr _ hm; revert this; decide
    simp only [argVal, h.gpr .r4 this]
  | imm v => rfl
  | ret => exact ha.elim
  | regImm => exact ha.elim
  | sum => exact ha.elim

/-- The moves of the arguments `as`, after none of which reads a register
they write, into distinct registers of `callRegs`. -/
theorem moves_ok :
    ∀ (as : List (Reg × Arg)) (s : State), (∀ a ∈ as, ArgOk a.2 ∧ a.1 ∈ callRegs) → (as.map (·.1)).Nodup →
      (∀ s', Only (as.map (·.1)) s s' → (∀ a ∈ as, s'.gpr a.1 = argVal s a.2) → WP isa (.block is) s' Q) →
      WP isa (.block (as.flatMap (fun (d, a) => a.mov d) ++ is)) s Q
  | [], s, _, _, k => k s (Only.refl _ _) fun _ h => absurd h List.not_mem_nil
  | (d, a) :: as, s, h, hnd, k => by
    simp only [List.flatMap_cons, List.append_assoc]
    obtain ⟨ha, hd⟩ := h (d, a) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hd' : d ∈ callRegs := hd
    have hd4 : d ≠ .r4 := by rintro rfl; exact absurd hd' (by decide)
    refine argMov_ok hd4 ha.mov fun s₁ u₁ => moves_ok as s₁ (fun x hx => h x (List.mem_cons_of_mem _ hx)) hnd.2
      fun s' o' v' => k s' ?_ fun x hx => ?_
    · simp only [List.map_cons]
      exact (Only.of_upd u₁ List.mem_cons_self).trans (o'.mono fun r hr => List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [o'.gpr _ hnd.1, u₁.gpr]
    · obtain ⟨hxa, -⟩ := h x (List.mem_cons_of_mem _ hx)
      rw [v' x hx]
      exact argVal_of_only (Only.of_upd u₁ (rs := [d]) List.mem_cons_self)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd') hxa

end

/-! ## Blocks that access no memory -/

/-- A block that accesses no memory leaks nothing. -/
theorem execBlock_noMem {is : List Instr} (h : ∀ i ∈ is, ∀ s, addrs i s = []) :
    ∀ {s s' : State} {t : List Leak}, execBlock isa is s = some (s', t) → t = [] := by
  induction is with
  | nil => intro s s' t e; simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e; exact e.2.symm
  | cons i is ih =>
    intro s s' t e
    simp only [execBlock] at e
    split at e
    · cases e
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨s₂, t₂⟩, h₂, -, rfl⟩ := e
      rw [h i List.mem_cons_self s, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) h₂]
      rfl

theorem relNoMem {is : List Instr} (h : ∀ i ∈ is, ∀ s, addrs i s = []) {P : State → State → Prop} :
    RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  rw [execBlock_noMem h e₁, execBlock_noMem h e₂]
  exact ⟨rfl, trivial⟩

theorem noMem_append {l₁ l₂ : List Instr} (h₁ : ∀ i ∈ l₁, ∀ s, addrs i s = [])
    (h₂ : ∀ i ∈ l₂, ∀ s, addrs i s = []) : ∀ i ∈ l₁ ++ l₂, ∀ s, addrs i s = [] := fun i hi =>
  (List.mem_append.mp hi).elim (h₁ i) (h₂ i)

theorem noMem_movI (d : Reg) (v : Nat) : ∀ i ∈ Impl.SlhDsa.Arm.movI d v, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.movI] at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl
  · split at hi
    · simp only [List.mem_singleton] at hi; subst hi; rfl
    · simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · rfl
      · split at hi
        · exact absurd hi List.not_mem_nil
        · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_lea (d b : Reg) (off : Nat) : ∀ i ∈ Impl.SlhDsa.Arm.lea d b off, ∀ s, addrs i s = [] := by
  intro i hi s
  simp only [Impl.SlhDsa.Arm.lea] at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl
  · split at hi
    · simp only [List.mem_singleton] at hi; subst hi; rfl
    · rcases List.mem_append.mp hi with hi | hi
      · exact noMem_movI _ _ i hi s
      · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem noMem_argMov (d : Reg) (a : Arg) : ∀ i ∈ a.mov d, ∀ s, addrs i s = [] := by
  cases a with
  | reg r => intro i hi s; simp only [Arg.mov, List.mem_singleton] at hi; subst hi; rfl
  | scr o => exact noMem_lea _ _ _
  | imm v => exact noMem_movI _ _
  | ret => intro i hi s; simp only [Arg.mov, List.mem_singleton] at hi; subst hi; rfl
  | regImm r v => intro i hi s; simp only [Arg.mov, List.mem_singleton] at hi; subst hi; rfl
  | sum a b v =>
    intro i hi s
    simp only [Arg.mov, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl

theorem noMem_sponge (pos : Arg) (as : List (Reg × Arg)) :
    ∀ i ∈ Impl.SlhDsa.Arm.Shake.spongeArgs pos as, ∀ s, addrs i s = [] := by
  refine noMem_append (noMem_argMov _ _) fun i hi s => ?_
  obtain ⟨⟨d, a⟩, -, hi⟩ := List.mem_flatMap.mp hi
  exact noMem_argMov d a i hi s

/-! ## The sponge's state and the pieces -/

/-- The Keccak state and the sponge's working space, in `scratch` at `S`. -/
abbrev stR (S : BitVec 32) : Region := ⟨at' S Layout.oStream, 200⟩
abbrev wkR (S : BitVec 32) : Region := ⟨at' S (Layout.oStream + 200), 640⟩

/-- Their addresses, as the moves compute them. -/
abbrev stA (S : BitVec 32) : BitVec 32 := S + BitVec.ofNat 32 Layout.oStream
abbrev wkA (S : BitVec 32) : BitVec 32 := S + BitVec.ofNat 32 (Layout.oStream + 200)

theorem oStream_val : Layout.oStream = 1888 := rfl

theorem regA_lea {S : BitVec 32} {o : Nat} (h : S.toNat + o < 2 ^ 32) (n : Nat) :
    regA (S + BitVec.ofNat 32 o) n = ⟨at' S o, n⟩ := by
  show (⟨State.addr (S + BitVec.ofNat 32 o), n⟩ : Region) = _
  rw [addr_at' h]

theorem st_wk (S : BitVec 32) : (stR S).Disjoint (wkR S) :=
  Offset.disjoint _ (by rw [oStream_val]; omega_using []) (by rw [oStream_val]; omega_using [])
    (by rw [oStream_val]; omega_using [])

/-- What the sponge functions' calls need of the state `s`, with `scratch` at `S`. -/
structure KS (s : State) (S : BitVec 32) : Prop where
  r4 : s.gpr .r4 = S
  fit : S.toNat + 65536 ≤ 2 ^ 32
  sp8 : 8 ≤ s.sp.toNat
  kst : (below s 8).Disjoint (stR S)
  kwk : (below s 8).Disjoint (wkR S)
  cov : Covers [stR S, wkR S] s.wr

theorem KS.kept {s s' : State} {S : BitVec 32} {rs : List Region} (h : KS s S) (hk : Kept rs s s') : KS s' S :=
  ⟨by rw [hk.cs .r4 (by decide) (by decide), h.r4], h.fit, by rw [hk.sp]; exact h.sp8,
    by rw [below_eq hk.sp]; exact h.kst, by rw [below_eq hk.sp]; exact h.kwk, by rw [hk.wr]; exact h.cov⟩

theorem KS.only {s s' : State} {S : BitVec 32} {rs : List Reg} (h : KS s S) (hk : Only rs s s') (h4 : Reg.r4 ∉ rs) :
    KS s' S :=
  ⟨by rw [hk.gpr .r4 h4, h.r4], h.fit, by rw [hk.keep.sp]; exact h.sp8,
    by rw [below_eq hk.keep.sp]; exact h.kst, by rw [below_eq hk.keep.sp]; exact h.kwk,
    by rw [hk.keep.wr]; exact h.cov⟩

theorem KS.regSt {s : State} {S : BitVec 32} (h : KS s S) : regA (stA S) 200 = stR S :=
  regA_lea (by have := h.fit; rw [oStream_val]; omega_using [this]) _

theorem KS.regWk {s : State} {S : BitVec 32} (h : KS s S) : regA (wkA S) 640 = wkR S :=
  regA_lea (by have := h.fit; rw [oStream_val]; omega_using [this]) _

theorem KS.addrSt {s : State} {S : BitVec 32} (h : KS s S) : State.addr (stA S) = at' S Layout.oStream :=
  addr_at' (by have := h.fit; rw [oStream_val]; omega_using [this])

theorem KS.fst {s : State} {S : BitVec 32} (h : KS s S) : (stA S).toNat + 200 ≤ 2 ^ 32 := by
  have := h.fit
  rw [toNat_lea (by rw [oStream_val]; omega_using [this]), oStream_val]; omega_using [this]

theorem KS.fwk {s : State} {S : BitVec 32} (h : KS s S) : (wkA S).toNat + 640 ≤ 2 ^ 32 := by
  have := h.fit
  rw [toNat_lea (by rw [oStream_val]; omega_using [this]), oStream_val]; omega_using [this]

theorem KS.argScr {s : State} {S : BitVec 32} (h : KS s S) (o : Nat) : argVal s (.scr o) = S + BitVec.ofNat 32 o := by
  simp only [argVal, h.r4]

/-- A piece the sponge reads, at `s`. -/
structure PieceIn (s : State) (S a : BitVec 32) (l : Nat) : Prop where
  fit : a.toNat + l ≤ 2 ^ 32
  dst : (regA a l).Disjoint (stR S)
  dwk : (regA a l).Disjoint (wkR S)
  stk : (below s 8).Disjoint (regA a l)
  cov : Covers [regA a l] (s.rd ++ s.wr)

theorem PieceIn.kept {s s' : State} {S a : BitVec 32} {l : Nat} {rs : List Region} (h : PieceIn s S a l)
    (hk : Kept rs s s') : PieceIn s' S a l :=
  ⟨h.fit, h.dst, h.dwk, by rw [below_eq hk.sp]; exact h.stk, by rw [hk.rd, hk.wr]; exact h.cov⟩

theorem PieceIn.only {s s' : State} {S a : BitVec 32} {l : Nat} {rs : List Reg} (h : PieceIn s S a l)
    (hk : Only rs s s') : PieceIn s' S a l :=
  ⟨h.fit, h.dst, h.dwk, by rw [below_eq hk.keep.sp]; exact h.stk, by rw [hk.keep.rd, hk.keep.wr]; exact h.cov⟩

/-- A piece the sponge writes, at `s`. -/
structure PieceOut (s : State) (S a : BitVec 32) (l : Nat) : Prop where
  fit : a.toNat + l ≤ 2 ^ 32
  dst : (stR S).Disjoint (regA a l)
  dwk : (regA a l).Disjoint (wkR S)
  stk : (below s 8).Disjoint (regA a l)
  cov : Covers [regA a l] s.wr

theorem PieceOut.kept {s s' : State} {S a : BitVec 32} {l : Nat} {rs : List Region} (h : PieceOut s S a l)
    (hk : Kept rs s s') : PieceOut s' S a l :=
  ⟨h.fit, h.dst, h.dwk, by rw [below_eq hk.sp]; exact h.stk, by rw [hk.wr]; exact h.cov⟩

theorem PieceOut.only {s s' : State} {S a : BitVec 32} {l : Nat} {rs : List Reg} (h : PieceOut s S a l)
    (hk : Only rs s s') : PieceOut s' S a l :=
  ⟨h.fit, h.dst, h.dwk, by rw [below_eq hk.keep.sp]; exact h.stk, by rw [hk.keep.wr]; exact h.cov⟩

theorem toNat_136 : (BitVec.ofNat 32 136).toNat = 136 := rfl

theorem ofNat_toNat32 (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem ofNat_of_toNat {x : BitVec 32} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 32 n := by
  rw [← h, ofNat_toNat32]

/-! ## The calls of the sponge functions -/

/-- What the moves of an absorb's arguments leave. -/
structure AbsOut (s : State) (S : BitVec 32) (src len pos : Arg) (t : State) : Prop where
  only : Only callRegs s t
  args : AbsorbArgs t (stA S) (wkA S) (argVal s src) 136 (argVal s pos).toNat (argVal s len).toNat

theorem wp_args {pre l : List Instr} {s : State} {Q : State → Prop} (h : WP isa (.block (pre ++ (l ++ []))) s Q) :
    WP isa (.block (pre ++ l)) s Q := by rwa [List.append_nil] at h

theorem absArgs_ok {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgMov pos)
    {s : State} {S : BitVec 32} (H : KS s S) (hq : (argVal s pos).toNat < 136)
    (hpc : PieceIn s S (argVal s src) (argVal s len).toNat) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.spongeArgs pos [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, src), (.r12, len),
      (.lr, .scr (Layout.oStream + 200))])) s (AbsOut s S src len pos) := by
  unfold Impl.SlhDsa.Arm.Shake.spongeArgs
  refine wp_args (argMov_ok (by decide) hp fun s₁ u₁ => moves_ok _ s₁ ?_ (by simp only [List.map_cons, List.map_nil]; decide)
    fun s₂ o₂ v₂ => WP.block_nil ?_)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, by simp⟩
    · exact ⟨trivial, by simp⟩
    · exact ⟨hs, by simp⟩
    · exact ⟨hl, by simp⟩
    · exact ⟨trivial, by simp⟩
  have o₁ : Only [.r2] s s₁ := Only.of_upd u₁ List.mem_cons_self
  have hr₁ : ∀ r ∈ [Reg.r2], r ∈ callRegs := by decide
  have O : Only callRegs s s₂ := (o₁.mono (by decide)).trans (o₂.mono (by simp only [List.map_cons, List.map_nil]; decide))
  have g4 : s₁.gpr .r4 = S := by rw [o₁.gpr _ (by decide), H.r4]
  have e0 : s₂.gpr .r0 = stA S := by rw [v₂ (.r0, .scr Layout.oStream) (by simp)]; simp only [argVal, g4]
  have e1 : s₂.gpr .r1 = BitVec.ofNat 32 136 := v₂ (.r1, .imm 136) (by simp)
  have e2 : s₂.gpr .r2 = argVal s pos := by rw [o₂.gpr _ (by simp), u₁.gpr]
  have e3 : s₂.gpr .r3 = argVal s src := by
    rw [v₂ (.r3, src) (by simp), argVal_of_only o₁ hr₁ hs]
  have e12 : s₂.gpr .r12 = argVal s len := by
    rw [v₂ (.r12, len) (by simp), argVal_of_only o₁ hr₁ hl]
  have elr : s₂.gpr .lr = wkA S := by
    rw [v₂ (.lr, .scr (Layout.oStream + 200)) (by simp)]; simp only [argVal, g4]
  have hb := below_eq O.keep.sp 8
  refine ⟨O, ⟨e0, e1, by rw [e2, ofNat_toNat32], e3, by rw [e12, ofNat_toNat32], elr, MlKem.rate136, hq,
    (argVal s len).isLt, by rw [O.keep.sp]; exact H.sp8, H.fst, hpc.fit, H.fwk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [H.regSt, H.regWk]; exact st_wk S
  · rw [H.regSt]; exact hpc.dst
  · rw [H.regWk]; exact hpc.dwk
  · rw [hb, H.regSt]; exact H.kst
  · rw [hb, H.regWk]; exact H.kwk
  · rw [hb]; exact hpc.stk
  · rw [H.regSt, H.regWk, O.keep.wr]; exact H.cov
  · rw [O.keep.rd, O.keep.wr]; exact hpc.cov

/-- A call of `vg_keccak_absorb_scratch`: the `l` bytes at `src` absorbed
from the position `pos`. -/
theorem kabs_ok {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgMov pos)
    {s : State} {S : BitVec 32} (H : KS s S) {msg : List Byte} (hr : Repr s.mem (at' S Layout.oStream) 136 msg)
    (hq : (argVal s pos).toNat = msg.length % 136)
    (hpc : PieceIn s S (argVal s src) (argVal s len).toNat) :
    WP isa (Impl.SlhDsa.Arm.Shake.kabs src len pos) s fun s' => Kept [stR S, wkR S, below s 8] s s' ∧
      Repr s'.mem (at' S Layout.oStream) 136 (msg ++ bytesAt s.mem (State.addr (argVal s src)) (argVal s len).toNat) ∧
      (s'.gpr .r0).toNat = (msg.length + (argVal s len).toNat) % 136 := by
  unfold Impl.SlhDsa.Arm.Shake.kabs
  refine WP.seq (WP.mono (absArgs_ok hs hl hp H (by rw [hq]; exact Nat.mod_lt _ (by decide)) hpc) fun t ht => ?_)
  refine MlKem.Arm.absorb_ok ht.args fun s' kp rp xp => ⟨?_, ?_, ?_⟩
  · have k0 : Kept [stR S, wkR S, below s 8] s t := ht.only.kept (fun _ h => h) _
    rw [H.regSt, H.regWk, below_eq ht.only.keep.sp] at kp
    exact kept_trans k0 kp
  · have := rp msg (by rw [ht.only.mem, H.addrSt]; exact hr) hq
    rwa [ht.only.mem, H.addrSt] at this
  · rw [xp, hq, Nat.mod_add_mod]

/-- What the moves of the padding's arguments leave. -/
structure PadOut (s : State) (S : BitVec 32) (pos : Arg) (t : State) : Prop where
  only : Only callRegs s t
  args : PadArgs t (stA S) (wkA S) 136 (argVal s pos).toNat (BitVec.ofNat 32 0x1f)

theorem padArgs_ok {pos : Arg} (hp : ArgMov pos) {s : State} {S : BitVec 32} (H : KS s S)
    (hq : (argVal s pos).toNat < 136) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.spongeArgs pos [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, .imm 0x1f),
      (.lr, .scr (Layout.oStream + 200))])) s (PadOut s S pos) := by
  unfold Impl.SlhDsa.Arm.Shake.spongeArgs
  refine wp_args (argMov_ok (by decide) hp fun s₁ u₁ => moves_ok _ s₁ ?_ (by simp only [List.map_cons, List.map_nil]; decide)
    fun s₂ o₂ v₂ => WP.block_nil ?_)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨trivial, by simp⟩
  have o₁ : Only [.r2] s s₁ := Only.of_upd u₁ List.mem_cons_self
  have O : Only callRegs s s₂ := (o₁.mono (by decide)).trans (o₂.mono (by simp only [List.map_cons, List.map_nil]; decide))
  have g4 : s₁.gpr .r4 = S := by rw [o₁.gpr _ (by decide), H.r4]
  have hb := below_eq O.keep.sp 8
  refine ⟨O, ⟨by rw [v₂ (.r0, .scr Layout.oStream) (by simp)]; simp only [argVal, g4],
    v₂ (.r1, .imm 136) (by simp), by rw [o₂.gpr _ (by simp), u₁.gpr, ofNat_toNat32],
    v₂ (.r3, .imm 0x1f) (by simp),
    by rw [v₂ (.lr, .scr (Layout.oStream + 200)) (by simp)]; simp only [argVal, g4],
    MlKem.rate136, hq, by rw [O.keep.sp]; exact H.sp8, H.fst, H.fwk, ?_, ?_, ?_, ?_⟩⟩
  · rw [H.regSt, H.regWk]; exact st_wk S
  · rw [hb, H.regSt]; exact H.kst
  · rw [hb, H.regWk]; exact H.kwk
  · rw [H.regSt, H.regWk, O.keep.wr]; exact H.cov

/-- A call of `vg_keccak_pad_scratch`, with SHAKE's suffix, from the position `pos`. -/
theorem kpad_ok {pos : Arg} (hp : ArgMov pos) {s : State} {S : BitVec 32} (H : KS s S) {msg : List Byte}
    (hr : Repr s.mem (at' S Layout.oStream) 136 msg) (hq : (argVal s pos).toNat = msg.length % 136) :
    WP isa (Impl.SlhDsa.Arm.Shake.kpad pos) s fun s' => Kept [stR S, wkR S, below s 8] s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix msg) := by
  unfold Impl.SlhDsa.Arm.Shake.kpad
  refine WP.seq (WP.mono (padArgs_ok hp H (by rw [hq]; exact Nat.mod_lt _ (by decide))) fun t ht => ?_)
  refine MlKem.Arm.pad_ok ht.args fun s' kp rp => ⟨?_, ?_⟩
  · have k0 : Kept [stR S, wkR S, below s 8] s t := ht.only.kept (fun _ h => h) _
    rw [H.regSt, H.regWk, below_eq ht.only.keep.sp] at kp
    exact kept_trans k0 kp
  · have := rp msg (by rw [ht.only.mem, H.addrSt]; exact hr) hq
    rw [H.addrSt] at this
    have e : (BitVec.ofNat 32 0x1f).setWidth 8 = Spec.Sha3.shakeSuffix := by decide
    rw [this, e]

/-- What the moves of the squeeze's arguments leave. -/
structure SqzOut (s : State) (S : BitVec 32) (dst : Arg) (len : Nat) (t : State) : Prop where
  only : Only callRegs s t
  args : SqueezeArgs t (stA S) (wkA S) (argVal s dst) 136 0 len

theorem sqzArgs_ok {dst : Arg} {len : Nat} (hd : ArgOk dst) (hl : len < 2 ^ 32) {s : State} {S : BitVec 32}
    (H : KS s S) (hpc : PieceOut s S (argVal s dst) len) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.spongeArgs (.imm 0) [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, dst),
      (.r12, .imm len), (.lr, .scr (Layout.oStream + 200))])) s (SqzOut s S dst len) := by
  unfold Impl.SlhDsa.Arm.Shake.spongeArgs
  refine wp_args (argMov_ok (by decide) (a := .imm 0) trivial fun s₁ u₁ => moves_ok _ s₁ ?_ (by simp only [List.map_cons, List.map_nil]; decide)
    fun s₂ o₂ v₂ => WP.block_nil ?_)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, by simp⟩
    · exact ⟨trivial, by simp⟩
    · exact ⟨hd, by simp⟩
    · exact ⟨trivial, by simp⟩
    · exact ⟨trivial, by simp⟩
  have o₁ : Only [.r2] s s₁ := Only.of_upd u₁ List.mem_cons_self
  have hr₁ : ∀ r ∈ [Reg.r2], r ∈ callRegs := by decide
  have O : Only callRegs s s₂ := (o₁.mono (by decide)).trans (o₂.mono (by simp only [List.map_cons, List.map_nil]; decide))
  have g4 : s₁.gpr .r4 = S := by rw [o₁.gpr _ (by decide), H.r4]
  have hb := below_eq O.keep.sp 8
  refine ⟨O, ⟨by rw [v₂ (.r0, .scr Layout.oStream) (by simp)]; simp only [argVal, g4],
    v₂ (.r1, .imm 136) (by simp), by rw [o₂.gpr _ (by simp), u₁.gpr]; rfl,
    by rw [v₂ (.r3, dst) (by simp), argVal_of_only o₁ hr₁ hd], v₂ (.r12, .imm len) (by simp),
    by rw [v₂ (.lr, .scr (Layout.oStream + 200)) (by simp)]; simp only [argVal, g4],
    MlKem.rate136, by decide, hl, by rw [O.keep.sp]; exact H.sp8, H.fst, hpc.fit, H.fwk, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · rw [H.regSt]; exact hpc.dst
  · rw [H.regSt, H.regWk]; exact st_wk S
  · rw [H.regWk]; exact hpc.dwk
  · rw [hb, H.regSt]; exact H.kst
  · rw [hb]; exact hpc.stk
  · rw [hb, H.regWk]; exact H.kwk
  · rw [H.regSt, H.regWk, O.keep.wr]
    exact Covers.cons ((Covers.of_mem (by simp)).trans H.cov)
      (Covers.cons hpc.cov ((Covers.of_mem (by simp)).trans H.cov))


/-- A call of `vg_keccak_squeeze_scratch`: `len` bytes from position 0 to `dst`. -/
theorem ksqz_ok {dst : Arg} {len : Nat} (hd : ArgOk dst) (hl : len < 2 ^ 32) {s : State} {S : BitVec 32}
    (H : KS s S) (hpc : PieceOut s S (argVal s dst) len) :
    WP isa (Impl.SlhDsa.Arm.Shake.ksqz dst len) s fun s' =>
      Kept [stR S, regA (argVal s dst) len, wkR S, below s 8] s s' ∧
      bytesAt s'.mem (State.addr (argVal s dst)) len = squeezeFrom 136 (stateAt s.mem (at' S Layout.oStream)) 0 len := by
  unfold Impl.SlhDsa.Arm.Shake.ksqz
  refine WP.seq (WP.mono (sqzArgs_ok hd hl H hpc) fun t ht => ?_)
  refine MlKem.Arm.squeeze_ok ht.args fun s' kp bp _ _ => ⟨?_, ?_⟩
  · have k0 : Kept [stR S, regA (argVal s dst) len, wkR S, below s 8] s t := ht.only.kept (fun _ h => h) _
    rw [H.regSt, H.regWk, below_eq ht.only.keep.sp] at kp
    exact kept_trans k0 kp
  · rw [bp, ht.only.mem, H.addrSt]

/-! ## `hashM'` -/

/-- The bytes of the Keccak state all zero. -/
theorem stateAt_zero {m : Mem} {p : Addr} (h : ∀ j < 200, m (p + BitVec.ofNat 64 j) = 0) :
    stateAt m p = Spec.Sha3.zero := by
  refine Proof.Sha3.ext_bytes fun j hj => ?_
  rw [Proof.Sha3.byteOf_stateAt _ _ hj, h j hj, Proof.Sha3.byteOf_eq' _ hj]
  simp only [Spec.Sha3.zero, Vector.getElem_replicate]
  apply BitVec.eq_of_toNat_eq; simp

/-- `zeroState`: the Keccak state zeroed. -/
theorem zeroState_ok {s : State} {S : BitVec 32} (H : KS s S) :
    WP isa Impl.SlhDsa.Arm.Shake.zeroState s fun s' => Kept [stR S, wkR S, below s 8] s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = Spec.Sha3.zero := by
  have hin : InRegions s.wr (at' S Layout.oStream) 200 := H.cov _ _ ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩
  unfold Impl.SlhDsa.Arm.Shake.zeroState
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.Arm.lea .r0 .r4 Layout.oStream)]
  refine lea_ok (d := .r0) (b := .r4) (.inl (by decide)) fun s₁ u₁ => WP.block_nil ?_
  have e0 : State.addr (s₁.gpr .r0) = at' S Layout.oStream := by rw [u₁.gpr, H.r4, H.addrSt]
  refine WP.mono (VG.Arm.ZeroLoop.zeroLoop_ok (z := .r12) (p := .r0) (c := .r1) (w := 5) (n := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [u₁.gpr, H.r4]; have := H.fst; omega_using [this])
    fun j hj => by rw [e0, u₁.wr]; exact inRegions_off hin (by omega))
    fun s₂ ⟨_, ku, rdu, wru, spu, _, fu, zu⟩ => ⟨?_, ?_⟩
  · rw [e0] at fu
    refine ⟨fun r hr hl => ?_, by rw [spu, u₁.sp], by rw [rdu, u₁.rd], by rw [wru, u₁.wr], ?_⟩
    · have h0 : r ≠ .r0 := by rintro rfl; revert hr; decide
      have h1 : r ≠ .r1 := by rintro rfl; revert hr; decide
      have h12 : r ≠ .r12 := by rintro rfl; revert hr; decide
      rw [ku r h12 h0 h1, u₁.other r h0]
    · rw [← u₁.mem]; exact fu.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp
  · rw [e0] at zu
    exact stateAt_zero fun j hj => bytes_of_words zu (by omega)

/-- An argument naming a piece of memory: a callee-saved register (not
`lr`), which the calls keep, or an offset of `scratch`. -/
def PieceArg : Arg → Prop
  | .reg r => r ∈ preserved ∧ r ≠ .lr
  | .scr _ => True
  | _ => False

theorem PieceArg.ok {a : Arg} (h : PieceArg a) : ArgOk a := by
  cases a with
  | reg r =>
    obtain ⟨h₁, h₂⟩ := h
    show r ∉ callRegs
    intro hc
    simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h₂ rfl | revert h₁; decide
  | scr o => trivial
  | _ => exact h.elim

theorem argVal_kept {rs : List Region} {s s' : State} (hk : Kept rs s s') {a : Arg} (h : PieceArg a) :
    argVal s' a = argVal s a := by
  cases a with
  | reg r => exact hk.cs r h.1 h.2
  | scr o => simp only [argVal, hk.cs .r4 (by decide) (by decide)]
  | _ => exact h.elim

/-- What the hash needs, at its entry state `s`. -/
structure HashIn (n : Nat) (s : State) (S : BitVec 32) (xs : List Arg) (dst : Arg) (len : Nat) : Prop where
  ks : KS s S
  pieces : ∀ x ∈ xs, PieceArg x ∧ PieceIn s S (argVal s x) n
  piecesLen : n * xs.length < 136
  hdr : PieceIn s S (S + BitVec.ofNat 32 Layout.oHdr) 2
  ctx : PieceIn s S (s.gpr .r7) (s.gpr .r8).toNat
  msg : PieceIn s S (s.gpr .r5) (s.gpr .r6).toNat
  dstA : PieceArg dst
  dst : PieceOut s S (argVal s dst) len
  len : len < 2 ^ 32

/-- The regions the hash changes. -/
abbrev hashR (s : State) (S : BitVec 32) : List Region := [stR S, wkR S, below s 8]

/-- A piece's bytes, past changes to the hash's regions. -/
theorem PieceIn.bytes {s s' : State} {S a : BitVec 32} {l : Nat} (h : PieceIn s S a l)
    (hf : Frame (hashR s S) s.mem s'.mem) : bytesAt s'.mem (State.addr a) l = bytesAt s.mem (State.addr a) l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.dst
    · exact h.dwk
    · exact h.stk.symm) (by have := h.fit; omega_using [this])

theorem hkept_trans {s t u : State} {S : BitVec 32} (h₁ : Kept (hashR s S) s t) (h₂ : Kept (hashR t S) t u) :
    Kept (hashR s S) s u := by
  have e : hashR t S = hashR s S := by simp only [hashR, below_eq h₁.sp]
  rw [e] at h₂; exact kept_trans h₁ h₂

theorem bytesAt_length (m : Mem) (a : Addr) (l : Nat) : (bytesAt m a l).length = l := by simp [bytesAt]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The absorbs of the strings `ys`, the first at position `n j`. -/
theorem pieces_ok {n : Nat} (hn : n ≤ 32) {s : State} {S : BitVec 32} {rest : Prog isa} {Q : State → Prop} :
    ∀ (ys : List Arg) (j : Nat) (st : State) (msg : List Byte), n * (j + ys.length) < 136 →
      (∀ y ∈ ys, PieceArg y ∧ PieceIn s S (argVal s y) n) → KS s S → Kept (hashR s S) s st →
      Repr st.mem (at' S Layout.oStream) 136 msg → msg.length = n * j →
      (∀ st', Kept (hashR s S) s st' →
        Repr st'.mem (at' S Layout.oStream) 136
          (msg ++ (ys.map fun y => bytesAt s.mem (State.addr (argVal s y)) n).flatten) →
        WP isa rest st' Q) →
      WP isa ((ys.zipIdx j).foldr (fun (x, i) c => .seq (Impl.SlhDsa.Arm.Shake.kabs x (.imm n) (.imm (n * i))) c) rest)
        st Q
  | [], j, st, msg, _, _, _, hk, hr, _, k => by
    simpa using k st hk (by simpa using hr)
  | y :: ys, j, st, msg, hb, hy, H, hk, hr, hl, k => by
    rw [List.zipIdx_cons, List.foldr_cons]
    obtain ⟨ya, yp⟩ := hy y List.mem_cons_self
    have Hs := H.kept hk
    have hj : n * j < 136 := by
      have := Nat.mul_le_mul_left n (show j ≤ j + (y :: ys).length by omega_using [])
      omega_using [hb, this]
    have hn32 : n < 2 ^ 32 := by omega_using [hn]
    have en : (argVal st (.imm n)).toNat = n := toNat_ofNat_lt hn32
    refine WP.seq (WP.mono (kabs_ok (src := y) (len := .imm n) (pos := .imm (n * j)) ya.ok trivial trivial Hs hr
      (by show (BitVec.ofNat 32 (n * j)).toNat = _; rw [toNat_ofNat_lt (by omega_using [hj]), hl,
        Nat.mod_eq_of_lt hj])
      (by rw [en, argVal_kept hk ya]; exact yp.kept hk)) fun st' ⟨k', r', _⟩ => ?_)
    have hk' := hkept_trans hk k'
    rw [en, argVal_kept hk ya, yp.bytes hk.frame] at r'
    refine pieces_ok hn ys (j + 1) st' _ (by
        simp only [List.length_cons] at hb; rw [show j + 1 + ys.length = j + (ys.length + 1) by omega_using []]; exact hb)
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) H hk' r'
      (by rw [List.length_append, hl, bytesAt_length, Nat.mul_succ]) fun st'' k'' r'' => k st'' k'' ?_
    simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using r''

/-- The message `hashM'` hashes: the strings `xs` (`n` bytes each), then
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M`. -/
def hashMsg (n : Nat) (s : State) (S : BitVec 32) (xs : List Arg) : List Byte :=
  (xs.map fun x => bytesAt s.mem (State.addr (argVal s x)) n).flatten ++
    bytesAt s.mem (State.addr (S + BitVec.ofNat 32 Layout.oHdr)) 2 ++
    bytesAt s.mem (State.addr (s.gpr .r7)) (s.gpr .r8).toNat ++ bytesAt s.mem (State.addr (s.gpr .r5)) (s.gpr .r6).toNat

/-- `hashM' p xs dst len`: `SHAKE256(x₁ ‖ … ‖ M′, len)` to `dst`. -/
theorem hashM_ok (p : Spec.SlhDsa.Params) (hn : p.n ≤ 32) {xs : List Arg} {dst : Arg} {len : Nat} {s : State}
    {S : BitVec 32} (H : HashIn p.n s S xs dst len) :
    WP isa (Impl.SlhDsa.Arm.Shake.hashM' p xs dst len) s fun s' =>
      Kept (hashR s S ++ [regA (argVal s dst) len]) s s' ∧
      bytesAt s'.mem (State.addr (argVal s dst)) len = Spec.Sha3.shake256 (hashMsg p.n s S xs) len := by
  unfold Impl.SlhDsa.Arm.Shake.hashM'
  simp only []
  refine WP.seq (WP.mono (zeroState_ok H.ks) fun s₁ ⟨k₁, z₁⟩ => ?_)
  refine pieces_ok (rest := .seq _ _) hn xs 0 s₁ [] (by simpa using H.piecesLen) H.pieces H.ks k₁
    (MlKem.repr_nil z₁) rfl fun s₂ k₂ r₂ => ?_
  rw [List.nil_append] at r₂
  have L₂ : ∀ (ys : List Arg), ((ys.map fun x => bytesAt s.mem (State.addr (argVal s x)) p.n).flatten).length =
      p.n * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.flatten_cons, List.length_append, bytesAt_length, ih,
        List.length_cons, Nat.mul_succ]; omega_using []
  have hk := H.piecesLen
  have g4 : ∀ {t : State} {rs : List Region}, Kept rs s t → t.gpr .r4 = S := fun hk =>
    by rw [hk.cs .r4 (by decide) (by decide), H.ks.r4]
  have eH : ∀ {t : State} {rs : List Region}, Kept rs s t →
      argVal t (.scr Layout.oHdr) = S + BitVec.ofNat 32 Layout.oHdr := fun hk => by simp only [argVal, g4 hk]
  -- the header
  refine WP.seq (WP.mono (kabs_ok (src := .scr Layout.oHdr) (len := .imm 2) (pos := .imm (p.n * xs.length))
    trivial trivial trivial (H.ks.kept k₂) r₂
    (by show (BitVec.ofNat 32 (p.n * xs.length)).toNat = _
        rw [toNat_ofNat_lt (by omega_using [hk]), L₂, Nat.mod_eq_of_lt hk])
    (by rw [eH k₂]; exact H.hdr.kept k₂)) fun s₃ ⟨k₃, r₃, x₃⟩ => ?_)
  rw [eH k₂, show (argVal s₂ (.imm 2)).toNat = 2 from rfl, H.hdr.bytes k₂.frame] at r₃
  rw [show (argVal s₂ (.imm 2)).toNat = 2 from rfl] at x₃
  have K₃ := hkept_trans k₂ k₃
  -- `ctx`
  have e7 : s₃.gpr .r7 = s.gpr .r7 := K₃.cs .r7 (by decide) (by decide)
  have e8 : s₃.gpr .r8 = s.gpr .r8 := K₃.cs .r8 (by decide) (by decide)
  refine WP.seq (WP.mono (kabs_ok (src := .reg .r7) (len := .reg .r8) (pos := .ret)
    (show Reg.r7 ∉ callRegs by decide) (show Reg.r8 ∉ callRegs by decide) trivial (H.ks.kept K₃) r₃
    (by show (s₃.gpr .r0).toNat = _; simp only [x₃, List.length_append, bytesAt_length])
    (by show PieceIn s₃ S (s₃.gpr .r7) (s₃.gpr .r8).toNat
        rw [e7, e8]; exact H.ctx.kept K₃)) fun s₄ ⟨k₄, r₄, x₄⟩ => ?_)
  rw [show argVal s₃ (.reg .r7) = s.gpr .r7 from e7, show argVal s₃ (.reg .r8) = s.gpr .r8 from e8,
    H.ctx.bytes K₃.frame] at r₄
  rw [show argVal s₃ (.reg .r8) = s.gpr .r8 from e8] at x₄
  have K₄ := hkept_trans K₃ k₄
  -- `M`
  have e5 : s₄.gpr .r5 = s.gpr .r5 := K₄.cs .r5 (by decide) (by decide)
  have e6 : s₄.gpr .r6 = s.gpr .r6 := K₄.cs .r6 (by decide) (by decide)
  refine WP.seq (WP.mono (kabs_ok (src := .reg .r5) (len := .reg .r6) (pos := .ret)
    (show Reg.r5 ∉ callRegs by decide) (show Reg.r6 ∉ callRegs by decide) trivial (H.ks.kept K₄) r₄
    (by show (s₄.gpr .r0).toNat = _; simp only [x₄, List.length_append, bytesAt_length])
    (by show PieceIn s₄ S (s₄.gpr .r5) (s₄.gpr .r6).toNat
        rw [e5, e6]; exact H.msg.kept K₄)) fun s₅ ⟨k₅, r₅, x₅⟩ => ?_)
  rw [show argVal s₄ (.reg .r5) = s.gpr .r5 from e5, show argVal s₄ (.reg .r6) = s.gpr .r6 from e6,
    H.msg.bytes K₄.frame] at r₅
  rw [show argVal s₄ (.reg .r6) = s.gpr .r6 from e6] at x₅
  have K₅ := hkept_trans K₄ k₅
  -- the padding
  refine WP.seq (WP.mono (kpad_ok (pos := .ret) trivial (H.ks.kept K₅) r₅
    (by show (s₅.gpr .r0).toNat = _; simp only [x₅, List.length_append, bytesAt_length])) fun s₆ ⟨k₆, z₆⟩ => ?_)
  have K₆ := hkept_trans K₅ k₆
  -- the squeeze
  have ed : argVal s₆ dst = argVal s dst := argVal_kept K₆ H.dstA
  refine WP.mono (ksqz_ok (dst := dst) (len := len) H.dstA.ok H.len (H.ks.kept K₆)
    (by rw [ed]; exact H.dst.kept K₆)) fun s' ⟨k', b'⟩ => ⟨?_, ?_⟩
  · rw [ed, below_eq K₆.sp] at k'
    refine kept_trans (kept_mono K₆ fun r hr => List.mem_append_left _ hr) (kept_mono k' fun r hr => ?_)
    simp only [hashR, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h <;> simp [h]
  · rw [← ed, b', z₆, ← MlKem.shake256_eq]
    simp only [hashMsg, List.append_assoc]


/-! ## Constant time

The moves of a call's arguments access no memory, so leak nothing
(`relNoMem`); a call of a sponge function leaks the same in two runs whose
arguments agree (`absorb_ct`, …). -/

/-- Two runs of `c₁` then `c₂`, from the states each run's correctness proof describes. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- Code the taint analysis proves constant time from the registers `rs`,
public in both runs. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : TopTaint.Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-- What two runs of an absorb need: each its own setup, and the arguments agree. -/
structure AbsTwo (S : BitVec 32) (src len pos : Arg) (a b : State) : Prop where
  ka : KS a S
  kb : KS b S
  pa : PieceIn a S (argVal a src) (argVal a len).toNat
  pb : PieceIn b S (argVal b src) (argVal b len).toNat
  qa : (argVal a pos).toNat < 136
  src : argVal a src = argVal b src
  len : argVal a len = argVal b len
  pos : argVal a pos = argVal b pos
  sp : a.sp = b.sp

theorem kabs_ct {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgMov pos) {S : BitVec 32}
    {P : State → State → Prop} (hP : ∀ a b, P a b → AbsTwo S src len pos a b) :
    RelCT isa P (Impl.SlhDsa.Arm.Shake.kabs src len pos) fun _ _ => True := by
  unfold Impl.SlhDsa.Arm.Shake.kabs
  refine RelCT.seq (RelCT.wpDep (F := fun σ t => AbsOut σ S src len pos t) (relNoMem (noMem_sponge _ _))
    fun a b h => ⟨absArgs_ok hs hl hp (hP a b h).ka (hP a b h).qa (hP a b h).pa,
      absArgs_ok hs hl hp (hP a b h).kb (by rw [← (hP a b h).pos]; exact (hP a b h).qa) (hP a b h).pb⟩) ?_
  refine MlKem.Arm.absorb_ct fun a1 b1 ⟨_, a, b, h, m₁, m₂⟩ => ?_
  have H := hP a b h
  refine ⟨by rw [m₁.only.keep.sp, m₂.only.keep.sp, H.sp], _, _, _, _, _, _, m₁.args, ?_⟩
  have := m₂.args
  rwa [← H.src, ← H.len, ← H.pos] at this

theorem kpad_ct {pos : Arg} (hp : ArgMov pos) {S : BitVec 32} {P : State → State → Prop}
    (hP : ∀ a b, P a b → KS a S ∧ KS b S ∧ (argVal a pos).toNat < 136 ∧ argVal a pos = argVal b pos ∧ a.sp = b.sp) :
    RelCT isa P (Impl.SlhDsa.Arm.Shake.kpad pos) fun _ _ => True := by
  unfold Impl.SlhDsa.Arm.Shake.kpad
  refine RelCT.seq (RelCT.wpDep (F := fun σ t => PadOut σ S pos t) (relNoMem (noMem_sponge _ _))
    fun a b h => ⟨padArgs_ok hp (hP a b h).1 (hP a b h).2.2.1,
      padArgs_ok hp (hP a b h).2.1 (by rw [← (hP a b h).2.2.2.1]; exact (hP a b h).2.2.1)⟩) ?_
  refine MlKem.Arm.pad_ct fun a1 b1 ⟨_, a, b, h, m₁, m₂⟩ => ?_
  obtain ⟨-, -, -, epos, esp⟩ := hP a b h
  refine ⟨by rw [m₁.only.keep.sp, m₂.only.keep.sp, esp], _, _, _, _, _, m₁.args, ?_⟩
  have := m₂.args
  rwa [← epos] at this

theorem ksqz_ct {dst : Arg} {len : Nat} (hd : ArgOk dst) (hl : len < 2 ^ 32) {S : BitVec 32}
    {P : State → State → Prop}
    (hP : ∀ a b, P a b → KS a S ∧ KS b S ∧ PieceOut a S (argVal a dst) len ∧ PieceOut b S (argVal b dst) len ∧
      argVal a dst = argVal b dst ∧ a.sp = b.sp) :
    RelCT isa P (Impl.SlhDsa.Arm.Shake.ksqz dst len) fun _ _ => True := by
  unfold Impl.SlhDsa.Arm.Shake.ksqz
  refine RelCT.seq (RelCT.wpDep (F := fun σ t => SqzOut σ S dst len t) (relNoMem (noMem_sponge _ _))
    fun a b h => ⟨sqzArgs_ok hd hl (hP a b h).1 (hP a b h).2.2.1,
      sqzArgs_ok hd hl (hP a b h).2.1 (hP a b h).2.2.2.1⟩) ?_
  refine MlKem.Arm.squeeze_ct fun a1 b1 ⟨_, a, b, h, m₁, m₂⟩ => ?_
  obtain ⟨-, -, -, -, edst, esp⟩ := hP a b h
  refine ⟨by rw [m₁.only.keep.sp, m₂.only.keep.sp, esp], _, _, _, _, _, _, m₁.args, ?_⟩
  have := m₂.args
  rwa [← edst] at this

/-! ## `hashM'` in two runs -/

/-- What two runs of the hash agree on: their pointers and lengths. -/
structure HashPub (a b : State) (xs : List Arg) (dst : Arg) : Prop where
  sp : a.sp = b.sp
  r5 : a.gpr .r5 = b.gpr .r5
  r6 : a.gpr .r6 = b.gpr .r6
  r7 : a.gpr .r7 = b.gpr .r7
  r8 : a.gpr .r8 = b.gpr .r8
  pieces : ∀ x ∈ xs, argVal a x = argVal b x
  dst : argVal a dst = argVal b dst

/-- A run of the hash from `σ`, after absorbing `L` bytes (`r0` their
number mod the rate, if `c`). -/
def HI (σ : State) (S : BitVec 32) (L : Nat) (c : Bool) (a : State) : Prop :=
  Kept (hashR σ S) σ a ∧ (∃ msg, Repr a.mem (at' S Layout.oStream) 136 msg ∧ msg.length = L) ∧
    (c = true → (a.gpr .r0).toNat = L % 136)

theorem zeroState_ct {P : State → State → Prop} (hP : ∀ a b, P a b → a.gpr .r4 = b.gpr .r4) :
    RelCT isa P Impl.SlhDsa.Arm.Shake.zeroState fun _ _ => True :=
  taintR [.r4] (fun a b h r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hP a b h) TopTaint.ck_zero

/-- One absorb, in two runs from `σ₁` and `σ₂`, then `rest`. -/
theorem kabs_two {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgMov pos)
    {σ₁ σ₂ : State} {S : BitVec 32} (K₁ : KS σ₁ S) (K₂ : KS σ₂ S) (esp : σ₁.sp = σ₂.sp) {L : Nat} {c : Bool} {l : Nat}
    (A₁ : PieceIn σ₁ S (argVal σ₁ src) l) (A₂ : PieceIn σ₂ S (argVal σ₂ src) l)
    (hsrc : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a → argVal a src = argVal σ src)
    (hlen : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a → argVal a len = BitVec.ofNat 32 l)
    (hpos : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L c a → argVal a pos = BitVec.ofNat 32 (L % 136))
    (hl32 : l < 2 ^ 32) (esrc : argVal σ₁ src = argVal σ₂ src) {rest : Prog isa} {Q : State → State → Prop}
    (hr : RelCT isa (fun a b => HI σ₁ S (L + l) true a ∧ HI σ₂ S (L + l) true b) rest Q) :
    RelCT isa (fun a b => HI σ₁ S L c a ∧ HI σ₂ S L c b) (.seq (Impl.SlhDsa.Arm.Shake.kabs src len pos) rest) Q := by
  have lt : L % 136 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have wp : ∀ {σ : State}, (σ = σ₁ ∨ σ = σ₂) → KS σ S → PieceIn σ S (argVal σ src) l → ∀ a, HI σ S L c a →
      WP isa (Impl.SlhDsa.Arm.Shake.kabs src len pos) a (HI σ S (L + l) true) := by
    intro σ hσ Kσ Aσ a ⟨ka, ⟨msg, rm, lm⟩, hx⟩
    have h := hlen hσ ka
    refine WP.mono (kabs_ok hs hl hp (Kσ.kept ka) rm (by rw [hpos hσ ⟨ka, ⟨msg, rm, lm⟩, hx⟩,
        toNat_ofNat_lt lt, lm])
      (by rw [hsrc hσ ka, h, toNat_ofNat_lt hl32]; exact Aσ.kept ka)) fun a' ⟨k', r', x'⟩ => ?_
    rw [h, toNat_ofNat_lt hl32] at r' x'
    exact ⟨hkept_trans ka k', ⟨_, r', by rw [List.length_append, bytesAt_length, lm]⟩, fun _ => by rw [x', lm]⟩
  refine relSeq (kabs_ct hs hl hp (S := S) fun a b ⟨ha, hb⟩ => ?_) (wp (.inl rfl) K₁ A₁) (wp (.inr rfl) K₂ A₂) hr
  have e₁ := hsrc (.inl rfl) ha.1
  have e₂ := hsrc (.inr rfl) hb.1
  refine ⟨K₁.kept ha.1, K₂.kept hb.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, hlen (.inl rfl) ha.1, toNat_ofNat_lt hl32]; exact A₁.kept ha.1
  · rw [e₂, hlen (.inr rfl) hb.1, toNat_ofNat_lt hl32]; exact A₂.kept hb.1
  · rw [hpos (.inl rfl) ha, toNat_ofNat_lt lt]; exact Nat.mod_lt _ (by decide)
  · rw [e₁, e₂, esrc]
  · rw [hlen (.inl rfl) ha.1, hlen (.inr rfl) hb.1]
  · rw [hpos (.inl rfl) ha, hpos (.inr rfl) hb]
  · rw [ha.1.sp, hb.1.sp, esp]

/-- The absorbs of the strings `ys` in two runs, the first at position `n j`. -/
theorem pieces_ct {n : Nat} (hn : n ≤ 32) {σ₁ σ₂ : State} {S : BitVec 32} (K₁ : KS σ₁ S) (K₂ : KS σ₂ S)
    (esp : σ₁.sp = σ₂.sp) {rest : Prog isa} {Q : State → State → Prop} :
    ∀ (ys : List Arg) (j : Nat) (c : Bool), n * (j + ys.length) < 136 →
      (∀ y ∈ ys, PieceArg y ∧ PieceIn σ₁ S (argVal σ₁ y) n ∧ PieceIn σ₂ S (argVal σ₂ y) n ∧
        argVal σ₁ y = argVal σ₂ y) →
      (∀ c', RelCT isa (fun a b => HI σ₁ S (n * (j + ys.length)) c' a ∧ HI σ₂ S (n * (j + ys.length)) c' b) rest Q) →
      RelCT isa (fun a b => HI σ₁ S (n * j) c a ∧ HI σ₂ S (n * j) c b)
        ((ys.zipIdx j).foldr (fun (x, i) c => .seq (Impl.SlhDsa.Arm.Shake.kabs x (.imm n) (.imm (n * i))) c) rest) Q
  | [], j, c, _, _, hr => by simpa using hr c
  | y :: ys, j, c, hb, hy, hr => by
    rw [List.zipIdx_cons, List.foldr_cons]
    obtain ⟨ya, y₁, y₂, ey⟩ := hy y List.mem_cons_self
    have hj : n * j < 136 := by
      have := Nat.mul_le_mul_left n (show j ≤ j + (y :: ys).length by omega_using [])
      omega_using [hb, this]
    have hn32 : n < 2 ^ 32 := by omega_using [hn]
    refine kabs_two (len := .imm n) (pos := .imm (n * j)) ya.ok trivial trivial
      K₁ K₂ esp y₁ y₂ (fun _ hk => argVal_kept hk ya) (fun _ _ => rfl)
      (fun _ _ => by simp only [argVal, Nat.mod_eq_of_lt hj]) hn32 ey ?_
    have e : n * j + n = n * (j + 1) := by rw [Nat.mul_succ]
    rw [e]
    refine pieces_ct hn K₁ K₂ esp ys (j + 1) true (by
        simp only [List.length_cons] at hb; rw [show j + 1 + ys.length = j + (ys.length + 1) by omega_using []]; exact hb)
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) fun c' => ?_
    rw [show j + 1 + ys.length = j + (y :: ys).length by simp only [List.length_cons]; omega_using []]
    exact hr c'

/-- `hashM'` in two runs whose pointers and lengths agree. -/
theorem hashM_ct (p : Spec.SlhDsa.Params) (hn : p.n ≤ 32) {xs : List Arg} {dst : Arg} {len : Nat} {S : BitVec 32}
    {P : State → State → Prop}
    (hP : ∀ a b, P a b → HashIn p.n a S xs dst len ∧ HashIn p.n b S xs dst len ∧ HashPub a b xs dst) :
    RelCT isa P (Impl.SlhDsa.Arm.Shake.hashM' p xs dst len) fun _ _ => True := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨H₁, H₂, Hp⟩ := hP _ _ hp
  suffices R : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Impl.SlhDsa.Arm.Shake.hashM' p xs dst len) fun _ _ => True from
    R _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  have K₁ := H₁.ks
  have K₂ := H₂.ks
  have esp := Hp.sp
  have hk := H₁.piecesLen
  unfold Impl.SlhDsa.Arm.Shake.hashM'
  simp only []
  refine relSeq (B₁ := fun a => Kept (hashR σ₁ S) σ₁ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero)
    (B₂ := fun a => Kept (hashR σ₂ S) σ₂ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero)
    (zeroState_ct fun a b ⟨ha, hb⟩ => by subst ha hb; rw [K₁.r4, K₂.r4])
    (fun a h => by subst h; exact zeroState_ok K₁) (fun b h => by subst h; exact zeroState_ok K₂) ?_
  have hb0 : p.n * (0 + xs.length) < 136 := by rw [Nat.zero_add]; exact hk
  have hpc : ∀ y ∈ xs, PieceArg y ∧ PieceIn σ₁ S (argVal σ₁ y) p.n ∧ PieceIn σ₂ S (argVal σ₂ y) p.n ∧
      argVal σ₁ y = argVal σ₂ y := fun y hy =>
    ⟨(H₁.pieces y hy).1, (H₁.pieces y hy).2, (H₂.pieces y hy).2, Hp.pieces y hy⟩
  have init : ∀ {σ a : State}, Kept (hashR σ S) σ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero →
      HI σ S (p.n * 0) false a := fun ⟨k, z⟩ => ⟨k, ⟨[], MlKem.repr_nil z, by simp⟩, nofun⟩
  refine RelCT.mono (pieces_ct hn K₁ K₂ esp xs 0 false hb0 hpc fun c' => ?_)
    (fun a b h => ⟨init h.1, init h.2⟩) fun _ _ h => h
  rw [Nat.zero_add]
  have hk32 : p.n * xs.length < 2 ^ 32 := by omega_using [hk]
  have hdrA : ∀ σ : State, KS σ S → argVal σ (.scr Layout.oHdr) = S + BitVec.ofNat 32 Layout.oHdr := fun σ K => by
    simp only [argVal, K.r4]
  have hdrP : PieceArg (.scr Layout.oHdr) := trivial
  -- the header
  refine kabs_two (src := .scr Layout.oHdr) (len := .imm 2) (pos := .imm (p.n * xs.length)) hdrP.ok
    trivial trivial K₁ K₂ esp
    (by rw [hdrA σ₁ K₁]; exact H₁.hdr) (by rw [hdrA σ₂ K₂]; exact H₂.hdr) (fun _ hk' => argVal_kept hk' hdrP)
    (fun _ _ => rfl) (fun _ _ => by simp only [argVal, Nat.mod_eq_of_lt hk]) (by decide)
    (by rw [hdrA σ₁ K₁, hdrA σ₂ K₂]) ?_
  -- `ctx`
  have hr7 : PieceArg (.reg .r7) := ⟨by decide, by decide⟩
  have hr8 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a →
      argVal a (.reg .r8) = BitVec.ofNat 32 (σ₁.gpr .r8).toNat := fun {σ a} hσ hk' => by
    show a.gpr .r8 = _
    rw [hk'.cs .r8 (by decide) (by decide), ofNat_toNat32]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.r8.symm
  have hret : ∀ {L : Nat} {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L true a →
      argVal a .ret = BitVec.ofNat 32 (L % 136) := fun _ h => ofNat_of_toNat (h.2.2 rfl)
  refine kabs_two (src := .reg .r7) (len := .reg .r8) (pos := .ret) hr7.ok (show Reg.r8 ∉ callRegs by decide)
    trivial K₁ K₂ esp H₁.ctx (by rw [Hp.r8]; exact H₂.ctx) (fun _ hk' => argVal_kept hk' hr7) hr8 hret
    (σ₁.gpr .r8).isLt Hp.r7 ?_
  -- `M`
  have hr5 : PieceArg (.reg .r5) := ⟨by decide, by decide⟩
  have hr6 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a →
      argVal a (.reg .r6) = BitVec.ofNat 32 (σ₁.gpr .r6).toNat := fun {σ a} hσ hk' => by
    show a.gpr .r6 = _
    rw [hk'.cs .r6 (by decide) (by decide), ofNat_toNat32]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.r6.symm
  refine kabs_two (src := .reg .r5) (len := .reg .r6) (pos := .ret) hr5.ok (show Reg.r6 ∉ callRegs by decide)
    trivial K₁ K₂ esp H₁.msg (by rw [Hp.r6]; exact H₂.msg) (fun _ hk' => argVal_kept hk' hr5) hr6 hret
    (σ₁.gpr .r6).isLt Hp.r5 ?_
  -- the padding and the squeeze
  generalize p.n * xs.length + 2 + (σ₁.gpr .r8).toNat + (σ₁.gpr .r6).toNat = L
  have lt : L % 136 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have wpad : ∀ {σ : State}, (σ = σ₁ ∨ σ = σ₂) → KS σ S → ∀ a, HI σ S L true a →
      WP isa (Impl.SlhDsa.Arm.Shake.kpad .ret) a (fun a' => Kept (hashR σ S) σ a') := fun hσ K a ⟨ka, ⟨msg, rm, lm⟩, xa⟩ =>
    WP.mono (kpad_ok (pos := .ret) trivial (K.kept ka) rm (by show (a.gpr .r0).toNat = _; rw [xa rfl, lm]))
      fun a' ⟨k', _⟩ => hkept_trans ka k'
  refine relSeq (kpad_ct (pos := .ret) trivial (S := S) fun a b ⟨ha, hb⟩ =>
      ⟨K₁.kept ha.1, K₂.kept hb.1, by rw [hret (.inl rfl) ha, toNat_ofNat_lt lt]; exact Nat.mod_lt _ (by decide),
        by rw [hret (.inl rfl) ha, hret (.inr rfl) hb], by rw [ha.1.sp, hb.1.sp, esp]⟩)
    (wpad (.inl rfl) K₁) (wpad (.inr rfl) K₂) ?_
  refine ksqz_ct H₁.dstA.ok H₁.len (S := S) fun a b ⟨ha, hb⟩ => ?_
  rw [argVal_kept ha H₁.dstA, argVal_kept hb H₁.dstA]
  exact ⟨K₁.kept ha, K₂.kept hb, H₁.dst.kept ha, H₂.dst.kept hb, Hp.dst, by rw [ha.sp, hb.sp, esp]⟩

end VG.Proof.SlhDsa.Arm.Hash
