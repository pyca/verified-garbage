module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.WotsBase
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: what holds throughout, the prologue, a lane's tree

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsBase.lean`).
`forsPk(scratch = r3, sig = r4, kp = r5)` (`Impl/SlhDsa/PPC64LE/Verify.lean`)
saves the return address and the caller's `r19`–`r27` in frame 2
(`saveRegsAt`), keeps `scratch`, `kp` and `sig` in `r19`–`r21` and computes
the FORS indices (`entry_ok`, from `indices_ok`). Throughout (`FK`), it keeps
those, the callee-saved registers it does not use, the stack pointer, the
permissions, `Env`, the saved registers and the indices, and changes memory
only in `changes p S`. A group's steps write only `gw` (`work`, the lanes `A`
but their `PK.seed` and `a16`, the roots in lane 0 of `B`), which keeps all
of that (`FK.keep`).

The steps of the instructions in the form the proofs use (`Only` and the
value written), each lane's tree `min(t₀ + k, k - 1)` (`treeT_ok`) and its
signature (`treeSig_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame byte_frame env_frame
  regions_scr)

/-! ## Steps -/

theorem _root_.VG.Proof.SlhDsa.PPC64LE.Only.vg {rs : List Reg} {s s' : State} (h : Only rs s s') (r : Reg)
    (hr : r ∉ rs := by decide) : s'.gpr r = s.gpr r := h.gpr r hr

theorem _root_.VG.Proof.X25519.PPC64LE.Rest.vg {rs : List Reg} {s s' : State} (h : Rest rs s s') (r : Reg)
    (hr : r ∉ rs := by decide) : s'.gpr r = s.gpr r := h.gpr r hr

theorem _root_.VG.Proof.SlhDsa.PPC64LE.Only.vcat {rs₁ rs₂ : List Reg} {s₁ s₂ s₃ : State} (h₁ : Only rs₁ s₁ s₂)
    (h₂ : Only rs₂ s₂ s₃) : Only (rs₁ ++ rs₂) s₁ s₃ :=
  (h₁.mono fun _ h => List.mem_append_left _ h).trans (h₂.mono fun _ h => List.mem_append_right _ h)

theorem _root_.VG.Proof.X25519.PPC64LE.Rest.vcat {rs₁ rs₂ : List Reg} {s₁ s₂ s₃ : State} (h₁ : Rest rs₁ s₁ s₂)
    (h₂ : Rest rs₂ s₂ s₃) : Rest (rs₁ ++ rs₂) s₁ s₃ :=
  (h₁.mono fun _ h => List.mem_append_left _ h).trans (h₂.mono fun _ h => List.mem_append_right _ h)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wo_add {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n + s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.add d n m :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_add fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_sub {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n - s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.sub d n m :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_sub fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_mul {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n * s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_mul fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_and {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n &&& s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_and fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_xor {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n ^^^ s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .xor d n m :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_xor fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_li {d : Reg} {imm : Nat} (h : imm < 2 ^ 15)
    (k : ∀ s', Only [d] s s' → s'.gpr d = BitVec.ofNat 64 imm → WP isa (.block is) s' Q) :
    WP isa (.block (.li d imm :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_li h fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_addi {d n : Reg} {imm : Nat} (hn : n ≠ .r0) (h : imm < 2 ^ 15)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n + BitVec.ofNat 64 imm → WP isa (.block is) s' Q) :
    WP isa (.block (.addi d n imm :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_addi hn h fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_subi {d n : Reg} {imm : Nat} (hn : n ≠ .r0) (h : imm ≤ 2 ^ 15)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n - BitVec.ofNat 64 imm → WP isa (.block is) s' Q) :
    WP isa (.block (.subi d n imm :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_subi hn h fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_lsl {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n <<< sh → WP isa (.block is) s' Q) :
    WP isa (.block (.lsl d n sh :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_lsl h fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_lsr {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n >>> sh → WP isa (.block is) s' Q) :
    WP isa (.block (.lsr .d d n sh :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.wp_lsr h fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_or {d n m : Reg} (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n ||| s.gpr m → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .or d n m :: is)) s Q :=
  Blocks.wp_or fun s' u => k s' (Only.ofUpd u) u.gpr

theorem wo_mov {d n : Reg} (hn : n ≠ .r0)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr n → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Thash4.mov d n :: is)) s Q :=
  Blocks.wp_mov hn fun s' u => k s' (Only.ofUpd u) u.gpr

/-- `mulN n r tmp`, with `r` holding `x`. -/
theorem wo_mulN {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {r tmp : Reg} (hrt : r ≠ tmp) {x : Nat}
    (hx : s.gpr r = BitVec.ofNat 64 x)
    (k : ∀ s', Only [r, tmp] s s' → s'.gpr r = BitVec.ofNat 64 (x * n) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.mulN n r tmp ++ is)) s Q :=
  Blocks.mulN_ok hn hrt hx fun s' e g sp m rd wr => k s' ⟨fun g' h => g g' (fun e' => h (by simp [e']))
    (fun e' => h (by simp [e'])), m, rd, wr, sp⟩ e

/-- `copyWords t d₂ sr d₁ w`, followed by `is`. -/
theorem copyW {t sr : Reg} (ht : t ≠ .r7 ∧ t ≠ .r0) (hs : sr ≠ .r7 ∧ sr ≠ .r0) {d₁ d₂ w : Nat}
    (hd₁ : d₁ % 8 = 0) (hd₂ : d₂ % 8 = 0) (hsrc : InRegions (s.rd ++ s.wr) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w))
    (hdst : InRegions s.wr (s.gpr t + BitVec.ofNat 64 d₂) (8 * w))
    (hdis : Region.Disjoint ⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩ ⟨s.gpr sr + BitVec.ofNat 64 d₁, 8 * w⟩)
    (hf₁ : d₁ + 8 * w ≤ 32768) (hf₂ : d₂ + 8 * w ≤ 32768)
    (K : ∀ s', Keep [.r7] s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d₂) (8 * w) = bytesAt s.mem (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.copyWords t d₂ sr d₁ w ++ is)) s Q :=
  WP.block_append (WP.mono (Blocks.copyWords_ok ht hs hd₁ hd₂ hsrc hdst hdis hf₁ hf₂) fun s' c =>
    K s' ⟨fun r hr => c.gpr r (fun e => hr (by simp [e])), c.rd, c.wr, c.sp⟩ c.frame
      (TreeBase.bytesAt_ext c.bytes))

end

/-! ## The parameters -/

/-- The parameters `forsPk` is proved for (`X86_64.FPar`, with `Sz`). -/
structure FP (p : Params) : Prop where
  sz : Sz p
  a1 : 1 ≤ p.a
  a : p.a ≤ 14
  k1 : 1 ≤ p.k
  k : p.k ≤ 35
  md : p.mdLen = (p.k * p.a + 7) / 8
  ka : p.k * p.a ≤ 8 * 61

variable {p : Params}

theorem fp_of (hz : Sz p) (hp : X86_64.ForsCT.P6 p) : FP p := by
  have hmd : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  rcases hp with ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ | ⟨_, ha, hk⟩ <;>
    exact ⟨hz, by omega, by omega, by omega, by omega, hmd, by rw [ha, hk]; decide⟩

theorem FP.n32 (h : FP p) : p.n ≤ 32 := h.sz.n32
theorem FP.n16 (h : FP p) : 16 ≤ p.n := h.sz.n16
theorem FP.n8 (h : FP p) : p.n % 8 = 0 := h.sz.n8
theorem FP.nv (h : FP p) : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := h.sz.nv

theorem FP.pa (h : FP p) : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h.a

theorem FP.kn (h : FP p) : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul h.k h.n32

/-- A tree's leaves, below `2³²`. -/
theorem FP.leaf (h : FP p) {t i : Nat} (ht : t < p.k) (hi : i < 2 ^ p.a) : t * 2 ^ p.a + i < 2 ^ 32 := by
  have : (t + 1) * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by have := h.k; omega) h.pa
  rw [Nat.succ_mul] at this; omega

theorem forsSigLen_eq (p : Params) : p.forsSigLen = p.n * (p.k * (p.a + 1)) := by
  simp only [Params.forsSigLen, Nat.add_comm 1 p.a, Nat.mul_comm _ p.n]

/-- Tree `t`'s nodes in the signature: node `j ≤ a` (0 its private key value). -/
theorem forsSig_le {t : Nat} (ht : t < p.k) {j : Nat} (hj : j ≤ p.a) :
    p.n * (t * (p.a + 1)) + p.n * j + p.n ≤ p.forsSigLen := by
  rw [forsSigLen_eq, ← Nat.mul_add, ← Nat.mul_succ]
  refine Nat.mul_le_mul_left _ ?_
  have : (t + 1) * (p.a + 1) ≤ p.k * (p.a + 1) := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at this; omega

/-! ## The layout -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3216 + 128 * k := rfl
theorem laneB0_eq : Layout.laneB 0 = 3728 := rfl
theorem oFidx_eq : Layout.oFidx = 2048 := rfl
theorem oDigest_eq : Layout.oDigest = 1792 := rfl
theorem oMsg_eq : Layout.oMsg = 1984 := rfl

theorem bytesAt_cat (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, TreeBase.at_add, Nat.add_assoc]

/-- The registers the code saves in frame 2, in its slots. -/
abbrev fsaved : List Reg := Impl.SlhDsa.PPC64LE.Verify.fsaved

/-- Slot `i` of frame 2 as the prologue fills it: the registers `fsaved`, then the return address. -/
def svF (σ : State) (i : Nat) : BitVec 64 := if i < 9 then σ.gpr (fsaved.getD i .r19) else σ.lr

theorem fpro_eq : Impl.SlhDsa.PPC64LE.Verify.fpro =
    Impl.SlhDsa.PPC64LE.saveRegsAt 1280 .r3 fsaved ++
      ([.addi .r19 .r3 0, .addi .r21 .r4 0, .addi .r20 .r5 0] : List Instr) :=
  rfl

/-- The callee-saved registers `forsPk` does not use, which it keeps. -/
abbrev fKR : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r28, .r29, .r30, .r31]

/-- The registers the steps of a group keep. -/
abbrev fBR : List Reg := [.r19, .r20, .r21, .r2, .r14, .r15, .r16, .r17, .r18, .r28, .r29, .r30, .r31]

theorem fKR_fBR : ∀ r ∈ fKR, r ∈ fBR := by decide

/-! ## What holds throughout -/

/-- The entry state `σ`, with `scratch` at `S` and the signature at `sig`. -/
structure Ctx (p : Params) (σ : State) (S sig : Addr) : Prop where
  r3 : σ.gpr .r3 = S
  r4 : σ.gpr .r4 = sig
  R : Regions σ S [⟨sig, p.forsSigLen⟩] ⟨S, 0⟩
  kp : (σ.gpr .r5).toNat < 2 ^ 32

theorem Ctx.scr {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : (⟨S, 65536⟩ : Region) ∈ σ.wr := regions_scr c.R

theorem Ctx.fit {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : S.toNat + 65536 ≤ 2 ^ 64 := c.R.scr_fit

theorem Ctx.sigR {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : (⟨sig, p.forsSigLen⟩ : Region) ∈ σ.rd := by
  rw [c.R.rd_eq]; exact List.mem_singleton_self _

theorem Ctx.sfit {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : sig.toNat + p.forsSigLen ≤ 2 ^ 64 :=
  c.R.rd_fit _ (List.mem_singleton_self _)

theorem Ctx.sss {σ : State} {S sig : Addr} (c : Ctx p σ S sig) : Region.Disjoint ⟨sig, p.forsSigLen⟩ ⟨S, 65536⟩ :=
  c.R.rd_scr _ (List.mem_singleton_self _)

/-- What holds throughout, with `PK.seed` `pk`, the tree's `a16` `a`, the indices `I`. -/
structure FK (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t : State) : Prop where
  r19 : t.gpr .r19 = S
  r20 : t.gpr .r20 = σ.gpr .r5
  r21 : t.gpr .r21 = sig
  kr : ∀ r ∈ fKR, t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  env : Env p t.mem S pk a
  saved : ∀ i < 10, t.mem.readW (at' S (1280 + 8 * i)) 64 = svF σ i
  fidx : ∀ i < p.k, t.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (I i)
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t.mem
  sp_le : t4Stack ≤ σ.sp.toNat
  stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩

theorem FK.spLe {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) : t4Stack ≤ t.sp.toNat := by rw [h.sp]; exact h.sp_le

theorem FK.stkS {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩ := by rw [h.sp]; exact h.stk

/-- What a group's steps write. -/
def tailA (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩

def gw (p : Params) (S sp : Addr) : List Region :=
  ⟨S, workUsed⟩ :: ((List.range 4).map (tailA p S) ++ [below sp t4Stack] ++
    [⟨at' S (Layout.laneB 0 + p.n + 32), p.k * p.n⟩])

theorem tailA_gw (S sp : Addr) {k : Nat} (hk : k < 4) : tailA p S k ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem work_gw (S sp : Addr) : (⟨S, workUsed⟩ : Region) ∈ gw p S sp := List.mem_cons_self

theorem roots_gw (S sp : Addr) : (⟨at' S (Layout.laneB 0 + p.n + 32), p.k * p.n⟩ : Region) ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem stk_gw (S sp : Addr) : below sp t4Stack ∈ gw p S sp :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem gw_changes (hF : FP p) (S sp : Addr) :
    ∀ r ∈ gw p S sp, ∃ R ∈ changes p S ++ [below sp t4Stack], Region.Sub r R := by
  have hn := hF.n32
  have hkn := hF.kn
  intro r hr
  simp only [gw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (⟨k, hk, rfl⟩ | rfl) | rfl
  · exact ⟨_, List.mem_append_left _ (by simp [changes]), fun _ h => h⟩
  · refine ⟨_, List.mem_append_left _ ?_, fun _ h => h⟩
    simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inl (.inr ⟨k, hk, List.mem_cons_self⟩)
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩
  · refine ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, List.mem_append_left _ ?_, ?_⟩
    · simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
      exact .inl (.inr ⟨0, by decide, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    · exact Offset.sub S (by omega) (by simp only [Layout.strideB, laneB0_eq]; omega)

/-- A part of `scratch` past `work`, outside the lanes `A`'s tails and the roots, is outside `gw`. -/
theorem gw_disj (hF : FP p) (S : Addr) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat}
    (h₀ : workUsed ≤ o) (h₁ : o + l ≤ 65536)
    (hA : ∀ k < 4, o + l ≤ 3216 + 128 * k + p.n + 16 ∨ 3216 + 128 * (k + 1) ≤ o)
    (hB : o + l ≤ 3728 + p.n + 32 ∨ 3728 + p.n + 32 + p.k * p.n ≤ o) :
    ∀ r ∈ gw p S sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hF.n32
  have hkn := hF.kn
  intro r hr
  simp only [gw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (⟨k, hk, rfl⟩ | rfl) | rfl
  · have := disj_scr (o := o) (l := l) (o' := 0) (l' := workUsed) S (by omega) h₁ (by simp only [workUsed]; omega)
    simpa using this
  · have := hA k hk
    simp only [tailA, laneA_eq, Layout.strideA]
    exact disj_scr S (by omega) h₁ (by omega)
  · exact (hstk.sub_right (TreeBase.sub_scr S h₁)).symm
  · rw [laneB0_eq]; exact disj_scr S hB h₁ (by omega)

theorem changes_scr (hF : FP p) (S : Addr) : ∀ r ∈ changes p S, Region.Sub r ⟨S, 65536⟩ := by
  have hn := hF.n32
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h) <;> subst h
  · exact Region.sub_prefix (by simp [workUsed])
  all_goals first
    | exact Offset.sub_base S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    | exact Offset.sub_base S (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oVars, Layout.frameLen]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oDigits]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oN, Layout.nodeSlots]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oMsg]; omega)
    | exact Offset.sub_base S (by simp only [Layout.oFidx]; omega)

/-- `Env` past a frame apart from the lanes' `PK.seed` and `a16`. -/
theorem env_keep {m m' : Mem} {S : Addr} {pk a : List Byte} {rs : List Region} (he : Env p m S pk a)
    (hf : Frame rs m m')
    (hd : ∀ k < 4, ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneA k), p.n + 16⟩ r ∧
      Region.Disjoint ⟨at' S (Layout.laneB k), p.n + 16⟩ r) (ht : ∀ r ∈ rs, Region.Disjoint (tabR S) r)
    (hn : p.n ≤ 32) : Env p m' S pk a := by
  have sub : ∀ (o x l : Nat), x + l ≤ p.n + 16 →
      Region.Sub ⟨at' S (o + x), l⟩ ⟨at' S o, p.n + 16⟩ := fun o x l h => by
    rw [← TreeBase.at_add]; exact Offset.sub_base _ h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, (famOf p).tab_frame he.tab hf ht⟩
  · rw [← he.seedA k hk, ← Nat.add_zero (Layout.laneA k)]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).1).sub_left (sub _ 0 p.n (by omega))) (by omega)
  · rw [← he.seedB k hk, ← Nat.add_zero (Layout.laneB k)]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).2).sub_left (sub _ 0 p.n (by omega))) (by omega)
  · rw [← he.adrsA k hk]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).1).sub_left (sub _ p.n 16 (by omega))) (by omega)
  · rw [← he.adrsB k hk]
    exact bytesAt_frame hf (fun r hr => ((hd k hk r hr).2).sub_left (sub _ p.n 16 (by omega))) (by omega)

/-- `gw` keeps `Env`. -/
theorem env_gw (hF : FP p) {m m' : Mem} {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩)
    {pk a : List Byte} (he : Env p m S pk a)
    (hf : Frame (gw p S sp) m m') : Env p m' S pk a := by
  have hn := hF.n32
  have hkn := hF.kn
  refine env_keep he hf (fun k hk r hr => ⟨?_, ?_⟩) (fun r hr => ?_) hn
  rotate_left 2
  · exact gw_disj hF S hstk (o := tabOff) (l := tabLen) (by simp only [workUsed, tabOff]; omega)
      (by simp only [tabOff, tabLen]; omega) (fun j hj => Or.inl (by simp only [tabOff, tabLen]; omega))
      (Or.inl (by simp only [tabOff, tabLen]; omega)) r hr
  · rw [laneA_eq]
    exact gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr
  · simp only [Layout.laneB, Layout.oB, Layout.strideB]
    exact gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr

/-- The saved slots past a frame apart from them. -/
theorem saved_frame {σ : State} {S : Addr} {m m' : Mem} {rs : List Region}
    (h : ∀ i < 10, m.readW (at' S (1280 + 8 * i)) 64 = svF σ i) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S 1280, 80⟩ r) :
    ∀ i < 10, m'.readW (at' S (1280 + 8 * i)) 64 = svF σ i := fun i hi => by
  rw [readW_frame hf fun r hr => (hd r hr).sub_left (by
      rw [← TreeBase.at_add]; exact Offset.sub_base _ (by omega)), h i hi]

/-- `FK` past a step that keeps the registers `fBR`, `sp` and the
permissions, and writes only `gw`. -/
theorem FK.keep' {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t t' : State} (hF : FP p)
    (h : FK p σ S sig pk a I t) (cs : ∀ r ∈ fBR, t'.gpr r = t.gpr r) (hsp : t'.sp = t.sp)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hf : Frame (gw p S σ.sp) t.mem t'.mem) : FK p σ S sig pk a I t' := by
  have hn := hF.n32
  have hkn := hF.kn
  have hk35 := hF.k
  have hstk := h.stk
  refine ⟨by rw [cs .r19 (by decide), h.r19], by rw [cs .r20 (by decide), h.r20], by rw [cs .r21 (by decide), h.r21],
    fun r hr => by rw [cs r (fKR_fBR r hr), h.kr r hr], by rw [hsp, h.sp], by rw [hrd, h.rd], by rw [hwr, h.wr],
    env_gw hF hstk h.env hf, ?_, fun i hi => ?_, ?_, h.sp_le, h.stk⟩
  · exact saved_frame h.saved hf fun r hr =>
      gw_disj hF S hstk (by simp only [workUsed]; omega) (by omega) (fun j hj => by omega) (by omega) r hr
  · rw [readW_frame hf fun r hr => gw_disj hF S hstk (by rw [oFidx_eq]; simp only [workUsed]; omega)
      (by rw [oFidx_eq]; omega) (fun j hj => by rw [oFidx_eq]; omega) (by rw [oFidx_eq]; omega) r hr, h.fidx i hi]
  · exact h.frame.trans (hf.sub (gw_changes hF S σ.sp))

/-- `FK` past a step that writes only `gw` and the registers `rs`, none of `fBR`. -/
theorem FK.keep {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t t' : State} (hF : FP p)
    (h : FK p σ S sig pk a I t) {rs : List Reg} (hk : Keep rs t t') (hn : ∀ r ∈ fBR, r ∉ rs)
    (hf : Frame (gw p S σ.sp) t.mem t'.mem) : FK p σ S sig pk a I t' :=
  h.keep' hF (fun r hr => hk.gpr r (hn r hr)) hk.sp hk.rd hk.wr hf

/-- The signature's bytes are the entry's. -/
theorem FK.sig {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State} (hF : FP p)
    (c : Ctx p σ S sig) (h : FK p σ S sig pk a I t) {o l : Nat} (hol : o + l ≤ p.forsSigLen) :
    bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l :=
  bytesAt_frame h.frame (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact (c.sss.sub_left (Offset.sub_base sig hol)).sub_right (changes_scr hF S r hr)
      · simp only [List.mem_singleton] at hr; subst hr
        exact ((c.R.stk_rd _ (List.mem_singleton_self _)).sub_right (Offset.sub_base sig hol)).symm)
    (by have := c.sfit; omega)

/-! ## The indices -/

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a ≤ 14) :
    ((((BitVec.ofNat 64 x₀.toNat <<< 16) ||| (BitVec.ofNat 64 x₁.toNat <<< 8)) ||| BitVec.ofNat 64 x₂.toNat) >>> sh) &&&
        BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a - 1 < 2 ^ 16 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha; omega
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      have : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
      omega)]

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- Index `t`: its value to `oFidx + 8t`; only `r9` and `r10` change. -/
theorem index_ok {S : Addr} {a t : Nat} {u : State} (ha : a ≤ 14) (ht : t * a / 8 + 3 ≤ 64) (ht' : t < 40)
    (h19 : u.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.index a t)) u fun u' =>
      Keep [.r9, .r10] u u' ∧ u'.mem.readW (at' S (Layout.oFidx + 8 * t)) 64 = BitVec.ofNat 64 (ixv u.mem S a t) ∧
      Frame [⟨at' S (Layout.oFidx + 8 * t), 8⟩] u.mem u'.mem := by
  have eD : Layout.oDigest = 1792 := rfl
  have eF : Layout.oFidx = 2048 := rfl
  have hq := Nat.mod_lt (t * a) (show 0 < 8 by decide)
  have h2a : 2 ^ a - 1 < 2 ^ 15 := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha; omega
  simp only [Impl.SlhDsa.PPC64LE.Fors.index]
  refine VG.Proof.X25519.PPC64LE.wp_lbz (a := at' S (Layout.oDigest + t * a / 8)) (by decide) (by rw [eD]; omega)
    (by rw [h19]) (in_scr' hw (by rw [eD]; omega)) fun u₁ e₁ => wo_lsl (by decide) fun u₂ o₂ e₂ => ?_
  refine VG.Proof.X25519.PPC64LE.wp_lbz (a := at' S (Layout.oDigest + t * a / 8 + 1)) (by decide) (by rw [eD]; omega)
    (by rw [o₂.vg .r19, e₁.other _ (by decide), h19])
    (by rw [o₂.rd, o₂.wr, e₁.rd, e₁.wr]; exact in_scr' hw (by rw [eD]; omega)) fun u₃ e₃ => ?_
  refine wo_lsl (by decide) fun u₄ o₄ e₄ => wo_or fun u₅ o₅ e₅ => ?_
  refine VG.Proof.X25519.PPC64LE.wp_lbz (a := at' S (Layout.oDigest + t * a / 8 + 2)) (by decide) (by rw [eD]; omega)
    (by rw [o₅.vg .r19, o₄.vg .r19, e₃.other _ (by decide), o₂.vg .r19, e₁.other _ (by decide), h19])
    (by rw [o₅.rd, o₅.wr, o₄.rd, o₄.wr, e₃.rd, e₃.wr, o₂.rd, o₂.wr, e₁.rd, e₁.wr]
        exact in_scr' hw (by rw [eD]; omega)) fun u₆ e₆ => ?_
  refine wo_or fun u₇ o₇ e₇ => wo_lsr (by omega) fun u₈ o₈ e₈ => wo_li h2a fun u₉ o₉ e₉ =>
    wo_and fun u₁₀ o₁₀ e₁₀ => ?_
  have h19₁₀ : u₁₀.gpr .r19 = S := by
    rw [o₁₀.vg .r19, o₉.vg .r19, o₈.vg .r19, o₇.vg .r19, e₆.other _ (by decide), o₅.vg .r19, o₄.vg .r19,
      e₃.other _ (by decide), o₂.vg .r19, e₁.other _ (by decide), h19]
  have hm : u₁₀.mem = u.mem := by
    rw [o₁₀.mem, o₉.mem, o₈.mem, o₇.mem, e₆.mem, o₅.mem, o₄.mem, e₃.mem, o₂.mem, e₁.mem]
  refine Blocks.wp_std (a := at' S (Layout.oFidx + 8 * t)) (by decide) ⟨by rw [eF]; omega, by rw [eF]; omega⟩
    (by rw [h19₁₀])
    (by rw [o₁₀.wr, o₉.wr, o₈.wr, o₇.wr, e₆.wr, o₅.wr, o₄.wr, e₃.wr, o₂.wr, e₁.wr]
        exact in_scr hw (by rw [eF]; omega)) fun u' m' => WP.block_nil ?_
  have hx9 : u₁₀.gpr .r9 = BitVec.ofNat 64 (ixv u.mem S a t) := by
    rw [e₁₀, e₉, o₉.vg .r9, e₈, e₇, e₆.gpr, e₆.other .r9 (by decide), e₅, e₄, o₄.vg .r9, e₃.gpr,
      e₃.other .r9 (by decide), e₂, e₁.gpr, o₅.mem, o₄.mem, e₃.mem, o₂.mem, e₁.mem, idx_val _ _ _ ha]
  have O : Only [.r9, .r10] u u₁₀ :=
    ((((((((((Only.ofUpd e₁).mono (by decide)).trans (o₂.mono (by decide))).trans
      ((Only.ofUpd e₃).mono (by decide))).trans (o₄.mono (by decide))).trans (o₅.mono (by decide))).trans
      ((Only.ofUpd e₆).mono (by decide))).trans (o₇.mono (by decide))).trans (o₈.mono (by decide))).trans
      (o₉.mono (by decide))).trans (o₁₀.mono (by decide))
  refine ⟨O.keep.trans (m'.rest _), by rw [m'.mem, Mem.readW_writeW_self64, hx9], ?_⟩
  rw [m'.mem, hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

/-- The blocks of a `flatMap` over `range K` followed by `is`, one at a time. -/
theorem wp_flatRange {f : Nat → List Instr} {P : Nat → State → Prop} {Q : State → Prop} :
    ∀ (K : Nat) {s : State} {is : List Instr}, P 0 s →
      (∀ j < K, ∀ t (is' : List Instr), P j t → (∀ t', P (j + 1) t' → WP isa (.block is') t' Q) →
        WP isa (.block (f j ++ is')) t Q) →
      (∀ t, P K t → WP isa (.block is) t Q) →
      WP isa (.block ((List.range K).flatMap f ++ is)) s Q
  | 0, _, _, h0, _, k => by simpa using k _ h0
  | K + 1, _, is, h0, hs, k => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact wp_flatRange K h0 (fun j hj => hs j (by omega)) fun t ht => hs K (by omega) t is ht k

/-- What the indices block leaves, from `u`. -/
structure IxPost (S : Addr) (a k : Nat) (u v : State) : Prop where
  keep : Keep [.r9, .r10] u v
  idx : ∀ i < k, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)
  frame : Frame [⟨at' S Layout.oFidx, 8 * k⟩] u.mem v.mem

/-- The block of the indices: all `k`. -/
theorem indices_ok {S : Addr} {a k : Nat} {u : State} {is : List Instr} {Q : State → Prop} (ha : a ≤ 14) (hk : k ≤ 40)
    (hka : k * a ≤ 8 * 61) (h19 : u.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (K : ∀ v, IxPost S a k u v → WP isa (.block is) v Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.indices a k ++ is)) u Q := by
  have eF : Layout.oFidx = 2048 := rfl
  have eD : Layout.oDigest = 1792 := rfl
  let P : Nat → State → Prop := fun c v => Keep [.r9, .r10] u v ∧
    (∀ i < c, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
    Frame [⟨at' S Layout.oFidx, 8 * c⟩] u.mem v.mem
  unfold Impl.SlhDsa.PPC64LE.Fors.indices
  refine wp_flatRange (P := P) k ⟨Rest.refl _ _, fun _ h => absurd h (by omega), Frame.refl _ _⟩
    (fun c hc v is' ⟨g, fi, f⟩ k' => ?_) fun v ⟨g, fi, f⟩ => K v ⟨g, fi, f⟩
  have hca : c * a / 8 + 3 ≤ 64 := by
    have := Nat.mul_le_mul_right a (show c ≤ k by omega); omega
  refine WP.block_append (WP.mono (index_ok (S := S) ha hca (by omega) (by rw [g.vg .r19, h19])
    (by rw [g.wr]; exact hw)) fun v' ⟨g', e', f'⟩ => k' v' ?_)
  have hkd : ∀ q, q < Layout.oFidx → v.mem (at' S q) = u.mem (at' S q) := fun q hq =>
    byte_frame f fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by omega) (by rw [eF] at hq; omega) (by rw [eF]; omega)
  have hix : ixv v.mem S a c = ixv u.mem S a c := by
    simp only [ixv]
    rw [hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega)]
  refine ⟨g.trans g', fun i hi => ?_, ?_⟩
  · by_cases e : i = c
    · subst e; rw [e', hix]
    · rw [← fi i (by omega)]
      exact readW_frame f' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by rw [eF]; omega) (by rw [eF]; omega)
  · exact (f.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩).trans (f'.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩)

/-! ## The prologue -/

/-- The indices, from the digest's bytes at the entry. -/
abbrev Ix (p : Params) (m : Mem) (S : Addr) : Nat → Nat := ixv m S p.a

theorem ix_lt (m : Mem) (S : Addr) (t : Nat) : Ix p m S t < 2 ^ p.a := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fsaved_get : ∀ i (h : i < 9), fsaved[i]'h = fsaved.getD i .r19 := by decide

theorem entry_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    (hE : Env p σ.mem S pk a) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.fpro ++ Impl.SlhDsa.PPC64LE.Fors.indices p.a p.k ++
      ([.li .r22 0] : List Instr))) σ fun t =>
      FK p σ S sig pk a (Ix p σ.mem S) t ∧ t.gpr .r22 = BitVec.ofNat 64 0 := by
  have hn32 := hF.n32
  have hwS := c.scr
  have hS := c.r3
  rw [fpro_eq, List.append_assoc, List.append_assoc]
  refine saveRegsAt_ok (b := .r3) (o := 1280) (rs := fsaved) (by decide) ⟨by decide, by decide⟩ (by decide)
    (by rw [hS]; exact in_scr hwS (by decide)) fun t₀ k₀ lr₀ sv₀ f₀ => ?_
  rw [hS] at lr₀ sv₀ f₀
  have f₁' : Frame [⟨at' S 1280, 80⟩] σ.mem t₀.mem := f₀
  have hsv : ∀ i < 10, t₀.mem.readW (at' S (1280 + 8 * i)) 64 = svF σ i := fun i hi => by
    by_cases h9 : i < 9
    · rw [sv₀ i h9, svF, ite_eq_left h9, fsaved_get i h9]
    · have : i = 9 := by omega
      subst this; rw [svF, ite_eq_right (by decide)]; exact lr₀
  simp only [List.cons_append, List.nil_append]
  refine wo_addi (by decide) (by decide) fun t₁ o₁ e₁ => wo_addi (by decide) (by decide) fun t₂ o₂ e₂ =>
    wo_addi (by decide) (by decide) fun t₃ o₃ e₃ => ?_
  have h19 : t₃.gpr .r19 = S := by rw [o₃.vg .r19, o₂.vg .r19, e₁, BitVec.add_zero, k₀.vg .r3]; exact hS
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [o₃.wr, o₂.wr, o₁.wr, k₀.wr]; exact hwS
  have hm₃ : t₃.mem = t₀.mem := by rw [o₃.mem, o₂.mem, o₁.mem]
  refine indices_ok hF.a (by have := hF.k; omega) hF.ka h19 hw₃ fun t₄ ix => ?_
  refine wo_li (by decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  have hfi : Frame [⟨at' S Layout.oFidx, 8 * p.k⟩] t₀.mem t₅.mem := by rw [o₅.mem, ← hm₃]; exact ix.frame
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 1280 ∨ 1360 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 1280, 80⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h₁ h₂ (by omega)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oFidx ∨ Layout.oFidx + 8 * p.k ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oFidx, 8 * p.k⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [oFidx_eq]; have := hF.k; omega)
  have hF₅ : Frame ([(⟨at' S 1280, 80⟩ : Region)] ++ [⟨at' S Layout.oFidx, 8 * p.k⟩]) σ.mem t₅.mem :=
    (f₁'.mono fun r hr => List.mem_append_left _ hr).trans (hfi.mono fun r hr => List.mem_append_right _ hr)
  have hix : ∀ i < p.k, Ix p t₃.mem S i = Ix p σ.mem S i := fun i hi => by
    have hia : i * p.a / 8 + 3 ≤ 64 := by
      have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega)
      have := hF.ka; rw [Nat.succ_mul] at *; omega
    have kb : ∀ x, x < 3 → t₀.mem (at' S (Layout.oDigest + i * p.a / 8 + x)) =
        σ.mem (at' S (Layout.oDigest + i * p.a / 8 + x)) := fun x hx =>
      byte_frame f₁' (hd₁ (by rw [oDigest_eq]; omega) (by rw [oDigest_eq]; omega))
    simp only [Ix, ixv, hm₃]
    rw [show Layout.oDigest + i * p.a / 8 = Layout.oDigest + i * p.a / 8 + 0 from rfl, kb 0 (by decide),
      kb 1 (by decide), kb 2 (by decide)]
  have hkeep : ∀ {o l : Nat}, (1360 ≤ o ∧ o + l ≤ Layout.oFidx) ∨ (Layout.oFidx + 8 * p.k ≤ o ∧ o + l ≤ 65536) ∨
      o + l ≤ 1280 →
      ∀ r ∈ [(⟨at' S 1280, 80⟩ : Region)] ++ [⟨at' S Layout.oFidx, 8 * p.k⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l ho r hr
    rw [oFidx_eq] at ho
    rcases List.mem_append.mp hr with hr | hr
    · exact hd₁ (by omega) (by omega) r hr
    · exact hd₂ (by rw [oFidx_eq]; omega) (by omega) r hr
  have nk : ∀ r ∈ fKR, r ∉ [Reg.r22] ∧ r ∉ [Reg.r9, .r10] ∧ r ∉ [Reg.r20] ∧ r ∉ [Reg.r21] ∧ r ∉ [Reg.r19] ∧
      r ∉ [Reg.r0] := by decide
  refine ⟨⟨?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, c.R.sp_le, c.R.stk_scr⟩, ?_⟩
  · rw [o₅.vg .r19, ix.keep.vg .r19, h19]
  · rw [o₅.vg .r20, ix.keep.vg .r20, e₃, BitVec.add_zero, o₂.vg .r5, o₁.vg .r5, k₀.vg .r5]
  · rw [o₅.vg .r21, ix.keep.vg .r21, o₃.vg .r21, e₂, BitVec.add_zero, o₁.vg .r4, k₀.vg .r4]; exact c.r4
  · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := nk r hr
    rw [o₅.gpr r n₁, ix.keep.gpr r n₂, o₃.gpr r n₃, o₂.gpr r n₄, o₁.gpr r n₅, k₀.gpr r n₆]
  · rw [o₅.sp, ix.keep.sp, o₃.sp, o₂.sp, o₁.sp, k₀.sp]
  · rw [o₅.rd, ix.keep.rd, o₃.rd, o₂.rd, o₁.rd, k₀.rd]
  · rw [o₅.wr, ix.keep.wr, o₃.wr, o₂.wr, o₁.wr, k₀.wr]
  · have hk35 := hF.k
    exact env_frame hn32 hE hF₅ fun ho₁ ho₂ => hkeep (.inr (.inl ⟨by rw [oFidx_eq]; simp only [tabOff] at ho₁; omega,
      by simp only [Layout.oN] at ho₂; omega⟩))
  · exact saved_frame hsv hfi fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by rw [oFidx_eq]; omega) (by omega) (by rw [oFidx_eq]; have := hF.k; omega)
  · rw [o₅.mem, ix.idx i hi]; exact congrArg _ (hix i hi)
  · refine hF₅.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp [Layout.oVars]) (by simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oFidx, 320⟩, List.mem_append_left _ (by simp [changes]),
        Region.sub_prefix (by have := hF.k; omega)⟩
  · rw [e₅]

/-! ## Arithmetic -/

theorem lt_bit {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 = BitVec.ofNat 64 (if a < b then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  split
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - (b - a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e]
    show _ = 1
    omega
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
      rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    show _ = 0
    omega

theorem neg_bit (q : Prop) [Decidable q] :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 (if q then 1 else 0)) = if q then BitVec.allOnes 64 else 0 := by
  by_cases h : q <;> simp [h] <;> decide

/-- `c₀ - ((c₀ - L) & mask)`, `mask` all ones iff `c₀ > L`. -/
theorem clamp_eq {c₀ L : Nat} (hc : c₀ < 2 ^ 62) (hL : L < 2 ^ 62) :
    BitVec.ofNat 64 c₀ - ((BitVec.ofNat 64 c₀ - BitVec.ofNat 64 L) &&&
      (BitVec.ofNat 64 0 - (BitVec.ofNat 64 L - BitVec.ofNat 64 c₀) >>> 63)) = BitVec.ofNat 64 (min c₀ L) := by
  rw [lt_bit (by omega) (by omega), neg_bit]
  by_cases h : L < c₀
  · simp only [h, ↓reduceIte, BitVec.and_allOnes]
    rw [Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp [h]
    rw [Nat.min_eq_left (by omega)]

/-! ## A lane's tree and its signature -/

/-- Lane `k`'s tree in the group from `t₀`. -/
abbrev tOf (p : Params) (t₀ k' : Nat) : Nat := min (t₀ + k') (p.k - 1)

/-- Tree `t`'s private key value's offset in the signature. -/
abbrev sigOff (p : Params) (t : Nat) : Nat := p.n * (t * (p.a + 1))

theorem tOf_lt (hF : FP p) (t₀ k' : Nat) : tOf p t₀ k' < p.k := by have := hF.k1; simp only [tOf]; omega

theorem treeT_ok (hF : FP p) {k' t₀ : Nat} (hk' : k' < 4) (ht : t₀ < 2 ^ 32) {s : State}
    (h22 : s.gpr .r22 = BitVec.ofNat 64 t₀) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Only [.r10, .r8, .r7, .r6] s s' → s'.gpr .r10 = BitVec.ofNat 64 (tOf p t₀ k') →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.treeT p k' ++ is)) s Q := by
  have hk := hF.k
  simp only [Impl.SlhDsa.PPC64LE.Verify.treeT, List.append_assoc, List.cons_append, List.nil_append]
  refine wo_addi (by decide) (by omega) fun s₁ o₁ e₁ => movV_ok (by omega) fun s₂ o₂ e₂ => ?_
  refine wo_sub fun s₃ o₃ e₃ => wo_lsr (by decide) fun s₄ o₄ e₄ =>
    wo_subi (by decide) (by omega) fun s₅ o₅ e₅ => wo_li (by decide) fun s₆ o₆ e₆ =>
    wo_sub fun s₇ o₇ e₇ => wo_and fun s₈ o₈ e₈ => wo_sub fun s₉ o₉ e₉ => ?_
  have v₁ : s₂.gpr .r10 = BitVec.ofNat 64 (t₀ + k') := by rw [o₂.vg .r10, e₁, h22, BitVec.ofNat_add]
  have v₄ : s₄.gpr .r10 = BitVec.ofNat 64 (t₀ + k') := by rw [o₄.vg .r10, o₃.vg .r10, v₁]
  have r10_8 : s₈.gpr .r10 = BitVec.ofNat 64 (t₀ + k') := by
    rw [o₈.vg .r10, o₇.vg .r10, o₆.vg .r10, o₅.vg .r10, v₄]
  have r8_4 : s₄.gpr .r8 = (BitVec.ofNat 64 (p.k - 1) - BitVec.ofNat 64 (t₀ + k')) >>> 63 := by
    rw [e₄, e₃, e₂, v₁]
  have r6_7 : s₇.gpr .r6 = BitVec.ofNat 64 0 - (BitVec.ofNat 64 (p.k - 1) - BitVec.ofNat 64 (t₀ + k')) >>> 63 := by
    rw [e₇, e₆, o₆.vg .r8, o₅.vg .r8, r8_4]
  have r7_7 : s₇.gpr .r7 = BitVec.ofNat 64 (t₀ + k') - BitVec.ofNat 64 (p.k - 1) := by
    rw [o₇.vg .r7, o₆.vg .r7, e₅, v₄]
  refine K s₉ ((o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat (o₅.vcat (o₆.vcat (o₇.vcat (o₈.vcat o₉)))))))).mono (by decide)) ?_
  rw [e₉, e₈, r10_8, r6_7, r7_7]
  exact clamp_eq (c₀ := t₀ + k') (L := p.k - 1) (by omega) (by omega)

theorem treeSig_ok {t : Nat} (hF : FP p) {s : State} {sig : Addr}
    (h10 : s.gpr .r10 = BitVec.ofNat 64 t) (h21 : s.gpr .r21 = sig) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Only [.r8, .r12] s s' → s'.gpr .r12 = sig + BitVec.ofNat 64 (sigOff p t) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.treeSig p ++ is)) s Q := by
  have hn := hF.n32
  have ha := hF.a
  have han : (p.a + 1) * p.n ≤ 15 * 32 := Nat.mul_le_mul (by omega) hn
  simp only [Impl.SlhDsa.PPC64LE.Verify.treeSig, List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok (by omega) fun s₁ o₁ e₁ => wo_mul fun s₂ o₂ e₂ =>
    wo_add fun s₃ o₃ e₃ => K s₃ ((o₁.vcat (o₂.vcat o₃)).mono (by decide)) ?_
  rw [e₃, o₂.vg .r21, o₁.vg .r21, h21, e₂, o₁.vg .r10, h10, e₁, BitVec.ofNat_mul_ofNat, BitVec.add_comm, sigOff,
    Nat.mul_comm (p.a + 1) p.n, Nat.mul_left_comm]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
