module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ8
meta import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ8
public import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample8
meta import VerifiedGarbage.Proof.MlKem.X86_64.Sample8
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.CallLay

/-!
# ML-KEM on x86-64: decapsulation with eight Keccak states

Correctness (`kemDecapsJ8_correct`) and constant time (`kemDecapsJ8_ct`) of
`kemDecapsJ8`, and the decapsulation of each implementation (`decapsSel_verified`).

What holds between two pieces of the code is a number of entries of `Â` and a
list of facts (`DjP16.Fact`), each about a region of `scratch` (`DjP16.St`). A piece's
lemma (`DjP16.Pc`) says which facts it takes to which, and that it leaks only
public values; that it keeps the others is a check of the layout (`DjP16.kp`),
evaluated for each parameter set (`DjP16.D8Wf`). Two runs for keys with the same `ρ`
have the same seeds of `Â`, the only values the code branches on.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt keccakF)

/-! ## The calls -/

section
open S8 (SqX Sq3 B0 KO laneS spA squeezeJ8K FnOk prfJK)
variable {rbs wbs : List (Reg × Nat)}

/-- What `squeezeJ16` writes. -/
abbrev sqjW (oz os : Nat) : List (Ptr × Nat) := [(sc oz, 4384), (sc (oz + 8192), 4384), (sc os, 608)]

/-- The checks of `squeezeJ16`. -/
def sqjChk (bs wbs : List (Reg × Nat)) (oz os : Nat) : Bool :=
  wrOk bs wbs (sc oz) 4384 && wrOk bs wbs (sc (oz + 8192)) 4384 && sepB bs (sc oz) 4384 (sc (oz + 8192)) 4384 &&
    (wrOk bs wbs (sc os) 608 && sepB bs (sc os) 608 (sc oz) 4384 && sepB bs (sc os) 608 (sc (oz + 8192)) 4384)

/-- What `squeezeJ16` needs of the regions. -/
structure SqJ (oz os : Nat) (s : State) : Prop where
  oA : oz < 2 ^ 31
  oB : oz + 8192 < 2 ^ 31
  oS : os < 2 ^ 31
  ab : Region.Disjoint ⟨pa s (sc oz), 4384⟩ ⟨pa s (sc (oz + 8192)), 4384⟩
  sa : Region.Disjoint ⟨pa s (sc os), 608⟩ ⟨pa s (sc oz), 4384⟩
  sb : Region.Disjoint ⟨pa s (sc os), 608⟩ ⟨pa s (sc (oz + 8192)), 4384⟩
  kA : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc oz), 4384⟩
  kB : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc (oz + 8192)), 4384⟩
  kS : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc os), 608⟩
  c : Covers ([] ++ [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩]) (s.rd ++ s.wr)
  w : Covers [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩] s.wr

theorem SqJ.of {s : State} (L : Lay rbs wbs s) {oz os : Nat} (hc : sqjChk (rbs ++ wbs) wbs oz os = true) : SqJ oz os s := by
  simp only [sqjChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨oA, rA⟩, wA⟩, ⟨oB, rB⟩, wB⟩, ab⟩, ⟨⟨⟨oS, rS⟩, wS⟩, sa⟩, sb⟩ := hc
  exact ⟨oA, oB, oS, L.disj ab, L.disj sa, L.disj sb, L.stkD rA, L.stkD rB, L.stkD rS,
    covers_cons (L.cR rA) (covers_cons (L.cR rB) (covers_cons (L.cR rS) covers_nil)),
    covers_cons (L.cW wA) (covers_cons (L.cW wB) (covers_cons (L.cW wS) covers_nil))⟩

theorem sqJPre {K oz os : Nat} (hK : K ≤ 4) {s s1 : State} (h : SqJ oz os s) {BA BB : Nat → List Byte} (qa : SqX K s.mem (pa s (sc oz)) BA 0 0)
    (qb : Sq3 s.mem (pa s (sc (oz + 8192))) BB 0)
    (hv : s1.gpr .rdi = pa s (sc oz) ∧ s1.gpr .rsi = pa s (sc (oz + 8192)) ∧ s1.gpr .rdx = pa s (sc os)) (hm : s1.mem = s.mem)
    (k : Keep argRegs s s1) :
    (squeezeJ8K K BA BB).pre (s1.callEntry.withRegions []
      [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩]) := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  have d1 := h.kA
  have d2 := h.kB
  have d3 := h.kS
  rw [← hsp] at d1 d2 d3
  simp only [squeezeJ8K, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    hv.1, hv.2.1, hv.2.2]
  exact ⟨trivial, trivial, h.ab, ⟨ret_disj s1 d1, ret_disj s1 d2, ret_disj s1 d3, stk_disj8 s1 d1, stk_disj8 s1 d2, stk_disj8 s1 d3⟩, ⟨h.sa, h.sb⟩,
    ce_sq s1 hK (by decide) d1 (by rw [hm]; exact qa), ce_sq s1 (by decide) (by decide) d2 (by rw [hm]; exact qb)⟩

/-- The sponge after writes elsewhere. -/
theorem spA_frame {m m' : Mem} {M : Addr} {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨M, 608⟩ r) {n : Nat} (hn : n ≤ 3) :
    spA m' M n = spA m M n := by
  unfold spA
  rw [S8.stateAt_frame hf fun r hr => (hd r hr).sub_left (Region.sub_prefix (by decide))]
  exact EkF.habs_congr _ n fun j hj => VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hj, hn]))) (by decide)

theorem squeezeJ16_ok {K oz os : Nat} (hK : K ≤ 4) {s : State} (h : SqJ oz os s) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34)
    (hB : ∀ k, (BB k).length = 34) (qa : SqX K s.mem (pa s (sc oz)) BA 0 0) (qb : Sq3 s.mem (pa s (sc (oz + 8192))) BB 0) :
    WP isa (squeezeJ16 oz os) s fun s' => PPost s s' (sqjW oz os) ∧
      (SqX K s'.mem (pa s' (sc oz)) BA 3 3 ∧ Sq3 s'.mem (pa s' (sc (oz + 8192))) BB 3) ∧
      B0 s'.mem (pa s' (sc oz)) (laneS s.mem (pa s (sc oz)) 3) ∧ stateAt s'.mem (pa s' (sc os)) = spA s.mem (pa s (sc os)) 3 := by
  have F := S8.squeezeJ8_fn hK hA hB
  refine WP.mono (glueCall_ok F.ok F.nosp F.depth_le (s8Glue_ok oz (oz + 8192) os h.oA h.oB h.oS s)
    (fun s1 hv hm k => sqJPre hK h qa qb hv hm k) h.c h.w) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  rw [hP.pa rbx_cs, hP.pa rbx_cs, hP.pa rbx_cs]
  simp only [squeezeJ8K, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), hV.1, hV.2.1, hV.2.2, hm₂] at hq
  rw [S8.laneS_frame (by decide) (ce_frame s1) (by simpa [hsp] using h.kA.symm),
    spA_frame (ce_frame s1) (by simpa [hsp] using h.kS.symm) (Nat.le_refl _), hm] at hq
  exact hq

theorem squeezeJ16_tr {K oz os : Nat} (hK : K ≤ 4) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    RelCT isa (fun x y => (SqJ oz os x ∧ SqX K x.mem (pa x (sc oz)) BA 0 0 ∧ Sq3 x.mem (pa x (sc (oz + 8192))) BB 0) ∧
        (SqJ oz os y ∧ SqX K y.mem (pa y (sc oz)) BA 0 0 ∧ Sq3 y.mem (pa y (sc (oz + 8192))) BB 0) ∧
        x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (squeezeJ16 oz os) fun _ _ => True := by
  have F := S8.squeezeJ8_fn hK hA hB
  refine glueCall_tr F.ok F.ct (block_nomem_tr (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨⟨hx, _⟩, ⟨hy, _⟩, _⟩ => ⟨s8Glue_ok oz (oz + 8192) os hx.oA hx.oB hx.oS x, s8Glue_ok oz (oz + 8192) os hy.oA hy.oB hy.oS y⟩) ?_
  rintro x y x1 y1 ⟨⟨hx, ax, bx⟩, ⟨hy, ay, byy⟩, e1, e2⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, sqJPre hK hx ax bx hv1 hm1 k1, sqJPre hK hy ay byy hv2 hm2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
    by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c, by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e2]⟩
  simp only [squeezeJ8K, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2,
    pa, e1, hs1, hs2, e2, and_self]

/-- The outputs of `PRF₂(sg, ·)` in the buffers at `P`: the `3 i + k`-th is the `i`-th of state `k`. -/
def PJ9 (m : Mem) (P : Addr) (sg : List Byte) : Prop :=
  ∀ i < 3, ∀ k < 3, bytesAt m (P + BitVec.ofNat 64 (Sample4.oBuf + 504 * k + 168 * i)) 128 = prf 2 sg (BitVec.ofNat 8 (3 * i + k))

theorem prfJAt_ok {oa oz : Nat} {s : State} (h : S4H16 oa oz s) :
    WP isa (prfJAt oa oz) s fun s' => PPost s s' (halfW oa oz) ∧
      stateAt s'.mem (pa s' (sc oz) + BitVec.ofNat 64 Sample4.oHS) = spA s.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oHS) 3 ∧
      PJ9 s'.mem (pa s' (sc oz)) (bytesAt s.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oPJ) 32) := by
  refine WP.mono (glueCall_ok (k := prfJK) S8.prfJ_fn.ok S8.prfJ_fn.nosp S8.prfJ_fn.depth_le (s8Glue_ok 0 oa oz (by decide) h.offA h.offZ s)
    (fun s1 hv _ k => s4_16Pre h hv k) h.c h.w) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  rw [hP.pa rbx_cs]
  simp only [prfJK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), hV.2.2, hm₂] at hq
  rw [spA_frame (ce_frame s1) (by
      simpa [hsp] using h.kZ.symm.sub_left (Offset.sub_base _ (by decide))) (Nat.le_refl _),
    ce_bytesAt s1 (n := 32) (by decide) (by rw [hsp]; exact h.kZ.sub_right (Offset.sub_base _ (by decide))), hm] at hq
  exact hq

theorem prfJAt_tr {oa oz : Nat} :
    RelCT isa (fun x y => S4H16 oa oz x ∧ S4H16 oa oz y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp)
      (prfJAt oa oz) fun _ _ => True := by
  refine glueCall_tr S8.prfJ_fn.ok S8.prfJ_fn.ct (block_nomem_tr (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨hx, hy, _⟩ => ⟨s8Glue_ok 0 oa oz (by decide) hx.offA hx.offZ x, s8Glue_ok 0 oa oz (by decide) hy.offA hy.offZ y⟩) ?_
  rintro x y x1 y1 ⟨hx, hy, e1, e2⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, s4_16Pre hx hv1 k1, s4_16Pre hy hv2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
    by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c, by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e2]⟩
  simp only [prfJK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2,
    pa, e1, hs1, hs2, e2, and_self]

/-- `(K, r)` from the first block of the padded `b`. -/
theorem B0.ko {m : Mem} {P : Addr} {b : List Byte} (hb : b.length = 64) (h : B0 m P (SH.Pg b)) :
    bytesAt m (P + BitVec.ofNat 64 (Sample4.oBuf + 504 * 3)) 64 = (Spec.MlKem.G b).1 ++ (Spec.MlKem.G b).2 := by
  have e := SH.bytes_G (m := m) (p := P + BitVec.ofNat 64 (Sample4.oBuf + 504 * 3)) hb fun j hj => by
    rw [Offset.add_add]; exact h j (by omega_using [hj])
  exact (VG.Proof.MlKem.bytesAt_add _ _ 32 32).trans (by rw [e.1]; exact congrArg _ e.2)

end

/-! ## What holds between the pieces -/

namespace DjP16

open VG.Proof.MlKem.X86_64.Decaps (DC DM dcDk dcC dcEk dcM' dcG dcKb dcR dcW dcB dcB_bases dcChk DcWfB slice_of R dc_lrel rho_pub)
open VG.Proof.MlKem.HSponge (hstate)
open VG.Proof.MlKem.X86_64.EkF (blk Partial hbE habs_blk habs_congr)
open VG.Impl.MlKem.X86_64.Encaps (nb)
open VG.Impl.MlKem.X86_64.Encaps16 (oHS oHB hzero)
open VG.Impl.MlKem.X86_64.DecapsJ16 (jLen jblk)
open VG.Impl.MlKem.X86_64.DecapsJ8 (kJ)
open VG.Impl.MlKem.X86_64.Top16 (aP rP)
open DjF16 (JbWf jblk_ok blocksJ_eq zcE zcE_length)
open S8 (SqX Sq3 B0 laneS spA)

/-- A fact about the `n` bytes at `p`, kept by writes elsewhere. -/
structure Fact where
  p : Ptr
  n : Nat
  P : Mem → Addr → Prop
  keep : ∀ {rs : List Region} {m m' : Mem} {A : Addr}, Frame rs m m' → (∀ r ∈ rs, Region.Disjoint ⟨A, n⟩ r) → n ≤ 2 ^ 64 → P m A → P m' A

/-- Where a fact is about. -/
abbrev Fact.r (f : Fact) : Ptr × Nat := (f.p, f.n)

/-- The facts `fs` hold. -/
@[reducible] def Facts : List Fact → State → Prop
  | [], _ => True
  | f :: fs, s => f.P s.mem (pa s f.p) ∧ Facts fs s

theorem Facts.keep {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) :
    ∀ {fs : List Fact}, (fs.map Fact.r).all (fun r => keepB (rbs ++ wbs) ws r.1 r.2) = true → Facts fs s → Facts fs s'
  | [], _, _ => trivial
  | f :: fs, hc, h => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hc
    refine ⟨?_, Facts.keep L hP hc.2 h.2⟩
    have hin : inB (rbs ++ wbs) f.p f.n = true := by
      have := hc.1; simp only [keepB, Bool.and_eq_true] at this; exact this.1.2
    obtain ⟨b, hb, hl⟩ := inB_spec hin
    have := L.small _ hb
    rw [hP.pa (keepB_cs hc.1)]
    exact f.keep hP.frame (L.fdisj hc.1) (by omega_using [hl, this]) h.1

/-- `n` bytes. -/
def fB (p : Ptr) (n : Nat) (v : List Byte) : Fact :=
  ⟨p, n, fun m A => bytesAt m A n = v, fun hf hd hn h => (VG.Proof.MlKem.bytesAt_frame hf hd hn).trans h⟩

/-- The state of a sponge. -/
def fH (o : Nat) (H : Spec.Sha3.State) : Fact :=
  ⟨sc o, 200, fun m A => stateAt m A = H, fun hf hd _ h => (S8.stateAt_frame hf hd).trans h⟩

/-- Keccak states squeezing `SampleNTT`'s seeds. -/
def fQ (k : Nat) (hk : k ≤ 4) (o : Nat) (B : Nat → List Byte) (n : Nat) (hn : n ≤ 3) : Fact :=
  ⟨sc o, 4384, fun m A => SqX k m A B n n, fun hf hd _ h => h.frame hk hn hf hd⟩

/-- The fourth state. -/
def fL (o : Nat) (X : Spec.Sha3.State) : Fact :=
  ⟨sc o, 4384, fun m A => laneS m A 3 = X, fun hf hd _ h => (S8.laneS_frame (by decide) hf hd).trans h⟩

/-- The seeds of entries `a, …, a + N - 1`. -/
def fS (ρ : List Byte) (k a N : Nat) : Fact :=
  ⟨sc 0, 34 * N, fun m A => ∀ i < N, bytesAt m (A + BitVec.ofNat 64 (34 * i)) 34 = sd4 ρ k a i, fun hf hd _ h i hi =>
    (VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hi]))) (by decide)).trans (h i hi)⟩

/-- Outputs of `PRF₂`. -/
def fP (o : Nat) (sg : List Byte) : Fact :=
  ⟨sc o, 4384, fun m A => PJ9 m A sg, fun hf hd _ h i hi k hk =>
    (VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by simp only [Sample4.oBuf]; omega_using [hi, hk]))) (by decide)).trans (h i hi k hk)⟩

/-- The first `N` polynomials of the noise. -/
def fN (K : Kem16) (sg : List Byte) (N : Nat) : Fact :=
  ⟨sc K.oR, 512 * N, fun m A => ∀ i < N, PolyIsW 16 m (A + BitVec.ofNat 64 (512 * i)) (cbd sg i), fun hf hd _ h i hi =>
    polyIsW_frame true hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (show 512 * i + 512 ≤ 512 * N by omega_using [hi]))) (h i hi)⟩

/-- Nothing. -/
def fT : Fact := ⟨sc 0, 0, fun _ _ => True, fun _ _ _ h => h⟩

variable {K : Kem16}

/-- The `ρ` of `dk`'s key. -/
abbrev rho (K : Kem16) (σ : State) : List Byte := Enc.rhoE K.L (dcEk K.L σ)

/-- A piece that writes `ws` keeps the first `e` entries of `Â` and the facts about `rs`. -/
def kp (K : Kem16) (ws : List (Ptr × Nat)) (e : Nat) (rs : List (Ptr × Nat)) : Bool :=
  dcChk K.L ws && (List.range e).all (fun i => keepB (dcB K.L) ws (aP K i) 512) && rs.all fun r => keepB (dcB K.L) ws r.1 r.2

/-- The first `e` entries of `Â`, and the facts `fs`. -/
structure St (K : Kem16) (σ : State) (e : Nat) (fs : List Fact) (s : State) : Prop where
  dc : DC K.L σ s
  m : MatB16 K.L.k K.oA (rho K σ) e s
  f : Facts fs s

theorem St.next (W : DcWfB K.L oCT16) {σ s s' : State} (hp : (decapsK K.L).pre σ) {e e' : Nat} {fs fs' : List Fact} (h : St K σ e fs s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hc : kp K ws e (fs'.map Fact.r) = true) (hf : Facts fs' s)
    (hm : (∀ i < e, keepB (dcB K.L) ws (aP K i) 512 = true) → MatB16 K.L.k K.oA (rho K σ) e' s') : St K σ e' fs' s' := by
  simp only [kp, Bool.and_eq_true] at hc
  exact ⟨h.dc.step W hp hP hc.1.1, hm fun i hi => List.all_eq_true.1 hc.1.2 i (List.mem_range.2 hi), hf.keep (h.dc.lay W hp) hP hc.2⟩

/-- A piece that keeps `r15`. -/
theorem St.step (W : DcWfB K.L oCT16) {σ s s' : State} (hp : (decapsK K.L).pre σ) {e : Nat} {fs fs' : List Fact} (h : St K σ e fs s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (h15 : s'.gpr .r15 = s.gpr .r15) (hc : kp K ws e (fs'.map Fact.r) = true)
    (hf : Facts fs' s) : St K σ e fs' s' :=
  h.next W hp hP hc hf fun hA => ⟨by rw [h15]; exact h.m.r15, fun i hi f hi' => (h.dc.lay W hp).keepPoly16 hP (hA i hi) (h.m.mat i hi f hi')⟩

theorem St.add {σ s : State} {e : Nat} {fs : List Fact} (h : St K σ e fs s) {f : Fact} (hf : f.P s.mem (pa s f.p)) :
    St K σ e (f :: fs) s := ⟨h.dc, h.m, hf, h.f⟩

/-- A piece that takes `fs` with `e` entries to `fs'` with `e'`, and leaks only public values. -/
structure Pc (K : Kem16) (c : Prog isa) (e : Nat) (fs : State → List Fact) (e' : Nat) (fs' : State → List Fact) : Prop where
  ok : ∀ σ s, (decapsK K.L).pre σ → St K σ e (fs σ) s → WP isa c s (St K σ e' (fs' σ))
  tr : RelCT isa (R K.L fun σ s => St K σ e (fs σ) s) c fun _ _ => True

theorem Pc.seq {a b : Prog isa} {e e₁ e₂ : Nat} {fs fs₁ fs₂ : State → List Fact} (h₁ : Pc K a e fs e₁ fs₁) (h₂ : Pc K b e₁ fs₁ e₂ fs₂) :
    Pc K (.seq a b) e fs e₂ fs₂ :=
  ⟨fun σ s hp h => WP.seq (WP.mono (h₁.ok σ s hp h) fun s₁ h' => h₂.ok σ s₁ hp h'), RelCT.seq (relInv h₁.ok h₁.tr) h₂.tr⟩

theorem Pc.seqR {f : Nat → Prog isa} {e : Nat} {fs : Nat → State → List Fact} {n a : Nat}
    (h : ∀ k, a ≤ k → k < a + n → Pc K (f k) e (fs k) e (fs (k + 1))) : Pc K (seqR f a n) e (fs a) e (fs (a + n)) :=
  ⟨fun σ s hp hs => seqR_ok (I := fun k s => St K σ e (fs k σ) s) n a (fun k h₁ h₂ s hs => (h k h₁ h₂).ok σ s hp hs) s hs,
    RelCT.mono (seqR_tr (R := fun k => R K.L fun σ s => St K σ e (fs k σ) s) n a fun k h₁ h₂ => relInv (h k h₁ h₂).ok (h k h₁ h₂).tr)
      (fun _ _ h => h) fun _ _ _ => trivial⟩

/-- The taint check of code, from the pointers. -/
abbrev TOk (c : Prog isa) : Prop := ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r14]) c h).isSome = true

section
variable (W : DcWfB K.L oCT16)
include W

theorem tr_of {c : Prog isa} (h : RelCT isa (LRel (dcR K.L) (dcW K.L)) c fun _ _ => True) {e : Nat}
    {fs : State → List Fact} : RelCT isa (R K.L fun σ s => St K σ e (fs σ) s) c fun _ _ => True :=
  rel2_of h fun _ _ _ _ p₁ p₂ pub h₁ h₂ => dc_lrel W p₁ p₂ pub h₁.dc h₂.dc

/-- Code the taint analysis proves constant time from the pointers. -/
theorem trT (hb : inB (dcB K.L) (.rbp, 0) 1 = true) {c : Prog isa} (t : TOk c) : RelCT isa (LRel (dcR K.L) (dcW K.L)) c fun _ _ => True := by
  obtain ⟨_, t⟩ := t
  exact taintRel [.rbx, .rbp, .r12, .r14] (fun _ _ h =>
    fa4 (h.eq (p := sc 0) (l := 1) W.inBs.1) (h.eq (p := (.rbp, 0)) (l := 1) hb)
      (h.eq (p := (.r12, 0)) (l := 1) W.inBs.2.1) (h.eq (p := (.r14, 0)) (l := 1) W.inBs.2.2)) t

variable (hb : inB (dcB K.L) (.rbp, 0) 1 = true) {e : Nat} {fs fs' : State → List Fact}

/-! ## The pieces -/

include hb in
theorem copy_pc {dst src : Ptr} {n : Nat} {v : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hsr : src.1 ≠ .rdi) (hd : dst.1 ∈ calleeSaved) (hc : copyChk (dcB K.L) (dcW K.L) dst src n = true)
    (t : TOk (copy dst src n)) (hv : ∀ σ s, St K σ e (fs σ) s → bytesAt s.mem (pa s src) n = v σ)
    (hk : ∀ σ, kp K [(dst, n)] e ((fs' σ).map Fact.r) = true) : Pc K (copy dst src n) e fs e fun σ => fB dst n (v σ) :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (copy_okL (h.dc.lay W hp) hsr hc) fun s' ⟨hP, hb⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (by
        show bytesAt s'.mem (pa s' dst) n = v σ
        rw [hP.pa hd, hb]; exact hv σ s h),
    tr_of W (trT W hb t)⟩

include hb in
theorem hzero_pc (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hin : inB (dcW K.L) (sc (oHS (kJ K))) 200 = true) (t : TOk (.block (hzero (kJ K))))
    (hk : ∀ σ, kp K [(sc (oHS (kJ K)), 200)] e ((fs' σ).map Fact.r) = true) :
    Pc K (.block (hzero (kJ K))) e fs e fun σ => fH (oHS (kJ K)) (hstate (zcE K.L σ) 0 (BitVec.ofNat 8 0x1f)) :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (EkF16.hzero16_ok (h.dc.lay W hp) hin) fun s' ⟨hP, hz⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (by
        show stateAt s'.mem (pa s' (sc (oHS (kJ K)))) = _
        rw [hP.pa rbx_cs, hz, HSponge.hstate_zero]),
    tr_of W (trT W hb t)⟩

/-- The three blocks of `pad(z ‖ c)` from `3 i`. -/
abbrev fJ (K : Kem16) (i : Nat) (σ : State) : Fact := fB (sc (oHB (kJ K))) 408 (hbE (zcE K.L σ) i (BitVec.ofNat 8 0x1f))

/-- The sponge after `n` blocks of `pad(z ‖ c)`. -/
abbrev fZ (K : Kem16) (n : Nat) (σ : State) : Fact := fH (oHS (kJ K)) (hstate (zcE K.L σ) n (BitVec.ofNat 8 0x1f))

include hb in
theorem jblk_pc {i : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (F : JbWf (kJ K)) (hi : i < nb K.L) (t : TOk (jblk (kJ K) i))
    (hk : ∀ σ, kp K [(sc (oHB (kJ K)), 408)] e ((fs' σ).map Fact.r) = true) :
    Pc K (jblk (kJ K) i) e fs e fun σ => fJ K i σ :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (jblk_ok F hi (h.dc.lay W hp) h.dc) fun s' ⟨hP, h15, hb⟩ =>
      (h.step W hp hP h15 (hk σ) (hf σ s h.f)).add (by
        show bytesAt s'.mem (pa s' (sc (oHB (kJ K)))) 408 = _
        rw [hP.pa rbx_bases]; exact hb),
    tr_of W (trT W hb t)⟩

omit W in
theorem seedsN_ok {rbs wbs : List (Reg × Nat)} (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N : Nat} (hc : ∀ k < N, seedsChk (rbs ++ wbs) wbs k = true)
    {ρ : List Byte} {n e : Nat} (he : e + N ≤ 256) {s : State} (L : Lay rbs wbs s)
    (hsb : bytesAt s.mem (pa s (sc oSB)) 32 = ρ) :
    WP isa (seqR (fun k => seedAt k ((e + k) / n) ((e + k) % n)) 0 N) s fun s' => PPost s s' [(sc 0, 34 * N)] ∧ SeedsIs ρ n e N s' := by
  have hw : ∀ w ∈ [(sc 0, 34 * N)], w.1.1 ∈ calleeSaved := fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact rbx_cs
  refine WP.mono (seqR_ok (I := fun k s' => PPost s s' [(sc 0, 34 * N)] ∧ SeedsIs ρ n e k s' ∧ Lay rbs wbs s') N 0
    (fun k _ hk s₁ ⟨hP, h, L₁⟩ => ?_) s ⟨Post.refl _ _, ⟨hsb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, L⟩)
    fun s' ⟨hP, h, _⟩ => ⟨hP, by rwa [Nat.zero_add] at h⟩
  refine WP.mono (seed_step L₁ hcs (by omega_using [he, hk]) (hc k (by omega_using [hk])) h) fun s₂ ⟨hP₂, h₂⟩ =>
    ⟨PPost.trans hP (PPost.weaken hP₂ fun w hw' => ⟨_, List.mem_singleton_self _, ?_⟩) hw (fun _ h => h) fun _ h => h,
      h₂, L₁.post hP₂.b hcs⟩
  simp only [List.mem_append, List.mem_singleton] at hw'
  rcases hw' with rfl | rfl | rfl <;>
  · simp only [toR, pa, BitVec.add_zero]
    exact Offset.sub_base _ (by omega_using [hk])

theorem seeds_pc {a N : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ha : a + N ≤ 256) (hN : N ≤ 8) (hc : ∀ k < N, seedsChk (dcB K.L) (dcW K.L) k = true)
    (hij : ∀ k < N, (a + k) / K.L.k < 4 ∧ (a + k) % K.L.k < 4) (hsb : ∀ σ s, St K σ e (fs σ) s → bytesAt s.mem (pa s (sc oSB)) 32 = rho K σ)
    (hk : ∀ σ, kp K [(sc 0, 34 * N)] e ((fs' σ).map Fact.r) = true) :
    Pc K (seqR (fun i => seedAt i ((a + i) / K.L.k) ((a + i) % K.L.k)) 0 N) e fs e fun σ => fS (rho K σ) K.L.k a N :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (seedsN_ok (dcB_bases K.L) hc ha (h.dc.lay W hp) (hsb σ s h)) fun s' ⟨hP, hS⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add fun i hi => ?_, ?_⟩
  · have := hS.seeds i hi
    rw [fS, pa, off_add, Nat.zero_add]; exact this
  · refine RelCT.mono (RelCT.exists_ (P := fun ρ => RQ (dcR K.L) (dcW K.L) ρ K.L.k a 0) (Q := fun _ _ => True) fun ρ =>
      RelCT.mono (seqR_tr (R := fun k => RQ (dcR K.L) (dcW K.L) ρ K.L.k a k) N 0 fun k _ hk =>
        seed_tr (dcB_bases K.L) (by omega_using [ha, hk]) (by omega_using [hk, hN]) (hij k (by omega_using [hk])).1 (hij k (by omega_using [hk])).2
          (hc k (by omega_using [hk]))) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    exact ⟨rho K σ₁, dc_lrel W p₁ p₂ pub h₁.dc h₂.dc, ⟨hsb _ _ h₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨(hsb _ _ h₂).trans (rho_pub pub).symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

omit W in
/-- Four of the seeds. -/
theorem seeds4 {s : State} {ρ : List Byte} {k a N b : Nat} (h : (fS ρ k a N).P s.mem (pa s (sc 0))) (hN : b + 4 ≤ N) :
    ∀ j < 4, seed4 s.mem (pa s (sc (34 * b))) j = sd4 ρ k (a + b) j := fun j hj => by
  have := h (b + j) (by omega_using [hj, hN])
  rw [pa, off_add, Nat.zero_add] at this
  unfold seed4
  rw [pa, off_add, show 34 * b + 34 * j = 34 * (b + j) by omega_using [], this, sd4, sd4, Nat.add_assoc]

omit W in
theorem sd4_length {K : Kem16} {σ s : State} {a : Nat} (hsb : bytesAt s.mem (pa s (sc oSB)) 32 = rho K σ) (n j : Nat) : (sd4 (rho K σ) n a j).length = 34 := by
  simp only [← hsb, matSeed, List.length_append, bytesAt_length, List.length_cons, List.length_nil]

/-- The first three squeezes' start, of the seeds at `os`, of entries `a, …`. -/
theorem start_pc {os oa oz a : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hc : s4_16Chk (dcB K.L) (dcW K.L) oa oz os = true)
    (hs : ∀ σ s, St K σ e (fs σ) s → ∀ j < 4, seed4 s.mem (pa s (sc os)) j = sd4 (rho K σ) K.L.k a j)
    (hk : ∀ σ, kp K (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc K (start16 os oa oz) e fs e fun σ => fQ 4 (by decide) oz (sd4 (rho K σ) K.L.k a) 0 (by decide) :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (start16_ok ho (S4H16.of (h.dc.lay W hp) hc) (hs σ s h)) fun s' ⟨hP, q⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add q, ?_⟩
  refine rel2_of (half_tr S8.start_fn rfl ho (P := (S4H16 oa oz · os)) (fun _ h => h) fun _ _ h hv _ k => s4_16Pre h hv k)
    fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
  have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
  exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2, bytes136_eq (hs _ _ h₁) fun j hj => by rw [hs _ _ h₂ j hj, rho, ← rho_pub pub]⟩

omit W in
/-- The sponge after three more blocks. -/
theorem spA_step (F : JbWf (kJ K)) {σ s : State} {i : Nat} (hi : i < nb K.L)
    (h : (fZ K (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))) (hb : (fJ K i σ).P s.mem (pa s (sc (oHB (kJ K))))) :
    spA s.mem (pa s (sc (oHS (kJ K)))) 3 = hstate (zcE K.L σ) (3 * i + 3) (BitVec.ofNat 8 0x1f) := by
  have hl := F.last
  have hn : 3 * nb K.L = jLen K / 136 + 1 := F.nbJ
  have hlen : (zcE K.L σ).length = jLen K := zcE_length K.L σ
  have hp : Partial (zcE K.L σ) := by rw [Partial, hlen]; exact F.part
  have e : stateAt s.mem (pa s (sc (oHS (kJ K)))) = _ := h
  rw [spA, e, habs_congr _ 3 fun j hj => ?_]
  · exact habs_blk hp (by rw [hlen]; omega_using [hi, hn])
  · refine Eq.trans ?_ (blocksJ_eq F hi hb hj)
    rw [pa, pa, off_add, off_add]
    exact congrArg (fun o => bytesAt s.mem (s.gpr .rbx + BitVec.ofNat 64 o) 136) (show (kJ K).oW + 6720 + (200 + 136 * j) = (kJ K).oW + (6920 + 136 * j) by omega_using [])

include hb in
/-- The padded block of `G`'s input to the fourth state. -/
theorem gload_pc {o a : Nat} {g : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (hw : wrOk (dcB K.L) (dcW K.L) (sc o) 4384 = true) (hg : rdOk (dcB K.L) (sc oG) 64 = true)
    (hd : sepB (dcB K.L) (sc oG) 64 (sc o) 4384 = true) (t : TOk (.block (lea .rdi (sc o) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi)))
    (hq : ∀ σ s, Facts (fs σ) s → SqX 4 s.mem (pa s (sc o)) (sd4 (rho K σ) K.L.k a) 0 0)
    (hv : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc oG)) 64 = g σ) (hk : ∀ σ, kp K [(sc o, 800)] e ((fs' σ).map Fact.r) = true) :
    Pc K (.block (lea .rdi (sc o) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi)) e fs e
      fun σ => fQ 3 (by decide) o (sd4 (rho K σ) K.L.k a) 0 (by decide) :: fL o (SH.Pg (g σ)) :: fs' σ := by
  refine ⟨fun σ s hp h => ?_, tr_of W (trT W hb t)⟩
  simp only [wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hw hg
  have L₀ := h.dc.lay W hp
  have hoG : oG < 2 ^ 31 := by decide
  have G : WP isa (.block (lea .rdi (sc o) ++ lea .r11 (sc oG))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc o) ∧ s1.gpr .r11 = pa s (sc oG)) ∧ s1.mem = s.mem) ∧ Keep [.rdi, .r11] s s1 := by
    refine WP.keep _ ?_ (by rfl)
    unfold lea
    xrun [sx_ofNat hw.1.1, sx_ofNat hoG, List.cons_append, List.nil_append]
  refine WP.block_append_iff.mpr (WP.mono G fun s1 ⟨⟨⟨v1, v2⟩, hm⟩, k⟩ => ?_)
  refine WP.mono (S8.gload_ok (by decide) v1 (by rw [k.2.2]; exact L₀.cW hw.2 _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) v2
    (by rw [k.2.1, k.2.2]; exact L₀.cR hg.2 _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
    ((L₀.disj hd).sub_right (Region.sub_prefix (by decide)))) fun s' q => ?_
  have hf' := q.fr
  rw [hm] at hf'
  have hP : PPost s s' [(sc o, 800)] := post_of_keep (k.trans q.keep) (by decide) hf'
  have hl := q.l
  have hu := q.u
  rw [hm] at hl hu
  rw [hv σ s h.f] at hl
  refine ((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (f := fL o (SH.Pg (g σ))) ?_).add ?_
  · show laneS s'.mem (pa s' (sc o)) 3 = _
    rw [hP.pa rbx_cs, hl]
  · show SqX 3 s'.mem (pa s' (sc o)) _ 0 0
    rw [hP.pa rbx_cs]
    exact (hq σ s h.f).three.perm (by decide) (by decide) hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base _ (by decide) (by decide)) fun i hi k hk =>
      (hu i hi k hk).trans ((hq σ s h.f).three.lanes i hi k hk)

/-- What the three joint squeezes need of the facts. -/
structure SqF (K : Kem16) (k a b i : Nat) (σ s : State) : Prop where
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = rho K σ
  a : SqX k s.mem (pa s (sc K.oW)) (sd4 (rho K σ) K.L.k a) 0 0
  b : Sq3 s.mem (pa s (sc (K.oW + 8192))) (sd4 (rho K σ) K.L.k b) 0
  z : (fZ K (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))
  j : (fJ K i σ).P s.mem (pa s (sc (oHB (kJ K))))

/-- The squeezes of the groups' seeds, and the next three blocks. `g` is what the fourth state computes. -/
theorem squeeze_pc {k : Nat} {hk4 : k ≤ 4} {a b i : Nat} {g : State → Fact} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (F : JbWf (kJ K)) (hi : i < nb K.L) (hc : sqjChk (dcB K.L) (dcW K.L) K.oW (oHS (kJ K)) = true)
    (hq : ∀ σ s, Facts (fs σ) s → SqF K k a b i σ s)
    (hg : ∀ σ s s', Facts (fs σ) s → B0 s'.mem (pa s' (sc K.oW)) (laneS s.mem (pa s (sc K.oW)) 3) → (g σ).P s'.mem (pa s' (g σ).p))
    (hk : ∀ σ, kp K (sqjW K.oW (oHS (kJ K))) e ((fs' σ).map Fact.r) = true) :
    Pc K (squeezeJ16 K.oW (oHS (kJ K))) e fs e fun σ => fQ k hk4 K.oW (sd4 (rho K σ) K.L.k a) 3 (by decide) ::
      fQ 3 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k b) 3 (by decide) :: fZ K (3 * i + 3) σ :: g σ :: fs' σ := by
  refine ⟨fun σ s hp h => ?_, ?_⟩
  · have q := hq σ s h.f
    refine WP.mono (squeezeJ16_ok hk4 (SqJ.of (h.dc.lay W hp) hc) (sd4_length q.sb _) (sd4_length q.sb _) q.a q.b) fun s' ⟨hP, ⟨qa, qb⟩, b0, hs⟩ => ?_
    exact ((((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (hg σ s s' h.f b0)).add (f := fZ K (3 * i + 3) σ)
      (hs.trans (spA_step F hi q.z q.j))).add (f := fQ 3 _ (K.oW + 8192) _ 3 _) qb).add (f := fQ k hk4 K.oW _ 3 _) qa
  · refine RelCT.mono (RelCT.exists_ (P := fun (B : {B : (Nat → List Byte) × (Nat → List Byte) // (∀ j, (B.1 j).length = 34) ∧ ∀ j, (B.2 j).length = 34}) (x y : State) =>
        (SqJ K.oW (oHS (kJ K)) x ∧ SqX k x.mem (pa x (sc K.oW)) B.1.1 0 0 ∧ Sq3 x.mem (pa x (sc (K.oW + 8192))) B.1.2 0) ∧
        (SqJ K.oW (oHS (kJ K)) y ∧ SqX k y.mem (pa y (sc K.oW)) B.1.1 0 0 ∧ Sq3 y.mem (pa y (sc (K.oW + 8192))) B.1.2 0) ∧
        x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (Q := fun _ _ => True) fun B => squeezeJ16_tr hk4 B.2.1 B.2.2) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
    have q₁ := hq _ _ h₁.f
    have q₂ := hq _ _ h₂.f
    have hr : rho K σ₂ = rho K σ₁ := (rho_pub pub).symm
    have a₂ := q₂.a
    have b₂ := q₂.b
    rw [hr] at a₂ b₂
    exact ⟨⟨(_, _), sd4_length q₁.sb _, sd4_length q₁.sb _⟩, ⟨.of hl.1 hc, q₁.a, q₁.b⟩, ⟨.of hl.2.1 hc, a₂, b₂⟩, hl.eq (p := sc 0) (l := 1) W.inBs.1, hl.2.2.2⟩

/-- What the sampling of the squeezed seeds needs of the facts. -/
structure FnF (K : Kem16) (k oz os e : Nat) (σ s : State) : Prop where
  h : ∀ j < 4, seed4 s.mem (pa s (sc os)) j = sd4 (rho K σ) K.L.k e j
  q : SqX k s.mem (pa s (sc oz)) (sd4 (rho K σ) K.L.k e) 3 3

/-- Three entries. -/
theorem fin3_pc {oa oz os : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hoa : oa = K.oA + 512 * e) (hc : s4_16Chk (dcB K.L) (dcW K.L) oa oz os = true)
    (hq : ∀ σ s, Facts (fs σ) s → FnF K 3 oz os e σ s) (hk : ∀ σ, kp K (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc K (fin3At os oa oz) e fs (e + 3) fs' := by
  subst hoa
  refine ⟨fun σ s hp h => WP.mono (fin3At_ok ho (S4H16.of (h.dc.lay W hp) hc) (hq σ s h.f).h (hq σ s h.f).q) fun s' hP =>
    h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => EkF16.MatB16.three (K := K) h.m (h.dc.lay W hp) hP.b kA hP.r15 hP.res, ?_⟩
  refine RelCT.mono (RelCT.exists_ (P := fun (B : Nat → List Byte) (x y : State) => _) (Q := fun _ _ => True) fun B => fin3At_tr ho (B := B)) ?_ fun _ _ _ => trivial
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
  have q₁ := hq _ _ h₁.f
  have q₂ := hq _ _ h₂.f
  have hr : rho K σ₂ = rho K σ₁ := (rho_pub pub).symm
  have a₂ := q₂.q
  have b₂ := q₂.h
  rw [hr] at a₂ b₂
  exact ⟨_, ⟨.of hl.1 hc, q₁.h, q₁.q⟩, ⟨.of hl.2.1 hc, b₂, a₂⟩, hl.eq (p := sc 0) (l := 1) W.inBs.1, hl.2.2.2⟩

/-- Four entries. -/
theorem fin4_pc {oa oz os : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hoa : oa = K.oA + 512 * e) (hc : s4_16Chk (dcB K.L) (dcW K.L) oa oz os = true)
    (hsb : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc oSB)) 32 = rho K σ)
    (hq : ∀ σ s, Facts (fs σ) s → FnF K 4 oz os e σ s) (hk : ∀ σ, kp K (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc K (fin16 os oa oz) e fs (e + 4) fs' := by
  subst hoa
  refine ⟨fun σ s hp h => WP.mono (fin16_ok ho (S4H16.of (h.dc.lay W hp) hc) (hq σ s h.f).h (hq σ s h.f).q) fun s' hP =>
    h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => ?_, ?_⟩
  · have H := Half.of hP (hq σ s h.f).h
    refine MatB16.four h.m (hsb σ s h.f) (h.dc.lay W hp) hP.b kA (by rw [hsb σ s h.f]; exact H.r15) fun t ht f hf' => ?_
    rw [hsb σ s h.f] at hf'
    have := H.res t ht f hf'
    rwa [hP.b.pa rbx_bases] at this
  · refine RelCT.mono (RelCT.exists_ (P := fun (B : Nat → List Byte) (x y : State) => _) (Q := fun _ _ => True) fun B => fin16_tr ho (B := B)) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
    have q₁ := hq _ _ h₁.f
    have q₂ := hq _ _ h₂.f
    have hr : rho K σ₂ = rho K σ₁ := (rho_pub pub).symm
    have a₂ := q₂.q
    have b₂ := q₂.h
    rw [hr] at a₂ b₂
    exact ⟨_, ⟨.of hl.1 hc, q₁.h, q₁.q⟩, ⟨.of hl.2.1 hc, b₂, a₂⟩, hl.eq (p := sc 0) (l := 1) W.inBs.1, hl.2.2.2⟩

/-- What a sampler that also absorbs three blocks needs of the facts. -/
structure FzF (K : Kem16) (i : Nat) (σ s : State) : Prop where
  z : (fZ K (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))
  j : (fJ K i σ).P s.mem (pa s (sc (oHB (kJ K))))

omit W in
theorem oHS_pa (s : State) : pa s (sc (kJ K).oW) + BitVec.ofNat 64 Sample4.oHS = pa s (sc (oHS (kJ K))) := off_add _ _ _

/-- The last three entries, and the next three blocks, with seeds that depend only on `ρ`. -/
theorem row_pc {n : String} {b : Prog isa} {i : Nat} {B : List Byte → Nat → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (F : JbWf (kJ K)) (hB : BatchHOk16 b) (hi : i < nb K.L)
    (hc : s4_16Chk (dcB K.L) (dcW K.L) (K.oA + 512 * e) (kJ K).oW = true) (hq : ∀ σ s, Facts (fs σ) s → FzF K i σ s)
    (hs : ∀ σ s, Facts (fs σ) s → ∀ j < 4, seed4 s.mem (pa s (sc 0)) j = B (rho K σ) j) (h3 : ∀ ρ, ∀ j < 3, B ρ j = sd4 ρ K.L.k e j)
    (hk : ∀ σ, kp K (halfW (K.oA + 512 * e) (kJ K).oW) e ((fs' σ).map Fact.r) = true) :
    Pc K (Encaps.sampleHAt n b (aP K e) (sc (kJ K).oW)) e fs (e + 3) fun σ => fZ K (3 * i + 3) σ :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (sampleHAtM16_ok hB (Nat.le_refl 3) (SHH16.of (h.dc.lay W hp) hc)) fun s' hP => ?_, ?_⟩
  · have hsd : ∀ j < 3, seed4 s.mem (pa s (sc 0)) j = sd4 (rho K σ) K.L.k e j := fun j hj => (hs σ s h.f j (Nat.lt_succ_of_lt hj)).trans (h3 _ j hj)
    refine (h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => EkF16.MatB16.three (K := K) h.m (h.dc.lay W hp) hP.b kA ?_ fun t ht f hf' => ?_).add
      (f := fZ K (3 * i + 3) σ) ?_
    · rw [hP.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome) (hsd k hk)]
    · have := hP.res t ht f (by rw [hsd t ht]; exact hf')
      rwa [poly4W, pBytes_true, pa, off_add] at this
    · show stateAt s'.mem (pa s' (sc (oHS (kJ K)))) = _
      have e1 := hP.hs
      rw [oHS_pa] at e1
      rw [hP.b.pa rbx_bases, e1, ← spA_step F hi (hq σ s h.f).z (hq σ s h.f).j, spA]
      refine habs_congr _ 3 fun j _ => ?_
      rw [pa, pa, off_add, off_add]
      exact congrArg (fun o => bytesAt s.mem (s.gpr .rbx + BitVec.ofNat 64 o) 136)
        (show (kJ K).oW + (6920 + 136 * j) = (kJ K).oW + 6720 + (200 + 136 * j) by omega_using [])
  · refine rel2_of (sampleHAtM16_tr hB) fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
    have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
    exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2, bytes136_eq (hs _ _ h₁.f) fun j hj => by rw [hs _ _ h₂.f j hj, rho, ← rho_pub pub]⟩

/-- The outputs of `PRF₂`, and the last three blocks. -/
theorem prfJ_pc {i : Nat} {sg : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (F : JbWf (kJ K)) (hi : i < nb K.L) (hc : s4_16Chk (dcB K.L) (dcW K.L) K.oR (kJ K).oW = true)
    (hq : ∀ σ s, Facts (fs σ) s → FzF K i σ s)
    (hs : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc ((kJ K).oW + Sample4.oPJ))) 32 = sg σ)
    (hk : ∀ σ, kp K (halfW K.oR (kJ K).oW) e ((fs' σ).map Fact.r) = true) :
    Pc K (prfJAt K.oR (kJ K).oW) e fs e fun σ => fP (kJ K).oW (sg σ) :: fZ K (3 * i + 3) σ :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (prfJAt_ok (S4H16.of (h.dc.lay W hp) hc)) fun s' ⟨hP, hz, hp9⟩ => ?_, ?_⟩
  · rw [oHS_pa, oHS_pa, spA_step F hi (hq σ s h.f).z (hq σ s h.f).j] at hz
    have e1 : bytesAt s.mem (pa s (sc (kJ K).oW) + BitVec.ofNat 64 Sample4.oPJ) 32 = sg σ := by
      rw [pa, off_add]; exact hs σ s h.f
    rw [e1] at hp9
    exact ((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (f := fZ K (3 * i + 3) σ) hz).add (f := fP (kJ K).oW _) hp9
  · refine rel2_of prfJAt_tr fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
    have hl := dc_lrel W p₁ p₂ pub h₁.dc h₂.dc
    exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2⟩

/-- Polynomial `N` of the noise. -/
theorem cbd_pc {A : Arith} {N : Nat} {sg : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hA : ArithOk A) (hN : N < 9)
    (hc : twoChk (dcB K.L) (dcW K.L) (sc ((kJ K).oW + (Sample4.oBuf + 504 * (N % 3) + 168 * (N / 3)))) 128 (rP K N) 512 = true)
    (hp9 : ∀ σ s, Facts (fs σ) s → (fP (kJ K).oW (sg σ)).P s.mem (pa s (sc (kJ K).oW)))
    (hn : ∀ σ s, Facts (fs σ) s → (fN K (sg σ) N).P s.mem (pa s (sc K.oR)))
    (hk : ∀ σ, kp K [(rP K N, 512)] e ((fN K (sg σ) N :: fs' σ).map Fact.r) = true) :
    Pc K (DecapsJ8.cbdJ K A N) e fs e fun σ => fN K (sg σ) (N + 1) :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (cbd2_16At_okL hA (h.dc.lay W hp) rbx_na hc) fun s' ⟨hP, hc'⟩ => ?_, tr_of W (cbd2_16At_trL hA rbx_na hc)⟩
  have h' := h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) ⟨hn σ s h.f, hf σ s h.f⟩
  refine ⟨h'.dc, h'.m, fun i hi => ?_, h'.f.2⟩
  rcases (by omega_using [hi] : i < N ∨ i = N) with hi | rfl
  · exact h'.f.1 i hi
  · have e1 := hp9 σ s h.f (i / 3) (by omega_using [hN]) (i % 3) (Nat.mod_lt _ (by decide))
    rw [pa, off_add, Nat.div_add_mod] at e1
    rw [pa, e1] at hc'
    show PolyIsW 16 s'.mem (pa s' (sc K.oR) + BitVec.ofNat 64 (512 * i)) _
    rw [hP.pa rbx_cs, pa, off_add]
    exact hc'

end

theorem Pc.pre {c : Prog isa} {e e' : Nat} {fs gs fs' : State → List Fact} (h : Pc K c e gs e' fs') (hf : ∀ σ s, Facts (fs σ) s → Facts (gs σ) s) :
    Pc K c e fs e' fs' :=
  ⟨fun σ s hp h' => h.ok σ s hp ⟨h'.dc, h'.m, hf σ s h'.f⟩, RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, pub, ⟨h₁.dc, h₁.m, hf _ _ h₁.f⟩, ⟨h₂.dc, h₂.m, hf _ _ h₂.f⟩⟩) fun _ _ h => h⟩

/-! ## The layout -/

section
variable (K)

abbrev qM : Ptr × Nat := (sc oM, 32)
abbrev qR : Ptr × Nat := (sc oSB, 32)
abbrev qG : Ptr × Nat := (sc oG, 64)
abbrev qS (N : Nat) : Ptr × Nat := (sc 0, 34 * N)
abbrev qD : Ptr × Nat := (sc 102, 34)
abbrev qZ : Ptr × Nat := (sc (oHS (kJ K)), 200)
abbrev qJ : Ptr × Nat := (sc (oHB (kJ K)), 408)
abbrev qA : Ptr × Nat := (sc K.oW, 4384)
abbrev qB : Ptr × Nat := (sc (K.oW + 8192), 4384)

/-- A copy. -/
structure CpWf (dst src : Ptr) (n e : Nat) (rs : List (Ptr × Nat)) : Prop where
  c : copyChk (dcB K.L) (dcW K.L) dst src n = true
  t : TOk (copy dst src n)
  k : kp K [(dst, n)] e rs = true

/-- A call of a function of half of eight seeds. -/
structure HfWf (oa oz os e : Nat) (rs : List (Ptr × Nat)) : Prop where
  c : s4_16Chk (dcB K.L) (dcW K.L) oa oz os = true
  k : kp K (halfW oa oz) e rs = true

/-- What `first` needs of the layout. -/
structure FstWf : Prop where
  j : kp K [qJ K] 0 [qZ K, qR, qM] = true
  s : kp K [qS 8] 0 [qJ K, qZ K, qR, qM] = true
  a : HfWf K K.oA K.oW 0 0 [qS 8, qJ K, qZ K, qR, qM]
  b : HfWf K (K.oA + 1536) (K.oW + 8192) 102 0 [qA K, qS 8, qJ K, qZ K, qR, qM]
  g₁ : CpWf K (sc oG) (sc oM) 32 0 [qB K, qA K, qS 8, qJ K, qZ K, qR, qM]
  g₂ : CpWf K (sc (oG + 32)) (.rbp, 768 * K.L.k + 32) 32 0 [(sc oG, 32), qB K, qA K, qS 8, qJ K, qZ K, qR, qM]
  gw : wrOk (dcB K.L) (dcW K.L) (sc K.oW) 4384 = true
  gr : rdOk (dcB K.L) (sc oG) 64 = true
  gd : sepB (dcB K.L) (sc oG) 64 (sc K.oW) 4384 = true
  gt : TOk (.block (lea .rdi (sc K.oW) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi))
  gk : kp K [(sc K.oW, 800)] 0 [qB K, qS 8, qJ K, qZ K, qR, qM] = true
  qc : sqjChk (dcB K.L) (dcW K.L) K.oW (oHS (kJ K)) = true
  qk : kp K (sqjW K.oW (oHS (kJ K))) 0 [qS 8, qR, qM] = true
  kr : CpWf K (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64 0 [qA K, qB K, qZ K, qS 8, qR, qM]
  x : kp K (halfW K.oA K.oW) 0 [qB K, qS 8, qG, qZ K, qR, qM] = true
  y : kp K (halfW (K.oA + 1536) (K.oW + 8192)) 3 [qD, qG, qZ K, qR, qM] = true

/-- What `second` needs of the layout. -/
structure SndWf : Prop where
  j : kp K [qJ K] 6 [qG, qZ K, qR, qM] = true
  s : kp K [qS 8] 6 [qJ K, qG, qZ K, qR, qM] = true
  a : HfWf K (K.oA + 3072) K.oW 0 6 [qS 8, qJ K, qG, qZ K, qR, qM]
  b : HfWf K (K.oA + 5120) (K.oW + 8192) 136 6 [qA K, qS 8, qJ K, qG, qZ K, qR, qM]
  qk : kp K (sqjW K.oW (oHS (kJ K))) 6 [qS 8, qG, qR, qM] = true
  x : kp K (halfW (K.oA + 3072) K.oW) 6 [qB K, qS 8, qG, qZ K, qR, qM] = true
  y : kp K (halfW (K.oA + 5120) (K.oW + 8192)) 10 [qD, qG, qZ K, qR, qM] = true

/-- The polynomials of the noise. -/
def cbChk (N : Nat) : Bool :=
  twoChk (dcB K.L) (dcW K.L) (sc ((kJ K).oW + (Sample4.oBuf + 504 * (N % 3) + 168 * (N / 3)))) 128 (rP K N) 512 &&
    kp K [(rP K N, 512)] (K.L.k * K.L.k) [(sc K.oR, 512 * N), (sc (kJ K).oW, 4384), (sc oKB, 32), qG, qM]

/-- What the decapsulation with eight states needs of the layout, evaluated for each parameter set. -/
structure D8Wf : Prop extends Decaps16.Dc16Wf K where
  rb : inB (dcB K.L) (.rbp, 0) 1 = true
  jb : JbWf (kJ K)
  nk : nb K.L = K.L.k
  sd : ∀ k < 8, seedsChk (dcB K.L) (dcW K.L) k = true
  r : CpWf K (sc oSB) (.rbp, 384 * K.L.k + 384 * K.L.k) 32 0 [qM]
  zi : inB (dcW K.L) (sc (oHS (kJ K))) 200 = true
  zt : TOk (.block (hzero (kJ K)))
  zk : kp K [qZ K] 0 [qR, qM] = true
  f : FstWf K
  -- the last row
  wj : kp K [qJ K] (K.L.k * K.L.k - 3) [qD, qG, qZ K, qR, qM] = true
  ws : kp K [qS 3] (K.L.k * K.L.k - 3) [qD, qJ K, qG, qZ K, qR, qM] = true
  w : HfWf K (K.oA + 512 * (K.L.k * K.L.k - 3)) (kJ K).oW 0 (K.L.k * K.L.k - 3) [qG, qM]
  -- the noise
  nj : kp K [qJ K] (K.L.k * K.L.k) [qZ K, qG, qM] = true
  nc : CpWf K (sc ((kJ K).oW + Sample4.oPJ)) (sc (oG + 32)) 32 (K.L.k * K.L.k) [qJ K, qZ K, qG, qM]
  np : HfWf K K.oR (kJ K).oW 0 (K.L.k * K.L.k) [qG, qM]
  nb' : CpWf K (sc oKB) (sc (oHS (kJ K))) 32 (K.L.k * K.L.k) [(sc (kJ K).oW, 4384), qG, qM]
  cb : ∀ N < 2 * K.L.k + 1, cbChk K N = true
  fl : kp K [] (K.L.k * K.L.k) [(sc K.oR, 512 * (2 * K.L.k + 1)), (sc (kJ K).oW, 4384), (sc oKB, 32), qG, qM] = true

end

/-! ## The matrix and the noise -/

/-- `m'`, `ρ` and `(K', r')`. -/
abbrev fM (K : Kem16) (σ : State) : Fact := fB (sc oM) 32 (dcM' K.L σ)
abbrev fR (K : Kem16) (σ : State) : Fact := fB (sc oSB) 32 (rho K σ)
abbrev fG (K : Kem16) (σ : State) : Fact := fB (sc oG) 64 ((dcG K.L σ).1 ++ (dcG K.L σ).2)
/-- The seed of the fourth state, which another entry's leaves. -/
abbrev fD (K : Kem16) (a : Nat) (σ : State) : Fact := fB (sc 102) 34 (sd4 (rho K σ) K.L.k a 3)

/-- `m' ‖ h`. -/
abbrev gE (K : Kem16) (σ : State) : List Byte := dcM' K.L σ ++ KPke.dkH K.L.p (dcDk K.L σ)

theorem ij_of (hk : K.L.k = 3 ∨ K.L.k = 4) {a N : Nat} (h : a + N ≤ 4 * K.L.k) : ∀ k < N, (a + k) / K.L.k < 4 ∧ (a + k) % K.L.k < 4 := fun k hN => by
  rcases hk with e | e <;> rw [e] at h ⊢ <;> omega_using [h, hN]

theorem dkH_length (L : Kem) (σ : State) : (KPke.dkH L.p (dcDk L σ)).length = 32 := by
  simp only [KPke.dkH, List.length_take, List.length_drop, dcDk, bytesAt_length]
  have : L.dkLen = 768 * L.p.k + 96 := rfl
  omega_using [this]

theorem fD_of {K : Kem16} {σ s : State} {a N : Nat} (hN : 3 < N) (h : (fS (rho K σ) K.L.k a N).P s.mem (pa s (sc 0))) :
    (fD K a σ).P s.mem (pa s (sc 102)) := by
  have := h 3 hN
  rwa [pa, off_add] at this


section
variable (F : D8Wf K) (T : ∀ i < nb K.L, TOk (jblk (kJ K) i))
include F T

/-- The facts `first` keeps before the squeezes. -/
abbrev cG (K : Kem16) (σ : State) : List Fact :=
  [fQ 3 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k 3) 0 (by decide), fS (rho K σ) K.L.k 0 8, fJ K 0 σ, fZ K 0 σ, fR K σ, fM K σ]

omit T in
theorem gloadC_pc : Pc K (DecapsJ8.gload K) 0 (fun σ => [fQ 4 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k 3) 0 (by decide),
      fQ 4 (by decide) K.oW (sd4 (rho K σ) K.L.k 0) 0 (by decide), fS (rho K σ) K.L.k 0 8, fJ K 0 σ, fZ K 0 σ, fR K σ, fM K σ]) 0
    fun σ => fQ 3 (by decide) K.oW (sd4 (rho K σ) K.L.k 0) 0 (by decide) :: fL K.oW (SH.Pg (gE K σ)) :: cG K σ := by
  have W := F.toDcWfB
  have c₁ := F.f.g₁
  have c₂ := F.f.g₂
  refine .seq (copy_pc W F.rb (fun _ _ h => h) (by decide) (by decide) c₁.c c₁.t (fun _ _ h => h.f.2.2.2.2.2.2.1) fun _ => c₁.k) ?_
  refine .seq (copy_pc W F.rb (v := fun σ => KPke.dkH K.L.p (dcDk K.L σ)) (fun _ _ h => h) (show Reg.rbp ≠ .rdi by decide) rbx_cs c₂.c c₂.t
      (fun σ _ h => slice_of h.dc.dk (show 768 * K.L.k + 32 + 32 ≤ 768 * K.L.k + 96 by omega_using [])) fun _ => c₂.k) ?_
  refine gload_pc W F.rb (fs' := cG K) (g := gE K) (a := 0) (fun _ _ h => ⟨h.2.2.1.three, h.2.2.2.2⟩) F.f.gw F.f.gr F.f.gd F.f.gt (fun _ _ h => h.2.2.2.1)
    (fun σ s h => ?_) fun _ => F.f.gk
  have e₂ : bytesAt s.mem (pa s (sc (oG + 32))) 32 = _ := h.1
  have e₁ : bytesAt s.mem (pa s (sc oG)) 32 = _ := h.2.1
  refine (VG.Proof.MlKem.bytesAt_add _ _ 32 32).trans ?_
  rw [e₁, gE, ← e₂, pa, pa, ← off_add]

theorem first_pc : Pc K (DecapsJ8.first K) 0 (fun σ => [fZ K 0 σ, fR K σ, fM K σ]) 6 fun σ => [fD K 0 σ, fG K σ, fZ K 3 σ, fR K σ, fM K σ] := by
  have W := F.toDcWfB
  have hk := F.k34
  have hn : 0 < nb K.L := by rw [F.nk]; omega_using [hk]
  have hkr := F.f.kr
  unfold DecapsJ8.first
  refine .seq (jblk_pc W F.rb (fun _ _ h => h) F.jb hn (T 0 hn) fun _ => F.f.j) ?_
  refine .seq (seeds_pc W (a := 0) (N := 8) (fun _ _ h => h) (by decide) (by decide) F.sd (ij_of hk (by omega_using [hk])) (fun _ _ h => h.f.2.2.1) fun _ => F.f.s) ?_
  refine .seq (start_pc W (a := 0) (fun _ _ h => h) (by decide) F.f.a.c (fun _ _ h => seeds4 (b := 0) h.f.1 (by decide)) fun _ => F.f.a.k) ?_
  refine .seq (start_pc W (a := 3) (fun _ _ h => h) (by decide) F.f.b.c (fun _ _ h => seeds4 (b := 3) h.f.2.1 (by decide)) fun _ => F.f.b.k) ?_
  refine .seq (gloadC_pc F) ?_
  refine .seq (squeeze_pc W (k := 3) (hk4 := by decide) (a := 0) (b := 3) (fs' := fun σ => [fS (rho K σ) K.L.k 0 8, fR K σ, fM K σ])
    (g := fun σ => fB (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64 ((dcG K.L σ).1 ++ (dcG K.L σ).2))
    (fun _ _ h => ⟨h.2.2.2.1, h.2.2.2.2.2.2⟩) F.jb hn F.f.qc (fun _ _ h => ⟨h.2.2.2.2.2.2.1, h.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1⟩)
    (fun σ s s' h hb => ?_) fun _ => F.f.qk) ?_
  · have e : laneS s.mem (pa s (sc K.oW)) 3 = _ := h.2.1
    rw [e] at hb
    have := B0.ko (b := gE K σ) ?_ hb
    · show bytesAt s'.mem (pa s' (sc (K.oW + (Sample4.oBuf + 504 * 3)))) 64 = _
      rw [pa, ← off_add]; exact this
    · have hm : bytesAt s.mem (pa s (sc oM)) 32 = dcM' K.L σ := h.2.2.2.2.2.2.2.1
      rw [gE, List.length_append, ← hm, bytesAt_length, dkH_length]
  refine .seq (copy_pc W F.rb (v := fun σ => (dcG K.L σ).1 ++ (dcG K.L σ).2)
    (fs' := fun σ => [fQ 3 (by decide) K.oW (sd4 (rho K σ) K.L.k 0) 3 (by decide), fQ 3 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k 3) 3 (by decide),
      fZ K 3 σ, fS (rho K σ) K.L.k 0 8, fR K σ, fM K σ])
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (show Reg.rbx ≠ .rdi by decide) rbx_cs hkr.c hkr.t (fun _ _ h => h.f.2.2.2.1) fun _ => hkr.k) ?_
  refine .seq (fin3_pc W (e := 0) (fs' := fun σ => [fQ 3 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k 3) 3 (by decide),
      fS (rho K σ) K.L.k 0 8, fG K σ, fZ K 3 σ, fR K σ, fM K σ])
    (fun _ _ h => ⟨h.2.2.1, h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2⟩) (by decide) rfl F.f.a.c
    (fun _ _ h => ⟨seeds4 (b := 0) h.2.2.2.2.1 (by decide), h.2.1⟩) fun _ => F.f.x) ?_
  exact fin3_pc W (e := 3) (fun _ _ h => ⟨fD_of (by decide) h.2.1, h.2.2⟩) (by decide) rfl F.f.b.c
    (fun _ _ h => ⟨seeds4 (b := 3) h.2.1 (by decide), h.1⟩) fun _ => F.f.y

theorem second_pc (S : SndWf K) (h4 : K.L.k = 4) : Pc K (DecapsJ8.second K) 6 (fun σ => [fD K 0 σ, fG K σ, fZ K 3 σ, fR K σ, fM K σ])
    13 fun σ => [fD K 6 σ, fG K σ, fZ K 6 σ, fR K σ, fM K σ] := by
  have W := F.toDcWfB
  have hn : 1 < nb K.L := by rw [F.nk, h4]; decide
  unfold DecapsJ8.second
  refine .seq (jblk_pc W F.rb (fs' := fun σ => [fG K σ, fZ K 3 σ, fR K σ, fM K σ]) (fun _ _ h => h.2) F.jb hn (T 1 hn) fun _ => S.j) ?_
  refine .seq (seeds_pc W (a := 6) (N := 8) (fun _ _ h => h) (by decide) (by decide) F.sd (ij_of F.k34 (by omega_using [h4])) (fun _ _ h => h.f.2.2.2.1) fun _ => S.s) ?_
  refine .seq (start_pc W (a := 6) (fun _ _ h => h) (by decide) S.a.c (fun _ _ h => seeds4 (b := 0) h.f.1 (by decide)) fun _ => S.a.k) ?_
  refine .seq (start_pc W (a := 10) (fun _ _ h => h) (by decide) S.b.c (fun _ _ h => seeds4 (b := 4) h.f.2.1 (by decide)) fun _ => S.b.k) ?_
  refine .seq (squeeze_pc W (k := 4) (hk4 := by decide) (a := 6) (b := 10) (i := 1) (fs' := fun σ => [fS (rho K σ) K.L.k 6 8, fG K σ, fR K σ, fM K σ])
    (g := fun _ => fT) (fun _ _ h => ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩) F.jb hn F.f.qc
    (fun _ _ h => ⟨h.2.2.2.2.2.2.1, h.2.1, h.1.three, h.2.2.2.2.2.1, h.2.2.2.1⟩) (fun _ _ _ _ _ => trivial) fun _ => S.qk) ?_
  refine .seq (fin4_pc W (e := 6) (fs' := fun σ => [fQ 3 (by decide) (K.oW + 8192) (sd4 (rho K σ) K.L.k 10) 3 (by decide),
      fS (rho K σ) K.L.k 6 8, fG K σ, fZ K 6 σ, fR K σ, fM K σ])
    (fun _ _ h => ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2⟩) (by decide) rfl S.a.c (fun _ _ h => h.2.2.2.2.2.2.1)
    (fun _ _ h => ⟨seeds4 (b := 0) h.2.2.2.2.1 (by decide), h.1⟩) fun _ => S.x) ?_
  exact fin3_pc W (e := 10) (fun _ _ h => ⟨fD_of (by decide) h.2.1, h.2.2⟩) (by decide) rfl S.b.c
    (fun _ _ h => ⟨seeds4 (b := 4) h.2.1 (by decide), h.1⟩) fun _ => S.y

/-- The entry of the fourth seed of the last row's states, less 3. -/
abbrev a₀ (K : Kem16) : Nat := if K.L.k = 4 then 6 else 0

/-- The last row's entries. -/
theorem last_pc {n : String} {b : Prog isa} (hB : BatchHOk16 b) :
    Pc K (DecapsJ8.row K n b) (K.L.k * K.L.k - 3) (fun σ => [fD K (a₀ K) σ, fG K σ, fZ K (3 * (K.L.k - 2)) σ, fR K σ, fM K σ])
      (K.L.k * K.L.k) fun σ => [fZ K (3 * (K.L.k - 1)) σ, fG K σ, fM K σ] := by
  have W := F.toDcWfB
  have hk := F.k34
  have hn : K.L.k - 2 < nb K.L := by rw [F.nk]; omega_using [hk]
  have e1 : K.L.k * K.L.k - 3 + 3 = K.L.k * K.L.k := by rcases hk with e | e <;> rw [e]
  have e2 : 3 * (K.L.k - 2) + 3 = 3 * (K.L.k - 1) := by rcases hk with e | e <;> rw [e]
  have h4 : K.L.k * K.L.k - 3 + 3 ≤ 4 * K.L.k := by rcases hk with e | e <;> rw [e] <;> decide
  have h := row_pc W (n := n) (i := K.L.k - 2) (e := K.L.k * K.L.k - 3)
    (B := fun ρ j => if j < 3 then sd4 ρ K.L.k (K.L.k * K.L.k - 3) j else sd4 ρ K.L.k (a₀ K) 3)
    (fs := fun σ => [fS (rho K σ) K.L.k (K.L.k * K.L.k - 3) 3, fD K (a₀ K) σ, fJ K (K.L.k - 2) σ, fG K σ, fZ K (3 * (K.L.k - 2)) σ, fR K σ, fM K σ])
    (fs' := fun σ => [fG K σ, fM K σ])
    (fun _ _ h => ⟨h.2.2.2.1, h.2.2.2.2.2.2⟩) F.jb hB hn F.w.c (fun _ _ h => ⟨h.2.2.2.2.1, h.2.2.1⟩) (fun σ s h j hj => ?_)
    (fun ρ j hj => ifp hj _ _) fun _ => F.w.k
  · rw [e1, e2] at h
    unfold DecapsJ8.row
    refine .seq (jblk_pc W F.rb (fun _ _ h => h) F.jb hn (T _ hn) fun _ => F.wj) ?_
    exact .seq (seeds_pc W (a := K.L.k * K.L.k - 3) (N := 3)
      (fs' := fun σ => [fD K (a₀ K) σ, fJ K (K.L.k - 2) σ, fG K σ, fZ K (3 * (K.L.k - 2)) σ, fR K σ, fM K σ]) (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (by omega_using [h4, hk]) (by decide) (fun k hk => F.sd k (by omega_using [hk]))
      (ij_of F.k34 h4) (fun _ _ h => h.f.2.2.2.2.1) fun _ => F.ws) h
  · rcases (by omega_using [hj] : j < 3 ∨ j = 3) with hj | rfl
    · rw [ifp hj]
      exact h.1 j hj
    · have : bytesAt s.mem (pa s (sc 102)) 34 = _ := h.2.1
      rw [ifn (by decide)]
      show bytesAt s.mem (pa s (sc 0) + BitVec.ofNat 64 102) 34 = _
      rw [pa, off_add]; exact this

/-- `K̄`. -/
abbrev fK (K : Kem16) (σ : State) : Fact := fB (sc oKB) 32 (dcKb K.L σ)

omit F T in
theorem gB {K : Kem16} {σ s : State} (h : (fG K σ).P s.mem (pa s (sc oG))) : bytesAt s.mem (pa s (sc oG)) 32 = (dcG K.L σ).1 ∧
    bytesAt s.mem (pa s (sc (oG + 32))) 32 = (dcG K.L σ).2 := by
  have h' : bytesAt s.mem (pa s (sc oG)) (32 + 32) = _ := h
  rw [VG.Proof.MlKem.bytesAt_add, pa, off_add] at h'
  exact List.append_inj h' (by rw [bytesAt_length, VG.Proof.MlKem.G_fst_length])

theorem noise_pc {A : Arith} (hA : ArithOk A) :
    Pc K (DecapsJ8.noise K A) (K.L.k * K.L.k) (fun σ => [fZ K (3 * (K.L.k - 1)) σ, fG K σ, fM K σ])
      (K.L.k * K.L.k) fun σ => [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ] := by
  have W := F.toDcWfB
  have hk := F.k34
  have hn : K.L.k - 1 < nb K.L := by rw [F.nk]; omega_using [hk]
  have hc := F.nc
  have hb := F.nb'
  have hJ := F.jb.nbJ
  unfold DecapsJ8.noise
  refine .seq (jblk_pc W F.rb (fun _ _ h => h) F.jb hn (T _ hn) fun _ => F.nj) ?_
  refine .seq (copy_pc W F.rb (v := fun σ => (dcG K.L σ).2) (fun _ _ h => h) (show Reg.rbx ≠ .rdi by decide) rbx_cs hc.c hc.t
    (fun _ _ h => (gB h.f.2.2.1).2) fun _ => hc.k) ?_
  refine .seq (prfJ_pc W (i := K.L.k - 1) (sg := fun σ => (dcG K.L σ).2) (fs' := fun σ => [fG K σ, fM K σ]) (fun _ _ h => h.2.2.2) F.jb hn F.np.c
    (fun _ _ h => ⟨h.2.2.1, h.2.1⟩) (fun _ _ h => h.1) fun _ => F.np.k) ?_
  refine .seq (copy_pc W F.rb (v := fun σ => dcKb K.L σ) (fs' := fun σ => [fP (kJ K).oW (dcG K.L σ).2, fG K σ, fM K σ]) (fun _ _ h => ⟨h.1, h.2.2⟩)
    (show Reg.rbx ≠ .rdi by decide) rbx_cs hb.c hb.t (fun σ s h => ?_) fun _ => hb.k) ?_
  · have e : stateAt s.mem (pa s (sc (oHS (kJ K)))) = hstate (zcE K.L σ) (3 * (K.L.k - 1) + 3) (BitVec.ofNat 8 0x1f) := h.f.2.1
    rw [HSponge.bytesAt_stateAt, e, ← HSponge.J_of_hstate]
    have e2 : 3 * (K.L.k - 1) + 3 = 3 * nb K.L := by rw [F.nk]; omega_using [hk]
    have e3 : 3 * nb K.L = jLen K / 136 + 1 := hJ
    rw [zcE_length K.L σ, e2, e3]
    show jLen K < _
    omega_using []
  have h := Pc.seqR (K := K) (f := DecapsJ8.cbdJ K A) (e := K.L.k * K.L.k) (fs := fun N σ => [fN K (dcG K.L σ).2 N, fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ])
    (n := 2 * K.L.k + 1) (a := 0) fun N _ hN => ?_
  · rw [Nat.zero_add] at h
    exact h.pre fun _ _ h => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), h.2.1, h.1, h.2.2⟩
  · have hc := F.cb N (by omega_using [hN])
    simp only [cbChk, Bool.and_eq_true] at hc
    exact cbd_pc W (fun _ _ h => h.2) hA (by omega_using [hN, hk]) hc.1 (fun _ _ h => h.2.1) (fun _ _ h => h.1) fun _ => hc.2

/-- `ρ` to `SB`, `Â`, `(K', r')`, `K̄` and the noise. -/
theorem mat_pc (S : K.L.k = 4 → SndWf K) (c : Callee4) {b : Prog isa} (hA : ArithOk c.arith) (hB : BatchHOk16 b) :
    Pc K (DecapsJ8.mat K c b) 0 (fun σ => [fM K σ])
      (K.L.k * K.L.k) fun σ => [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ] := by
  have W := F.toDcWfB
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  have hr := F.r
  unfold DecapsJ8.mat
  refine .seq (copy_pc W F.rb (v := fun σ => rho K σ) (fun _ _ h => h) (show Reg.rbp ≠ .rdi by decide) rbx_cs hr.c hr.t (fun σ s h => ?_) fun _ => hr.k) ?_
  · have e : _ = dcEk K.L σ := slice_of h.dc.dk (show 384 * K.L.k + (384 * K.L.k + 32) ≤ K.L.dkLen by omega_using [hdk])
    rw [rho, ← e]
    show _ = ((bytesAt s.mem (pa s (.rbp, 384 * K.L.k)) (384 * K.L.k + 32)).drop (384 * K.L.k)).take 32
    rw [bytesAt_slice _ _ (show 384 * K.L.k + 32 ≤ 384 * K.L.k + 32 from Nat.le_refl _), pa, pa, off_add]
  refine .seq (hzero_pc W F.rb (fun _ _ h => h) F.zi F.zt fun _ => F.zk) ?_
  refine .seq (first_pc F T) ?_
  refine .seq (e₁ := K.L.k * K.L.k - 3) (fs₁ := fun σ => [fD K (a₀ K) σ, fG K σ, fZ K (3 * (K.L.k - 2)) σ, fR K σ, fM K σ]) ?_ (.seq (last_pc F T hB) (noise_pc F T hA))
  rcases F.k34 with e | e
  · rw [ifn (by rw [e]; decide), a₀, ifn (by rw [e]; decide), e]
    exact ⟨fun _ _ _ h => WP.block_nil_iff.mpr h, RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial⟩
  · rw [ifp e, a₀, ifp e]
    have := second_pc F T (S e) e
    rw [e]
    exact this

end

/-! ## The decapsulation -/

/-- After the matrix and the noise. -/
abbrev Fin (K : Kem16) (σ : State) : State → Prop :=
  St K σ (K.L.k * K.L.k) [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ]

/-- The inputs of `vg_mlkem*_kpke_encrypt`, if every `SampleNTT` succeeded. -/
theorem Fin.ert (W : DcWfB K.L oCT16) {σ s : State} (hp : (decapsK K.L).pre σ) (h : Fin K σ s) (ho : allOk K.L.k (rho K σ) (K.L.k * K.L.k)) :
    Enc16.ERT16 K (Decaps.dcX W σ) (.rbp, 384 * K.L.k) (dcEk K.L σ) (dcM' K.L σ) (dcG K.L σ).2 s := by
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  have g := gB h.f.2.2.2.1
  refine ⟨⟨⟨hp, h.dc, g.1, h.f.2.2.1⟩, slice_of h.dc.dk (show 384 * K.L.k + (384 * K.L.k + 32) ≤ K.L.dkLen by omega_using [hdk]), h.f.2.2.2.2.1, g.2⟩,
    by rw [h.m.r15, ifp ho], ho, fun e he => h.m.mat e he _ (aHat_eq ho (div_lt_k he) (mod_lt_k he)), fun N hN => ?_⟩
  have := h.f.1 N hN
  rwa [pa, off_add] at this

theorem ifEnc_ok (hK : KpkeOk K.L) {M : KMul} (F : D8Wf K) {σ s : State} (hp : (decapsK K.L).pre σ) (h : Fin K σ s) :
    WP isa (ifOk (K.L.kpkeEncAt M (sc oCT16) (sc K.oA) (.rbp, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ))) s (Decaps16.EncO16 F.toDc16Wf σ) := by
  have W := F.toDcWfB
  have flag : ∀ {s₁}, PPost s s₁ [] → Fin K σ s₁ := fun hP => h.step W hp hP.b (hP.cs .r15 (by decide)) F.fl h.f
  refine ifOk_ok (fun s₁ hP hne => ?_) fun s₁ hP he => ?_
  · have h₁ := (flag hP).ert W hp (KeyGen.r15_ne h.m.r15 hne)
    exact WP.mono (Enc16.tail_okT hK (show Reg.rbp ∉ argRegs by decide) (by decide) F.tl h₁) fun s' ⟨_, ho, h15, hct⟩ =>
      ⟨ho, by rw [h15, ifp h₁.ok], fun _ => hct⟩
  · have h₁ := flag hP
    have g := gB h₁.f.2.2.2.1
    exact ⟨⟨hp, h₁.dc, g.1, h₁.f.2.2.1⟩, h₁.m.r15, fun ho => absurd ho (KeyGen.r15_eq h.m.r15 he)⟩

theorem ifEnc_tr (hK : KpkeOk K.L) {M : KMul} (F : D8Wf K) :
    RelCT isa (R K.L (Fin K)) (ifOk (K.L.kpkeEncAt M (sc oCT16) (sc K.oA) (.rbp, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ))) fun _ _ => True := by
  have W := F.toDcWfB
  refine ifOk_tr (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by rw [h₁.m.r15, h₂.m.r15, rho, rho, rho_pub pub]) ?_ fun _ _ _ => trivial
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel (dcR K.L) (dcW K.L) x y ∧ Enc16.ERT16ρ K (Decaps.dcXA W) (.rbp, 384 * K.L.k) ρ x ∧
      Enc16.ERT16ρ K (Decaps.dcXA W) (.rbp, 384 * K.L.k) ρ y) (Q := fun _ _ => True) fun ρ =>
      RelCT.mono (Enc16.tail_trT hK (show Reg.rbp ∉ argRegs by decide) (by decide) F.tl) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ _ => trivial
  rintro x y ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩
  have o₁ := KeyGen.r15_ne h₁.m.r15 hne
  have o₂ : allOk K.L.k (rho K σ₂) (K.L.k * K.L.k) := by rw [rho, ← rho_pub pub]; exact o₁
  have e₁ := Fin.ert W p₁ (h₁.step W p₁ hx.b (hx.cs .r15 (by decide)) F.fl h₁.f) o₁
  have e₂ := Fin.ert W p₂ (h₂.step W p₂ hy.b (hy.cs .r15 (by decide)) F.fl h₂.f) o₂
  exact ⟨rho K σ₁, (dc_lrel W p₁ p₂ pub h₁.dc h₂.dc).post (dcB_bases K.L) hx.b hy.b,
    ⟨_, _, _, rfl, Decaps.EIn.any e₁.i, e₁.r15, e₁.ok, e₁.mat, e₁.rr⟩, ⟨_, _, _, (rho_pub pub).symm, Decaps.EIn.any e₂.i, e₂.r15, e₂.ok, e₂.mat, e₂.rr⟩⟩

theorem DM.st {σ s : State} (h : DM K.L σ s) : St K σ 0 [fM K σ] s := ⟨h.dc, MatB16.zero _ _ _ h.r15, h.m, trivial⟩

end DjP16

open Decaps Decaps16 DjP16 in
theorem kemDecapsJ8_correct {K : Kem16} (hK : KpkeOk K.L) (c : Callee4) (hA : ArithOk c.arith) (F : D8Wf K) (T : ∀ i < Encaps.nb K.L, TOk (DecapsJ16.jblk (DecapsJ8.kJ K) i))
    (S : K.L.k = 4 → SndWf K) {b : Prog isa} (hB : BatchHOk16 b) (hctl : ctlOk (kemDecapsJ8 K c b) = true) (σ : State) (hp : (decapsK K.L).pre σ) :
    ∃ t s', Exec isa (kemDecapsJ8 K c b) σ t s' ∧ abiPreserved σ s' ∧ (decapsK K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok F.toDcWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (dec_ok hK F.toDc16Wf hp h₁ h15) fun s₂ h₂ =>
      WP.seq (WP.mono ((mat_pc F T S c hA hB).ok σ s₂ hp (DM.st h₂)) fun s₄ h₄ =>
        WP.seq (WP.mono (ifEnc_ok hK F hp h₄) fun s₅ h₅ =>
          WP.seq (WP.mono (select_okD F.toDcWfB (EncO16.sel (W := F.toDc16Wf) h₅)) fun s₆ h₆ =>
            WP.mono (topEpi_ok h₆.dc.top (h₆.hin F.toDcWfB hp)) fun s₇ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_of F.toDcWfB h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (decapsK K.L).post σ s₇))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open Decaps Decaps16 DjP16 in
theorem kemDecapsJ8_ct {K : Kem16} (hK : KpkeOk K.L) (c : Callee4) (hA : ArithOk c.arith) (F : D8Wf K) (T : ∀ i < Encaps.nb K.L, TOk (DecapsJ16.jblk (DecapsJ8.kJ K) i))
    (S : K.L.k = 4 → SndWf K) {b : Prog isa} (hB : BatchHOk16 b) : ConstantTime isa (decapsK K.L).pre (decapsK K.L).pub (kemDecapsJ8 K c b) := by
  have M := mat_pc F T S c hA hB
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemDecapsJ8
  refine RelCT.seq (relInv (I' := fun σ s => DC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok F.toDcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => St K σ 0 [fM K σ] s) (fun σ s hp hs => WP.mono (dec_ok hK F.toDc16Wf hp hs.1 hs.2) fun _ h => DM.st h)
    (dec_tr hK F.toDc16Wf)) ?_
  refine RelCT.seq (relInv (I' := Fin K) M.ok M.tr) ?_
  refine RelCT.seq (relInv (I' := EncO16 F.toDc16Wf) (fun σ s hp hs => ifEnc_ok hK F hp hs) (ifEnc_tr hK F)) ?_
  refine RelCT.seq (relInv (I' := DEnd K.L) (fun σ s _ hs => select_okD F.toDcWfB hs.sel)
    (RelCT.mono (select_tr F.toDcWfB) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, pub, h₁.sel, h₂.sel⟩) fun _ _ h => h)) ?_
  exact RelCT.mono epi_tr (fun _ _ h => h) fun _ _ _ => trivial


/-! ## The decapsulation of each implementation -/

/-- What the decapsulation with eight Keccak states needs of the layout. -/
structure DjP16.D8Ok (K : Kem16) : Prop where
  wf : DjP16.D8Wf K
  snd : K.L.k = 4 → DjP16.SndWf K
  jT : ∀ i < Encaps.nb K.L, DjP16.TOk (DecapsJ16.jblk (DecapsJ8.kJ K) i)

/-- What holds of the decapsulations with eight and with four Keccak states. -/
theorem decapsJ_of {P : Prog isa → Prop} {K : Kem16} {c : Callee4} {p : String × Prog isa} {b : Prog isa} (h8 : P (kemDecapsJ8 K c b))
    (h4 : P (kemDecapsJ16 K c p b)) : P (kemDecapsJ K c p b) := by
  unfold kemDecapsJ
  split
  · exact h8
  · exact h4

/-- Decapsulation with 16-bit polynomials, against the contract of `K` with the
first `n` bytes of `scratch`. -/
theorem decapsJ_narrow {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemDecapsJ K v.callee (m, c) b) = true) (hsat : ∃ s, (decapsK K.L).pre s) :
    Verified X86_64.target (kemDecapsJ K v.callee (m, c) b) (decapsK (narrowL K.L n)) := by
  have hsat' : ∃ s, (decapsK (narrowL K.L n)).pre s := hsat.elim fun _ hs => ⟨_, decapsK_pre hn hs⟩
  revert hctl
  unfold kemDecapsJ
  split
  · exact fun hctl => Verified.of_correct
      (kemDecapsJ8_correct (K := narrowK K n) (hK.narrow n) v.callee v.arith F8.wf F8.jT F8.snd (v.batchH16 b hb) hctl)
      (kemDecapsJ8_ct (K := narrowK K n) (hK.narrow n) v.callee v.arith F8.wf F8.jT F8.snd (v.batchH16 b hb)) (.refl hsat')
  · exact fun hctl => Verified.of_correct (kemDecapsJ16_correct (K := narrowK K n) (hK.narrow n) v F16 hs hb hctl)
      (kemDecapsJ16_ct (K := narrowK K n) (hK.narrow n) v F16 T16 hs hb) (.refl hsat')

theorem decapsSel_verified {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) (W : Decaps.DcWf K.L) {wc wd : List Nat}
    (C : KemCalls K.L wc wd) {k : Contract isa} (hk : (decapsK K.L).Implies k)
    (hctl16 : ∀ n c b, S16Ok c → BatchHOk16 b → ctlOk (kemDecapsJ K v.callee (n, c) b) = true)
    (hctl : ctlOk (kemDecaps K.L v.callee) = true) :
    Verified X86_64.target (kemDecapsSel K v.callee) k := by
  unfold kemDecapsSel
  split
  · rename_i p b hs hb
    obtain ⟨m, c⟩ := p
    exact Verified.of_implies (decapsK_widen hn (decapsJ_narrow hn hK v F16 T16 F8 hs hb
      (hctl16 m c b (v.s16 m c hs) (v.batchH16 b hb)) hk.sat_left) hk.sat_left) hk
  · exact Verified.of_correct (kemDecaps_correct v W C hctl) (kemDecaps_ct v W C) hk

/-- Decapsulation hashing `z ‖ c` in the fragments leaves `scratch` from its
`n`-th byte on as it was. -/
theorem decapsSel_keep {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemDecapsJ K v.callee (m, c) b) = true) (hsp : SpSafe (kemDecapsJ K v.callee (m, c) b))
    (hd : (kemDecapsJ K v.callee (m, c) b).x86_64Depth ≤ 32) {s : State} (hp : (decapsK K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemDecapsSel K v.callee) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  unfold kemDecapsSel at he
  rw [hs, hb] at he
  obtain ⟨-, hwr, -, -, -, -, d5, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (decapsJ_narrow hn hK v F16 T16 F8 hs hb hctl ⟨s, hp⟩) hsp hd (decapsK_pre hn hp)
    (by rw [hwr]; exact prefix2 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr d5
  · exact .inl rfl

/-- What holds of the code of each kind of implementation. -/
theorem decapsSel_of {K : Kem16} (v : Sample4Impl) {P : Prog isa → Prop}
    (h8 : ∀ b, BatchHOk16 b → P (kemDecapsJ8 K v.callee b)) (h16 : ∀ n c b, S16Ok c → BatchHOk16 b → P (kemDecapsJ16 K v.callee (n, c) b))
    (h : P (kemDecaps K.L v.callee)) : P (kemDecapsSel K v.callee) := by
  unfold kemDecapsSel
  split
  · rename_i q b hs hb
    obtain ⟨n, c⟩ := q
    exact decapsJ_of (h8 b (v.batchH16 b hb)) (h16 n c b (v.s16 n c hs) (v.batchH16 b hb))
  · exact h

end VG.Proof.MlKem.X86_64

end
