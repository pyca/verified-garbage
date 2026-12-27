module

import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import all Init.Data.Nat.Bitwise.Basic

/-! ### `MlDsa.AArch64.KeyGen.Seed4`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlKem.AArch64 (Keep Only)
open VG.Spec.MlDsa (Params Poly IPoly)
open VG.Proof.MlDsa (Reduced PolyIs polyAt poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA)
open VG.Spec.Sha3 (bytesAt)

theorem copySeed_generic {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    {j : Nat} (hsrc : inB (rbs++wbs) (sc oSA) 32 = true)
    (hdst : inB wbs (sc (oSA4+34*j)) 32 = true)
    (hsep : sepB rbs wbs (sc oSA) 32 (sc (oSA4+34*j)) 32 = true) :
    WP isa (.block (copySeed j)) s fun t =>
      PPostB S s t [(sc (oSA4+34*j),32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc (oSA4+34*j))) 32 = bytesAt s.mem (pa s (sc oSA)) 32 := by
  unfold copySeed
  refine lea_ok (by decide) _ fun s1 h1 e1 => ?_
  have eD : s1.gpr .x10 = pa s (sc (oSA4+34*j)) := e1
  have hin : Covers [⟨s.gpr .x26+BitVec.ofNat 64 oSA,32⟩] (s1.rd++s1.wr) := by
    rw [h1.rd,h1.wr]
    change Covers [⟨pa s (sc oSA),32⟩] (s.rd++s.wr)
    exact L.cR hsrc
  have hout : Covers [⟨pa s (sc (oSA4+34*j))+BitVec.ofNat 64 0,32⟩] s1.wr := by
    rw [h1.wr,VG.Proof.MlKem.AArch64.ptr_zero]
    exact L.cW hdst
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr .x26)
    (D := pa s (sc (oSA4+34*j))) (sb := .x26) (db := .x10) (so := oSA) (dO := 0) (by decide) (by decide) (by decide) (by decide)
    (by
      rw [VG.Proof.MlKem.AArch64.ptr_zero]
      change (⟨pa s (sc oSA),32⟩ : Region).Disjoint ⟨pa s (sc (oSA4+34*j)),32⟩
      exact L.disj hsep)
    (h1.get .x26) eD hin hout) fun t ⟨h2,hf,hb⟩ => ?_
  rw [VG.Proof.MlKem.AArch64.ptr_zero] at hf hb
  have ht : Keep [.x9,.x10] s t := (h1.keep.trans h2).mono (by simp)
  refine ⟨postB_of_keep ht (by decide) ?_,ht,?_⟩
  · rw [← h1.mem]; exact hf
  · rw [hb,h1.mem]

theorem copySeed_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State} (L : Lay S kgR (kgW p) s)
    {j : Nat} (hj : j < 3) : WP isa (.block (copySeed j)) s fun t =>
      PPostB S s t [(sc (oSA4+34*j),32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc (oSA4+34*j))) 32 = bytesAt s.mem (pa s (sc oSA)) 32 := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  exact copySeed_generic L (by layd) (by layd) (by layd)

/-- The first `n` seeds are those of the entries from `e` on. -/
def Seeds (p : Params) (σ : State) (e n : Nat) (s : State) : Prop :=
  ∀ k < n, bytesAt s.mem (pa s (sc (oSA4+34*k))) 34 = seedA (rhoOf p σ) ((e+k)/p.ℓ) ((e+k)%p.ℓ)

end VG.Proof.MlDsa.AArch64.KeyGen

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)

theorem slots_taint (l e : Nat) :
    (taint.check (Taint.ofRegs [.x26]) (setIdx3 l e)
      (.seq (Taint.ofRegs [.x26]) (.block []) (.call (.block [])))).isSome = true := by
  with_unfolding_all rfl

end VG.Proof.MlDsa.AArch64.KeyGen

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly rejNTTPoly minBounds)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA ifp ifn masked_one masked_zero)
open VG.Spec.Sha3 (bytesAt)

theorem Seeds.eq {p : Params} {σ : State} {e n : Nat} {s : State} (h : Seeds p σ e n s) {k : Nat} (hk : k < n) :
    seed4 s.mem (pa s (sc oSA4)) k = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSA4) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSA4 + 34 * k)) from sc_add _ _ _]
  exact h k hk

/-- Two runs' seeds are the same, as they are made of `ρ`. -/
theorem Seeds.same {p : Params} {σ σ' : State} (hρ : rhoOf p σ = rhoOf p σ') {e : Nat} {s s' : State} :
    ∀ {n : Nat}, Seeds p σ e n s → Seeds p σ' e n s' →
      bytesAt s.mem (pa s (sc oSA4)) (34 * n) = bytesAt s'.mem (pa s' (sc oSA4)) (34 * n)
  | 0, _, _ => rfl
  | n + 1, h, h' => by
    rw [Nat.mul_succ, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
      Seeds.same hρ (fun k hk => h k (Nat.lt_succ_of_lt hk)) fun k hk => h' k (Nat.lt_succ_of_lt hk),
      sc_add, sc_add, h n (Nat.lt_succ_self n), h' n (Nat.lt_succ_self n), hρ]

theorem bytes102 (m : Mem) (P : Addr) : bytesAt m P 102 = bytesAt m P 34 ++ bytesAt m (P + BitVec.ofNat 64 34) 34 ++
    bytesAt m (P + BitVec.ofNat 64 68) 34 := by
  rw [show 102 = 34 + 68 from rfl, Proof.MlKem.bytesAt_add,
    show 68 = 34 + 34 from rfl, Proof.MlKem.bytesAt_add]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, List.append_assoc, Nat.reduceAdd]

/-! ## The polynomials -/

theorem coeffAt_poly4 (m : Mem) (a : Addr) (k j : Nat) : coeffAt m (poly4 a k) j = coeffAt m a (256 * k + j) := by
  unfold coeffAt poly4
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * k + 4 * j = 4 * (256 * k + j) by omega_using []]

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (aP e)) k = pa s (aP (e + k)) := by
  unfold poly4
  rw [show pa s (aP e) + BitVec.ofNat 64 (1024 * k) = pa s (sc (oP e + 1024 * k)) from sc_add _ _ _,
    show oP e + 1024 * k = oP (e + k) by simp only [oP]; omega_using []]

theorem wP_poly4 {p : Params} {r e : Nat} (h : p.ℓ * r ≤ e) (s : State) (k : Nat) :
    poly4 (pa s (wP p r e)) k = pa s (wP p r (e + k)) := by
  unfold wP
  rw [pa_poly4, show p.ℓ + p.k + 1 + (e - p.ℓ * r) + k = p.ℓ + p.k + 1 + (e + k - p.ℓ * r) by omega_using [h]]

/-- One bound for `n` polynomials. -/
theorem bounds {ρ : Nat → List Byte} {x : Nat → Poly} : ∀ n : Nat, (∀ k < n, ∃ b : Spec.MlDsa.Bounds,
    rejNTTPoly b.rejNTT (ρ k) = some (x k)) → ∃ N : Nat, ∀ k < n, rejNTTPoly N (ρ k) = some (x k)
  | 0, _ => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨N, hN⟩ := bounds n fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨b, hb⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max N b.rejNTT, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left _ _) (hN k hk)
    · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right _ _) hb

/-- The check is the same for every offset: its hint is computed once, for offset 0. -/
theorem maskPub_taint : ∀ N ∈ [512, 768], ∀ j < 80, (taint.check (Taint.ofRegs [.x26])
    (VG.Impl.MlDsa.AArch64.Optimized.MatrixMask.code (sc (oP j)) N)
    (VG.Taint.hintOf taint (Taint.ofRegs [.x26]) (VG.Impl.MlDsa.AArch64.Optimized.MatrixMask.code (sc 0) N))).isSome = true := by
  decide +kernel

/-- Two runs with the same buffer at `r` and the same result of a sampler. -/
abbrev MaskPubAt (r : Reg) (x y : State) : Prop :=
  (x.sp = y.sp ∧ ∀ r' ∈ [r],x.gpr r' = y.gpr r') ∧ (x.gpr .x0).setWidth 32 = (y.gpr .x0).setWidth 32

/-- What `maskPub` leaks, after a sampler whose result is public. -/
abbrev MaskPub : State → State → Prop := MaskPubAt .x26

/-- `maskPub` is constant time wherever the taint analysis proves its code so. -/
theorem maskPubAt_tr {N : Nat} {a : Ptr} {r : Reg} (hr : r ∉ [Reg.x24]) {hc : VG.Taint.Hint AArch64.Taint.T}
    (h : (taint.check (Taint.ofRegs [r]) (VG.Impl.MlDsa.AArch64.Optimized.MatrixMask.code a N) hc).isSome = true) :
    RelCT isa (MaskPubAt r) (.seq (.block and24) (maskPub a N)) fun _ _ => True := by
  refine RelCT.seq (R := MaskPubAt r)
    (RelCT.postDep (F := VG.Proof.MlKem.AArch64.Only [.x24]) (block_nomem_tr fun i hi _ => by
      simp only [and24,List.mem_singleton] at hi; subst hi; rfl)
      (fun x y _ => ⟨WP.mono (and24_ok x) fun _ h => h.1,WP.mono (and24_ok y) fun _ h => h.1⟩)
      fun x y x' y' h hx hy => ⟨⟨by rw [hx.sp,hy.sp]; exact h.1.1,fun r' hr' => ?_⟩,
        by rw [hx.get .x0,hy.get .x0]; exact h.2⟩)
    (RelCT.ite (fun x y h => congrArg (fun w : BitVec 32 => some (w != 0)) h.2)
      (RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial)
      (RelCT.mono (taintRel [r] (fun _ _ h => h) h) (fun _ _ h => h.1.1) fun _ _ h => h))
  have e := h.1.2 r' hr'
  simp only [List.mem_singleton] at hr'
  subst hr'
  rw [hx.get _ hr,hy.get _ hr]; exact e

theorem maskPub_tr {N : Nat} (hN : N ∈ [512, 768]) {j : Nat} (hj : j < 80) :
    RelCT isa MaskPub (.seq (.block and24) (maskPub (aP j) N)) fun _ _ => True :=
  maskPubAt_tr (by decide) (maskPub_taint N hN j hj)

theorem mask3_tr {j : Nat} (hj : j < 80) :
    RelCT isa MaskPub (.seq (.block and24) (mask3 (aP j))) fun _ _ => True := maskPub_tr (by decide) hj

theorem maskPub_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {a : Ptr} {N : Nat}
    (hpos : 0 < N) (hN : N ≤ 64) (hw : inB wbs a (64 * N) = true) (hin : inB (rbs ++ wbs) a (64 * N) = true)
    (hr : (s.gpr .x0).setWidth 32 = 0 ∨ (s.gpr .x0).setWidth 32 = 1) :
    WP isa (maskPub a (16 * N)) s fun t => PPostB S s t [(a, 64 * N)] ∧
      VG.Proof.MlKem.AArch64.Keep [.x1,.x2,.x8,.x9,.x16,.x17,.x30] s t ∧ ∀ i < 16 * N, coeffAt t.mem (pa s a) i =
        if (s.gpr .x0).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 := by
  refine WP.ite _ rfl (fun h => WP.block_nil ?_) fun _ =>
    Optimized.MatrixMask.mask_ok L (N := N) hpos hN hw hin hr
  have h1 : (s.gpr .x0).setWidth 32 = 1 := hr.resolve_left fun h0 => by
    rw [show s.read .w .x0 = (s.gpr .x0).setWidth 32 from rfl,h0] at h; exact absurd h (by decide)
  exact ⟨postB_of_keep (VG.Proof.MlKem.AArch64.Keep.refl [] s) (by decide) (Frame.refl _ _),(VG.Proof.MlKem.AArch64.Keep.refl [] s).mono (by decide),
    fun i _ => by rw [h1,ite_eq_left rfl]⟩

theorem mask3_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {a : Ptr}
    (hw : inB wbs a 3072 = true) (hin : inB (rbs ++ wbs) a 3072 = true)
    (hr : (s.gpr .x0).setWidth 32 = 0 ∨ (s.gpr .x0).setWidth 32 = 1) :
    WP isa (mask3 a) s fun t => PPostB S s t [(a,3072)] ∧
      VG.Proof.MlKem.AArch64.Keep [.x1,.x2,.x8,.x9,.x16,.x17,.x30] s t ∧ ∀ i < 768,coeffAt t.mem (pa s a) i =
        if (s.gpr .x0).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 :=
  maskPub_ok L (N := 48) (by decide) (by decide) hw hin hr

/-- What masking the `n` polynomials a sampler wrote does, after its result `w0` is ANDed into `x24`. -/
theorem mask_tail_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {a : Ptr} {n : Nat} (hn : 0<n) (hn4 : n≤4)
    (hw : inB wbs a (64*(16*n)) = true) (hin : inB (rbs++wbs) a (64*(16*n)) = true)
    (hr : (s.gpr .x0).setWidth 32=0 ∨ (s.gpr .x0).setWidth 32=1) :
    WP isa (.seq (.block and24) (maskPub a (16*(16*n)))) s fun t => PPostB S s t [(a,64*(16*n))] ∧
      t.gpr .x24=((s.gpr .x24).setWidth 32 &&& (s.gpr .x0).setWidth 32).setWidth 64 ∧
      ∀k<n,∀i<256,coeffAt t.mem (poly4 (pa s a) k) i =
        if (s.gpr .x0).setWidth 32=1 then coeffAt s.mem (poly4 (pa s a) k) i else 0 := by
  refine WP.seq (WP.mono (and24_ok s) fun u ⟨hu,e24⟩ => ?_)
  have hPu : PPostB S s u [] := postB_of_keep hu.keep (by decide) (by rw [hu.mem]; exact Frame.refl _ _)
  refine WP.mono (maskPub_ok (L.post hPu) (a := a) (N := 16*n) (by omega_using [hn]) (by omega_using [hn4]) hw hin
    (by rw [hu.get .x0]; exact hr)) fun t ⟨hP,k,hco⟩ => ?_
  have hk := L.ptrBs hin
  have eu : pa u a=pa s a := hPu.pa hk
  rw [hu.get .x0,eu,hu.mem] at hco
  refine ⟨PPostB.app hPu hP (fun w hw => by rw [List.mem_singleton.mp hw]; exact hk),by rw [k.get .x24,e24],fun k hk i hi => ?_⟩
  rw [coeffAt_poly4,coeffAt_poly4]
  exact hco _ (by omega_using [hk, hi])

end VG.Proof.MlDsa.AArch64.KeyGen
