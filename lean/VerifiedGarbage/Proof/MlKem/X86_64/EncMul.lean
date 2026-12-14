module

public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on x86-64: `vg_mlkem_encrypt_mul`

`encryptMul B k` (`Impl/MlKem/X86_64/KpkeMul.lean`), as `decryptMul`
(`DecMul.lean`) with an accumulator per output, at `u[i]`: the prologue
saves the callee-saved registers in `scratch` and keeps the pointers in
registers; `startE` sets up the table and the `k + 1` accumulators of zero
(`startE_ok`); after `j` iterations of the outer loop, accumulator `i < k`
holds the first `j` terms of `Â^⊺ ∘ ŷ`'s entry `i` (its column `i` of `Â`,
`colE`), and accumulator `k` those of `t̂^⊺ ∘ ŷ` (`EInv`); an iteration
computes `ŷ[j] = NTT(y[j])`, adds `Â[j, i] ×_T ŷ[j]` to each accumulator
`i < k` (`LInv`, `innerStep_ok`, a loop counted in the low byte of `r14`), then `t̂[j] ×_T ŷ[j]` to
accumulator `k` (`termE_ok`); the last loop computes `NTT⁻¹` of each
accumulator, to `u[i]` (`invStep_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open DecMul (sub_c sub_c0 sub_v in_c in_c0 in_v dis_cc cov_one sx1024 sx2048)

/-- `vg_mlkem*_encrypt_mul(u = rdi, a = rsi, t = rdx, y = rcx, scratch = r8)` of rank `k`, with
`Â` stored at `a` in the region `aR a`, reduced as `aRed` says, as the matrix `aMat`, and `y`
stored at `y` in the region `yR y`, reduced as `yRed` says, as the vector `yVec`. -/
def encMulKG (k : Nat) (aR : Addr → Region) (aRed : Mem → Addr → Prop) (aMat : Mem → Addr → List (List Poly))
    (yR : Addr → Region) (yRed : Mem → Addr → Prop) (yVec : Mem → Addr → List Poly) : Contract isa where
  pre s :=
    s.rd = [aR (s.gpr .rsi), vR (s.gpr .rdx) k, yR (s.gpr .rcx)] ∧
    s.wr = [vR (s.gpr .rdi) (k + 1), cR (s.gpr .r8)] ∧
    (vR (s.gpr .rdi) (k + 1)).Disjoint (aR (s.gpr .rsi)) ∧
    (vR (s.gpr .rdi) (k + 1)).Disjoint (vR (s.gpr .rdx) k) ∧
    (vR (s.gpr .rdi) (k + 1)).Disjoint (yR (s.gpr .rcx)) ∧
    (vR (s.gpr .rdi) (k + 1)).Disjoint (cR (s.gpr .r8)) ∧
    (aR (s.gpr .rsi)).Disjoint (cR (s.gpr .r8)) ∧ (vR (s.gpr .rdx) k).Disjoint (cR (s.gpr .r8)) ∧
    (yR (s.gpr .rcx)).Disjoint (cR (s.gpr .r8)) ∧
    (retR s).Disjoint (vR (s.gpr .rdi) (k + 1)) ∧ (retR s).Disjoint (aR (s.gpr .rsi)) ∧
    (retR s).Disjoint (vR (s.gpr .rdx) k) ∧ (retR s).Disjoint (yR (s.gpr .rcx)) ∧
    (retR s).Disjoint (cR (s.gpr .r8)) ∧
    aRed s.mem (s.gpr .rsi) ∧ VecReduced s.mem (s.gpr .rdx) k ∧ yRed s.mem (s.gpr .rcx)
  post s s' :=
    VecIs s'.mem (s.gpr .rdi) (k + 1)
      (((mulMatTVec k (aMat s.mem (s.gpr .rsi)) ((yVec s.mem (s.gpr .rcx)).map ntt)).map nttInv) ++
        [nttInv (dot (vecAt s.mem (s.gpr .rdx) k) ((yVec s.mem (s.gpr .rcx)).map ntt))])
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `encMulKG` with `y` as `k` polynomials of `u32`s. -/
abbrev encMulKA (k : Nat) (aR : Addr → Region) (aRed : Mem → Addr → Prop) (aMat : Mem → Addr → List (List Poly)) :
    Contract isa :=
  encMulKG k aR aRed aMat (fun p => vR p k) (fun m p => VecReduced m p k) (fun m p => vecAt m p k)

/-- `encMulKA` with `Â` as `k²` polynomials of `u32`s. -/
abbrev encMulK (k : Nat) : Contract isa :=
  encMulKA k (fun p => vR p (k * k)) (fun m p => VecReduced m p (k * k)) (fun m p => matAt m p k)

/-- `vg_mlkem_encrypt_mul(u = rdi, a = rsi, t = rdx, y = rcx, scratch = r8, k = r9)`, of rank `k`:
`encMulK k`, with `k` in `r9`. -/
def encMulRK (k : Nat) : Contract isa where
  pre s := (encMulK k).pre s ∧ s.gpr .r9 = BitVec.ofNat 64 k
  post := (encMulK k).post
  pub := (encMulK k).pub

/-- `encMulKG` with `Â` as `k²` polynomials of `u16`s and `y` as `k`. -/
abbrev encMulK16 (k : Nat) : Contract isa :=
  encMulKG k (fun p => ⟨p, 512 * (k * k)⟩) (fun m p => VecReducedW 16 m p (k * k)) (fun m p => matAtW 16 m p k)
    (fun p => ⟨p, 512 * k⟩) (fun m p => VecReducedW 16 m p k) (fun m p => vecAtW 16 m p k)

namespace EncMul

/-! ## Columns of the matrix -/

/-- Column `i` of the matrix at `p`: `Â[j, i]` for each row `j`. -/
abbrev colE (m : Mem) (p : Addr) (k i : Nat) : List Poly := (matAt m p k).map fun row => row.getD i zero

theorem colE_length (m : Mem) (p : Addr) (k i : Nat) : (colE m p k i).length = k := by
  simp [colE, matAt]

theorem colE_get (m : Mem) (p : Addr) {k i j : Nat} (hi : i < k) (hj : j < k) :
    (colE m p k i)[j]! = polyAt m (p + BitVec.ofNat 64 (1024 * (k * j + i))) := by
  rw [getElem!_pos _ j (by rw [colE_length]; exact hj)]
  simp only [colE, matAt, List.getElem_map, List.getElem_range, vecAt, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem mulMatTVec_getD (m : Mem) (p : Addr) (k : Nat) (v : List Poly) {i : Nat} (hi : i < k) :
    ((mulMatTVec k (matAt m p k) v).map nttInv).getD i zero = nttInv (dot (colE m p k i) v) := by
  simp [mulMatTVec, colE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

theorem mulMatTVec_length (m : Mem) (p : Addr) (k : Nat) (v : List Poly) :
    ((mulMatTVec k (matAt m p k) v).map nttInv).length = k := by
  simp [mulMatTVec]

/-! ## Regions -/

/-- The 256 bytes of `scratch` from 3072, where the registers are kept. -/
abbrev hiR (C : Addr) : Region := ⟨C + BitVec.ofNat 64 3072, 256⟩

theorem hi_dis_c {C : Addr} {o : Nat} (ho : o ≤ 2048) : (hiR C).Disjoint (pR (C + BitVec.ofNat 64 o)) :=
  Offset.disjoint C (.inr (by omega_using [ho])) (by omega_using []) (by omega_using [ho])

theorem hi_dis_c0 (C : Addr) : (hiR C).Disjoint (pR C) := Offset.disjoint_base C (by omega_using []) (by omega_using [])

theorem hi_dis_tab (C : Addr) : (hiR C).Disjoint (tabR C) := Offset.disjoint C (.inl (by omega_using [])) (by omega_using []) (by omega_using [])

theorem sub_hi {C : Addr} {d n : Nat} (h3 : 3072 ≤ d) (h8 : d + n ≤ 3328) :
    Region.Sub ⟨C + BitVec.ofNat 64 d, n⟩ (hiR C) :=
  Offset.sub C h3 (by omega_using [h8])

/-! ## A product added to an accumulator -/

section
variable {B : Bodies} {R : AccRep} {T : TabRep} (hB : BodiesOk B R T)
include hB

set_option linter.unusedSimpArgs false in
/-- `prodAcc B f o`: the product of the polynomial `f` points `rsi` at with
the one at `scratch + 1024`, added to accumulator `o` at `rbp`. -/
theorem prodAcc_ok {f : List Instr} {o : Nat} (ho : 1024 * o < 2 ^ 31) {s : State} {C F P : Addr} {A : Poly}
    (hbx : s.gpr .rbx = C) (hbp : s.gpr .rbp + BitVec.ofNat 64 (1024 * o) = P)
    (hset : WP isa (.block (([.mov .rdi (.reg .rbp), .alu .add .rdi (.imm (BitVec.ofNat 32 (1024 * o)))] : List Instr) ++
      f ++ ([.mov .rdx (.reg .rbx), .alu .add .rdx (.imm 1024), .mov .rcx (.reg .rbx)] : List Instr))) s fun s1 =>
      s1.gpr .rdi = P ∧ s1.gpr .rsi = F ∧ s1.gpr .rdx = C + BitVec.ofNat 64 1024 ∧
        s1.gpr .rcx = C ∧ s1.mem = s.mem ∧ Keep [.rdi, .rsi, .rdx, .rcx] s s1)
    (hcov : Covers [pR F, pR (C + BitVec.ofNat 64 1024), tabR C, pR P, pR C, tmpR C] (s.rd ++ s.wr))
    (hw : Covers [pR P, pR C, tmpR C] s.wr)
    (hFC : (pR F).Disjoint (cR C)) (hPC : (pR P).Disjoint (cR C)) (hPF : (pR P).Disjoint (pR F))
    (hrF : (retR s).Disjoint (pR F)) (hrP : (retR s).Disjoint (pR P)) (hrC : (retR s).Disjoint (cR C))
    (rG : Reduced s.mem F) (rY : Reduced s.mem (C + BitVec.ofNat 64 1024)) (hT : T.is s.mem C)
    (hA : R.is s.mem P A) :
    WP isa (KpkeMul.prodAcc B f o) s fun s' =>
      R.is s'.mem P (add A (multiplyNTTs (polyAt s.mem F) (polyAt s.mem (C + BitVec.ofNat 64 1024)))) ∧
      Frame [pR P, pR C, tmpR C] s.mem s'.mem ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hcov' : ∀ Q ∈ [pR F, pR (C + BitVec.ofNat 64 1024), tabR C, pR P, pR C, tmpR C],
      Covers [Q] (s.rd ++ s.wr) := fun Q hQ a n h => hcov a n (let ⟨r, hr, hc⟩ := h; ⟨r, by
        simp only [List.mem_singleton] at hr; subst hr; exact hQ, hc⟩)
  obtain hw' : ∀ Q ∈ [pR P, pR C, tmpR C], Covers [Q] s.wr := fun Q hQ a n h =>
    hw a n (let ⟨r, hr, hc⟩ := h; ⟨r, by simp only [List.mem_singleton] at hr; subst hr; exact hQ, hc⟩)
  obtain pd := DecMul.prod_dis C
  unfold KpkeMul.prodAcc
  refine WP.seq (WP.mono hset fun s3 ⟨h3di, h3si, h3dx, h3cx, hm3, k3⟩ => ?_)
  obtain hsp3 : s3.gpr .rsp = s.gpr .rsp := cs (by decide) k3 .rsp (by decide)
  obtain hbx3 : s3.gpr .rbx = C := by rw [cs (by decide) k3 .rbx (by decide), hbx]
  obtain hbp3 : s3.gpr .rbp + BitVec.ofNat 64 (1024 * o) = P := by rw [cs (by decide) k3 .rbp (by decide), hbp]
  refine WP.inline (k := mulAccK R T o) (hB.mulAcc o ho) (rd := [pR F, pR (C + BitVec.ofNat 64 1024), tabR C])
    (wr := [pR P, pR C, tmpR C]) ?_ ?_ ?_
    (fun s4 hrd4 hwr4 habi4 hf4 _ hpost4 => ?_) (hB.nc.2.2.2 o)
  · simp only [mulAccK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h3di, h3si, h3dx, h3cx, hsp3, hbx3, hbp3, hm3, retR]
    exact ⟨trivial, trivial, hPF, hPC.sub_right (sub_c (by decide)), hPC.sub_right (sub_c0 _),
      hPC.sub_right (sub_c (by decide)), hPC.sub_right (sub_c (by decide)), hFC.sub_right (sub_c0 _),
      hFC.sub_right (sub_c (by decide)), pd.1, pd.2.1, pd.2.2.1, pd.2.2.2.1, pd.2.2.2.2,
      hrP, hrF, hrC.sub_right (sub_c (by decide)), hrC.sub_right (sub_c0 _),
      hrC.sub_right (sub_c (by decide)), hrC.sub_right (sub_c (by decide)), trivial, trivial, rG, rY, hT, ⟨_, hA⟩⟩
  · rw [k3.2.1, k3.2.2]
    exact (hcov' _ (by simp)).cons ((hcov' _ (by simp)).cons ((hcov' _ (by simp)).cons ((hcov' _ (by simp)).cons
      ((hcov' _ (by simp)).cons ((hcov' _ (by simp)).cons Covers.nil)))))
  · rw [k3.2.2]
    exact (hw' _ (by simp)).cons ((hw' _ (by simp)).cons ((hw' _ (by simp)).cons Covers.nil))
  simp only [mulAccK, State.withRegions_gpr, State.withRegions_mem, h3di, h3si, h3dx, hm3] at hpost4
  rw [hm3] at hf4
  exact ⟨hpost4 A hA, hf4, fun r hr => by rw [habi4.1 r hr, cs (by decide) k3 r hr], by rw [hrd4, k3.2.1],
    by rw [hwr4, k3.2.2]⟩

end

/-- A loop whose body leaves ZF set exactly after its `N`-th run. -/
theorem loop_until {body : Prog isa} {N : Nat} (hN0 : 0 < N) (Inv : Nat → State → Prop) {Q : State → Prop}
    (hbody : ∀ i < N, ∀ s, Inv i s → WP isa body s fun s' => Inv (i + 1) s' ∧ s'.zf = some (decide (i + 1 = N)))
    (hQ : ∀ s, Inv N s → Q s) {s : State} (h0 : Inv 0 s) :
    WP isa (.loop body .ne) s Q := by
  refine WP.loop (M := isa) (fun n s => ∃ i, n = N - i ∧ i < N ∧ Inv i s) ?_ N s ⟨0, rfl, hN0, h0⟩
  rintro n s ⟨i, rfl, hi, hI⟩
  refine WP.mono (hbody i hi s hI) fun s' ⟨hI', hz'⟩ => ?_
  have hev : isa.eval .ne s' = some (!decide (i + 1 = N)) := by simp only [eval, hz', Option.map_some]
  by_cases he : i + 1 = N
  · subst he
    exact .inl ⟨by rw [hev]; simp, hQ s' hI'⟩
  · exact .inr ⟨by rw [hev]; simp [he], N - (i + 1), by omega_using [hi], i + 1, rfl,
      by omega_using [hi, he], hI'⟩

/-- The count in `r14` while the inner loop runs: the bits from 8 on count
the outer loop's iterations left (`c`), the low byte the inner loop's (`d`). -/
theorem r14_test {c d : Nat} (hd : d < 256) (hc : c * 256 + d < 2 ^ 64) :
    (BitVec.ofNat 64 (c * 256 + d) &&& 255 == 0) = decide (d = 0) := by
  have e : (BitVec.ofNat 64 (c * 256 + d) &&& 255) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (by omega_using [hd]), show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega_using [hd]
  rw [e]
  by_cases h : d = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hd])] at this
    exact h this

theorem sx255 : BitVec.signExtend 64 (255 : BitVec 32) = BitVec.ofNat 64 255 := by decide
theorem sx256 : BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 := by decide
/-- `r14` while `encrypt_mul` runs: the rank `k` from bit 16, the outer
loop's count `c` in bits 8 to 15, the inner loop's `d` in the low byte. -/
abbrev r14v (k c d : Nat) : BitVec 64 := BitVec.ofNat 64 ((256 * k + c) * 256 + d)

theorem r14v_lt {k c d : Nat} (hk : k ≤ 4) (hc : c < 256) (hd : d < 256) : (256 * k + c) * 256 + d < 2 ^ 64 := by
  omega_using [hk, hc, hd]

theorem r14v_shr {k c d : Nat} (hk : k ≤ 4) (hc : c < 256) (hd : d < 256) :
    r14v k c d >>> 16 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (r14v_lt hk hc hd),
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [hk])]
  omega_using [hc, hd]

theorem r14v_sub1 {k c d : Nat} (hk : k ≤ 4) (hc : c < 256) (hd : d < 256) (h0 : 0 < d) :
    r14v k c d - 1 = r14v k c (d - 1) := by
  rw [ofNat64_pred (by omega_using [h0]) (r14v_lt hk hc hd)]
  congr 1; omega_using [h0]

theorem r14v_test {k c d : Nat} (hk : k ≤ 4) (hc : c < 256) (hd : d < 256) :
    (r14v k c d &&& 255 == 0) = decide (d = 0) :=
  r14_test hd (r14v_lt hk hc hd)

theorem r14v_add (k c d x : Nat) :
    r14v k c d + BitVec.ofNat 64 x = r14v k c (d + x) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem r14v_sub256 {k c : Nat} (hk : k ≤ 4) (hc : c < 256) (h0 : 0 < c) :
    r14v k c 0 - BitVec.ofNat 64 256 = r14v k (c - 1) 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [hk, hc, h0]

theorem k1_shl10 {k : Nat} (hk : k ≤ 4) : (BitVec.ofNat 64 k + 1) <<< 10 = BitVec.ofNat 64 (1024 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega_using [hk]

theorem k_shl10 {k : Nat} (hk : k ≤ 4) : BitVec.ofNat 64 k <<< 10 = BitVec.ofNat 64 (1024 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega_using [hk]

theorem r14v_init {k : Nat} (hk : k ≤ 4) :
    (BitVec.ofNat 64 k <<< 8 + BitVec.ofNat 64 k) <<< 8 = r14v k k 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega_using [hk]

theorem k1_ofNat (k : Nat) : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem r14v_cmp {k c : Nat} (hk : k ≤ 4) (hc : c < 256) :
    (r14v k c 0 - BitVec.ofNat 64 k <<< 16 == 0) = decide (c = 0) := by
  have e : r14v k c 0 - BitVec.ofNat 64 k <<< 16 = BitVec.ofNat 64 (256 * c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega_using [hk, hc]
  rw [e]
  by_cases h : c = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hc]), show (0 : BitVec 64).toNat = 0 from rfl] at this
    exact h (by omega_using [this])


/-! ## The loops -/

section
variable (k : Nat) (s₀ : State)

abbrev uP : Addr := s₀.gpr .rdi
abbrev aP : Addr := s₀.gpr .rsi
abbrev tP : Addr := s₀.gpr .rdx
abbrev yP : Addr := s₀.gpr .rcx
abbrev cP : Addr := s₀.gpr .r8
abbrev yv : List Poly := (vecAt s₀.mem (yP s₀) k).map ntt
abbrev tv : List Poly := vecAt s₀.mem (tP s₀) k

/-- The first `j` terms of sum `i`. -/
def accE (j i : Nat) : Poly :=
  if i < k then dotP (colE s₀.mem (aP s₀) k i) (yv k s₀) j else dotP (tv k s₀) (yv k s₀) j

/-- What the loops keep. -/
structure Base (s : State) : Prop where
  rbx : s.gpr .rbx = cP s₀
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem s.mem
  saved : Spill.Saved s.mem (cP s₀) s₀.gpr KpkeMul.slots

/-- After `j` iterations of the outer loop. -/
structure EInv (R : AccRep) (T : TabRep) (j : Nat) (s : State) : Prop extends Base k s₀ s where
  rbp : s.gpr .rbp = uP s₀
  r12 : s.gpr .r12 = aP s₀ + BitVec.ofNat 64 (1024 * (k * j))
  r13 : s.gpr .r13 = yP s₀ + BitVec.ofNat 64 (1024 * j)
  r15 : s.gpr .r15 = tP s₀ + BitVec.ofNat 64 (1024 * j)
  tab : T.is s.mem (cP s₀)
  acc : ∀ i < k + 1, R.is s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i)) (accE k s₀ j i)

/-- After the terms `j` of the first `i` sums: `rbp` at accumulator `i`,
`r12` at `Â[j, i]`, and `r14` counting both loops down. -/
structure LInv (R : AccRep) (T : TabRep) (j i : Nat) (s : State) : Prop extends Base k s₀ s where
  r14 : s.gpr .r14 = r14v k (k - j) (k - i)
  rbp : s.gpr .rbp = uP s₀ + BitVec.ofNat 64 (1024 * i)
  r12 : s.gpr .r12 = aP s₀ + BitVec.ofNat 64 (1024 * (k * j + i))
  r13 : s.gpr .r13 = yP s₀ + BitVec.ofNat 64 (1024 * j)
  r15 : s.gpr .r15 = tP s₀ + BitVec.ofNat 64 (1024 * j)
  yh : PolyIs s.mem (cP s₀ + BitVec.ofNat 64 1024) ((yv k s₀)[j]!)
  tab : T.is s.mem (cP s₀)
  acc : ∀ i' < k + 1, R.is s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i'))
    (if i' < i then accE k s₀ (j + 1) i' else accE k s₀ j i')

end

/-- After `NTT⁻¹` of the first `i` sums. -/
structure VInv (R : AccRep) (k : Nat) (s₀ : State) (i : Nat) (s : State) : Prop extends Base k s₀ s where
  rbp : s.gpr .rbp = uP s₀ + BitVec.ofNat 64 (1024 * i)
  done : ∀ i' < i, PolyIs s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) (nttInv (accE k s₀ k i'))
  acc : ∀ i', i ≤ i' → i' < k + 1 → R.is s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) (accE k s₀ k i')

theorem accE_succ {k : Nat} {s₀ : State} {j i : Nat} (hj : j < k) (hi : i < k) :
    accE k s₀ (j + 1) i = add (accE k s₀ j i)
      (multiplyNTTs (polyAt s₀.mem (aP s₀ + BitVec.ofNat 64 (1024 * (k * j + i)))) ((yv k s₀)[j]!)) := by
  simp only [accE, ifp hi]
  rw [dotP_succ (by rw [colE_length]; exact hj) (by rw [List.length_map, vecAt_length]; exact hj), colE_get _ _ hi hj]

theorem accE_succ_t {k : Nat} {s₀ : State} {j : Nat} (hj : j < k) :
    accE k s₀ (j + 1) k = add (accE k s₀ j k)
      (multiplyNTTs (polyAt s₀.mem (tP s₀ + BitVec.ofNat 64 (1024 * j))) ((yv k s₀)[j]!)) := by
  simp only [accE, ifn (Nat.lt_irrefl k)]
  rw [dotP_succ (by rw [vecAt_length]; exact hj) (by rw [List.length_map, vecAt_length]; exact hj), vecAt_get _ _ hj]

/-! ## Regions of the arguments -/

section
variable {k : Nat} {s₀ : State} {aR : Addr → Region} {aRed : Mem → Addr → Prop}
  {aMat : Mem → Addr → List (List Poly)} {yR : Addr → Region} {yRed : Mem → Addr → Prop}
  {yVec : Mem → Addr → List Poly} (hp : (encMulKG k aR aRed aMat yR yRed yVec).pre s₀) (hk : k ≤ 4)
include hp

theorem dUC : (vR (uP s₀) (k + 1)).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.1
theorem dAC : (aR (aP s₀)).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.1
theorem dTC : (vR (tP s₀) k).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.1
theorem dYC : (yR (yP s₀)).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.1
theorem rU : (retR s₀).Disjoint (vR (uP s₀) (k + 1)) := hp.2.2.2.2.2.2.2.2.2.1
theorem rA : (retR s₀).Disjoint (aR (aP s₀)) := hp.2.2.2.2.2.2.2.2.2.2.1
theorem rT : (retR s₀).Disjoint (vR (tP s₀) k) := hp.2.2.2.2.2.2.2.2.2.2.2.1
theorem rC : (retR s₀).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

omit hp in
/-- A polynomial of `a`, `t` or `y` in memory that differs from the start only in `u` and `scratch`. -/
theorem in_frame {m : Mem} (hf : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem m) {p : Addr} {n e : Nat}
    (he : e < n) (hU : (vR (uP s₀) (k + 1)).Disjoint (vR p n)) (hC : (vR p n).Disjoint (cR (cP s₀)))
    (hr : VecReduced s₀.mem p n) :
    PolyIs m (p + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (p + BitVec.ofNat 64 (1024 * e))) := by
  refine polyIs_frame hf (fun r hr' => ?_) ⟨hr e he, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · exact (hU.sub_right (sub_v _ he)).symm
  · exact hC.sub_left (sub_v _ he)

theorem t_frame {m : Mem} (hf : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem m) {e : Nat} (he : e < k) :
    PolyIs m (tP s₀ + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (tP s₀ + BitVec.ofNat 64 (1024 * e))) :=
  in_frame hf he hp.2.2.2.1 (dTC hp :) hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

omit hp in
include hk in
theorem dUU {i i' : Nat} (hi : i < k + 1) (hi' : i' < k + 1) (hne : i ≠ i') :
    (pR (uP s₀ + BitVec.ofNat 64 (1024 * i))).Disjoint (pR (uP s₀ + BitVec.ofNat 64 (1024 * i'))) :=
  Offset.disjoint _ (by omega_using [hne]) (by omega_using [hk, hi]) (by omega_using [hk, hi'])

theorem dUhi {i : Nat} (hi : i < k + 1) : (hiR (cP s₀)).Disjoint (pR (uP s₀ + BitVec.ofNat 64 (1024 * i))) := by
  obtain h1 := (dUC hp :).sub_left (sub_v _ hi)
  obtain h2 : Region.Sub (hiR (cP s₀)) (cR (cP s₀)) := sub_c (by decide)
  exact (h1.sub_right h2).symm

end

section
variable {k : Nat} {s₀ : State} (hp : (encMulK k).pre s₀)
include hp

theorem a_frame {m : Mem} (hf : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem m) {e : Nat} (he : e < k * k) :
    PolyIs m (aP s₀ + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (aP s₀ + BitVec.ofNat 64 (1024 * e))) :=
  in_frame hf he hp.2.2.1 (dAC hp :) hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end

section
variable {k : Nat} {s₀ : State} {aR : Addr → Region} {aRed : Mem → Addr → Prop}
  {aMat : Mem → Addr → List (List Poly)} (hp : (encMulKA k aR aRed aMat).pre s₀)
include hp

theorem y_frame {m : Mem} (hf : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem m) {e : Nat} (he : e < k) :
    PolyIs m (yP s₀ + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (yP s₀ + BitVec.ofNat 64 (1024 * e))) :=
  in_frame hf he hp.2.2.2.2.1 (dYC hp :) hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

/-! ## Steps that write `u` and the first three quarters of `scratch` -/

theorem in_vec (p : Addr) {n j : Nat} (hn : n ≤ 64) (hj : j < n) :
    (vR p n).Contains (p + BitVec.ofNat 64 (1024 * j)) 1024 :=
  Offset.contains_base p (by have := Nat.mul_le_mul_left 1024 (show j + 1 ≤ n by omega_using [hj]); rw [Nat.mul_succ] at this; omega_using [hj])
    (by omega_using [hn, hj])

theorem Base.step {k : Nat} {s₀ s s' : State} (hb : Base k s₀ s) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hsub : ∀ r ∈ rs, Region.Sub r (vR (uP s₀) (k + 1)) ∨ Region.Sub r (cR (cP s₀)))
    (hhi : ∀ r ∈ rs, (hiR (cP s₀)).Disjoint r) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hcs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) : Base k s₀ s' :=
  ⟨by rw [hcs .rbx (by decide), hb.rbx], by rw [hcs .rsp (by decide), hb.rsp], hrd.trans hb.rd, hwr.trans hb.wr,
    hb.frame.trans (hf.sub fun r hr => (hsub r hr).elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩),
    hb.saved.frame hf fun p hp' r hr => (hhi r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1 (by
      have := (DecMul.slots_bound p hp').2; omega_using [this]))⟩

/-! ## The table and the accumulators of zero -/

/-- After the accumulators of the first `i` sums are zeroed, with the
callee-saved registers but `rbp` and `r14` as in `g`. -/
structure ZInv (k : Nat) (s₀ : State) (R : AccRep) (T : TabRep) (g : Reg → BitVec 64) (i : Nat) (s : State) : Prop
    extends Base k s₀ s where
  cs : ∀ r ∈ calleeSaved, r ≠ .rbp → r ≠ .r14 → s.gpr r = g r
  rbp : s.gpr .rbp = uP s₀ + BitVec.ofNat 64 (1024 * i)
  r14 : s.gpr .r14 = r14v k k (k + 1 - i)
  tab : T.is s.mem (cP s₀)
  acc : ∀ i' < i, R.is s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) zero

section
variable {k : Nat} {s₀ : State} (hp : (encMulK k).pre s₀) (hk : k ≤ 4) {B : Bodies} {R : AccRep} {T : TabRep}
  (hB : BodiesOk B R T)
include hp hk hB

set_option linter.unusedSimpArgs false in
/-- Accumulator `i` (at `rbp`) zeroed. -/
theorem zeroAcc_ok {i : Nat} (hi : i < k + 1) {s : State} (hb : Base k s₀ s)
    (hbp : s.gpr .rbp = uP s₀ + BitVec.ofNat 64 (1024 * i)) (htab : T.is s.mem (cP s₀))
    (hacc : ∀ i' < i, R.is s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) zero) :
    WP isa (.seq (.block [.mov .rdi (.reg .rbp)]) B.zero) s fun s' => Base k s₀ s' ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ T.is s'.mem (cP s₀) ∧
      ∀ i' < i + 1, R.is s'.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) zero := by
  obtain hsw : s.wr = [vR (uP s₀) (k + 1), cR (cP s₀)] := by rw [hb.wr, hp.2.1]
  refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i) ∧
      s1.mem = s.mem ∧ Keep [.rdi] s s1) (by
        vrunm [hbp]
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_singleton] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s1 ⟨h1di, hm1, k1⟩ => ?_)
  obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hb.rsp]
  refine WP.inline (k := zeroK R) hB.zero (rd := []) (wr := [pR (uP s₀ + BitVec.ofNat 64 (1024 * i))]) ?_ ?_ ?_
    (fun s2 hrd2 hwr2 habi2 hf2 _ hpost2 => ?_) hB.nc.2.2.1
  · simp only [zeroK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, h1di, hsp1, retR]
    exact ⟨trivial, trivial, (rU hp :).sub_right (sub_v _ hi)⟩
  · rw [k1.2.1, k1.2.2, hsw]
    exact Covers.right ((cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)).cons Covers.nil)
  · rw [k1.2.2, hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)).cons Covers.nil
  simp only [zeroK, State.withRegions_gpr, State.withRegions_mem, h1di] at hpost2
  rw [hm1] at hf2
  obtain hcs2 : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr => by
    rw [habi2.1 r hr]; exact k1.gpr (fun h => by simp at h; subst h; simp [calleeSaved] at hr)
  obtain hd := (dUC hp :).sub_left (sub_v (uP s₀) hi)
  refine ⟨hb.step hf2 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact .inl (sub_v _ hi))
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dUhi hp hi)
    (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) hcs2, hcs2, ?_, fun i' hi' => ?_⟩
  · refine T.frame hf2 (fun r hr => ?_) htab
    simp only [List.mem_singleton] at hr; subst hr
    exact (hd.sub_right (sub_c (o := 3328) (n := 256) (by decide))).symm
  · by_cases h : i' = i
    · subst h; exact hpost2
    · exact R.frame hf2 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dUU hk (by omega_using [hi, hi']) hi h)
        (hacc i' (by omega_using [hi', h]))

set_option linter.unusedSimpArgs false in
theorem zeroStep_ok {g : Reg → BitVec 64} {i : Nat} (hi : i < k + 1) {s : State} (hI : ZInv k s₀ R T g i s) :
    WP isa (KpkeMul.zeroStep B) s fun s' => ZInv k s₀ R T g (i + 1) s' ∧ s'.zf = some (decide (i + 1 = k + 1)) := by
  unfold KpkeMul.zeroStep
  refine WP.seq (WP.mono (zeroAcc_ok hp hk hB hi hI.toBase hI.rbp hI.tab hI.acc) fun s2 ⟨hb2, hcs2, htab2, hacc2⟩ => ?_)
  vrunm [hcs2 .rbp (by decide), hcs2 .r14 (by decide), hI.rbp, hI.r14, sx1024, sx1, sx255]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr h1 h2 => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb2.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb2.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.saved
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, h1, h2, ite_false]
    rw [hcs2 r hr, hI.cs r hr h1 h2]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hi]), Nat.sub_sub]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact htab2
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hacc2
  · try simp only [RegUpd.zf_arithFlags]
    rw [r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hi]),
      show BitVec.ofNat 64 255 = 255 from rfl, r14v_test hk (by omega_using [hk]) (by omega_using [hk])]
    exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hi], fun h => by omega_using [h]⟩

set_option linter.unusedSimpArgs false in
/-- The table, and the `k + 1` accumulators of zero, `rbp` back at the first. -/
theorem startE_ok {s : State} (hb : Base k s₀ s) (hbp : s.gpr .rbp = uP s₀) (h14 : s.gpr .r14 = r14v k k 0) :
    WP isa (KpkeMul.startE B) s fun s' => Base k s₀ s' ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      T.is s'.mem (cP s₀) ∧ ∀ i' < k + 1, R.is s'.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) zero := by
  unfold KpkeMul.startE
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (Q := fun (s1 : State) => s1.gpr .rcx = cP s₀ ∧ s1.mem = s.mem ∧ Keep [.rcx] s s1) (by
      vrunm [hb.rbx]
      refine ⟨fun r hr => ?_, rfl, rfl⟩
      simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s1 ⟨h1cx, hm1, k1⟩ => ?_
  obtain hin : InRegions s1.wr (s1.gpr .rcx + BitVec.ofNat 64 3328) 256 := by
    rw [k1.2.2, hb.wr, hp.2.1, h1cx]; exact ⟨cR (cP s₀), by simp, in_c (by decide)⟩
  refine WP.mono (hB.tab s1 hin) fun s2 ⟨hT2, hf2, k2⟩ => ?_
  rw [← WP.block_append_iff]
  rw [h1cx] at hT2 hf2
  rw [hm1] at hf2
  obtain k12 := k1.trans k2
  obtain hcs : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr =>
    k12.gpr (fun h => by simp at h; rcases h with rfl | rfl | rfl <;> simp [calleeSaved] at hr)
  obtain hb2 : Base k s₀ s2 := hb.step hf2
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact .inr (sub_c (by decide)))
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hi_dis_tab _) k12.2.1 k12.2.2 hcs
  -- the count of the accumulators
  refine WP.mono (Q := fun (s3 : State) => s3.gpr .r14 = r14v k k (k + 1 - 0) ∧ s3.mem = s2.mem ∧
      Keep [.rax, .r14] s2 s3) (by
        vrunm [KpkeMul.kOf, execShift, hcs .r14 (by decide), h14, r14v_shr hk (by omega_using [hk] : k < 256) (by decide : 0 < 256), sx1]
        refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
        · rw [k1_ofNat, r14v_add, Nat.zero_add, Nat.sub_zero]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s3 ⟨h314, hm3, k3⟩ => ?_
  obtain g3 : ∀ r ∈ calleeSaved, r ≠ .r14 → s3.gpr r = s.gpr r := fun r hr hne => by
    rw [k3.gpr (by simp [hne]; rintro rfl; simp [calleeSaved] at hr), hcs r hr]
  refine WP.seq (WP.mono (loop_until (Q := ZInv k s₀ R T s.gpr (k + 1)) (by omega_using []) (ZInv k s₀ R T s.gpr)
    (fun i hi u hI => zeroStep_ok hp hk hB hi hI) (fun _ h => h)
    ⟨⟨by rw [k3.gpr (by decide)]; exact hb2.rbx, by rw [k3.gpr (by decide)]; exact hb2.rsp,
      by rw [k3.2.1]; exact hb2.rd, by rw [k3.2.2]; exact hb2.wr, by rw [hm3]; exact hb2.frame,
      by rw [hm3]; exact hb2.saved⟩, fun r hr _ h2 => g3 r hr h2,
      by rw [g3 .rbp (by decide) (by decide), hbp, Nat.mul_zero, add_ofNat_zero], h314,
      by rw [hm3]; exact hT2, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun u hZ => ?_)
  vrunm [KpkeMul.kOf, execShift, hZ.r14, hZ.rbp, Nat.sub_self, r14v_shr hk (by omega_using [hk] : k < 256) (by decide : 0 < 256), sx1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, ?_, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hZ.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hZ.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hZ.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hZ.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hZ.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hZ.saved
  · by_cases h1 : r = .rbp
    · subst h1
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
      rw [k1_shl10 hk, BitVec.add_sub_cancel, hbp]
    by_cases h2 : r = .r14
    · subst h2
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
      rw [hZ.r14, h14, Nat.sub_self]
    · obtain hrax : r ≠ .rax := by rintro rfl; simp [calleeSaved] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, h1, h2, hrax, ite_false]
      exact hZ.cs r hr h1 h2
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hZ.tab
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hZ.acc

end

/-! ## The inner loop -/

section
variable {k : Nat} {s₀ : State} (hp : (encMulK k).pre s₀) (hk : k ≤ 4) {B : Bodies} {R : AccRep} {T : TabRep}
  (hB : BodiesOk B R T)
include hp hk hB

omit hB in
/-- What a product writes misses `ŷ[j]`, the table, the saved registers and the other accumulators. -/
theorem prod_frame {i : Nat} (hi : i < k + 1) :
    (∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀), tmpR (cP s₀)],
      Region.Sub r (vR (uP s₀) (k + 1)) ∨ Region.Sub r (cR (cP s₀))) ∧
    (∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀), tmpR (cP s₀)], (hiR (cP s₀)).Disjoint r) ∧
    (∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀), tmpR (cP s₀)], (tabR (cP s₀)).Disjoint r) ∧
    (∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀), tmpR (cP s₀)],
      (pR (cP s₀ + BitVec.ofNat 64 1024)).Disjoint r) ∧
    (∀ i' < k + 1, i' ≠ i → ∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀), tmpR (cP s₀)],
      (pR (uP s₀ + BitVec.ofNat 64 (1024 * i'))).Disjoint r) := by
  obtain pd := DecMul.prod_dis (cP s₀)
  obtain hd := (dUC hp :).sub_left (sub_v (uP s₀) hi)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun i' hi' hne r hr => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl
  · exact .inl (sub_v _ hi)
  · exact .inr (sub_c0 _)
  · exact .inr (sub_c (by decide))
  · exact dUhi hp hi
  · exact hi_dis_c0 _
  · exact hi_dis_c (by decide)
  · exact (hd.sub_right (sub_c (o := 3328) (n := 256) (by decide))).symm
  · exact pd.2.2.2.1.symm
  · exact pd.2.2.2.2.symm
  · exact (hd.sub_right (sub_c (by decide))).symm
  · exact pd.1
  · exact pd.2.1
  · exact dUU hk hi' hi hne
  · exact ((dUC hp :).sub_left (sub_v (uP s₀) hi')).sub_right (sub_c0 _)
  · exact ((dUC hp :).sub_left (sub_v (uP s₀) hi')).sub_right (sub_c (by decide))

set_option linter.unusedSimpArgs false in
/-- A run of the inner loop: `Â[j, i] ×_T ŷ[j]` added to accumulator `i`, then the next `i`. -/
theorem innerStep_ok {j i : Nat} (hj : j < k) (hi : i < k) {s : State} (hI : LInv k s₀ R T j i s) :
    WP isa (KpkeMul.innerStep B) s fun s' => LInv k s₀ R T j (i + 1) s' ∧ s'.zf = some (decide (i + 1 = k)) := by
  obtain e : k * j + i < k * k := by
    have := Nat.mul_le_mul_left k (show j + 1 ≤ k by omega_using [hj]); rw [Nat.mul_succ] at this; omega_using [hi, this]
  obtain hkk : k * k ≤ 64 := Nat.le_trans (Nat.mul_le_mul hk hk) (by decide)
  obtain hsr : s.rd = [vR (aP s₀) (k * k), vR (tP s₀) k, vR (yP s₀) k] := by rw [hI.rd, hp.1]
  obtain hsw : s.wr = [vR (uP s₀) (k + 1), cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  obtain hret : retR s = retR s₀ := by simp only [retR, hI.rsp]
  obtain hA := a_frame hp hI.frame e
  obtain hX := hI.acc i (by omega_using [hi])
  rw [ifn (Nat.lt_irrefl i)] at hX
  obtain hiu : i < k + 1 := by omega_using [hi]
  unfold KpkeMul.innerStep
  refine WP.seq (WP.mono (prodAcc_ok hB (o := 0) (by decide) (C := cP s₀)
    (F := aP s₀ + BitVec.ofNat 64 (1024 * (k * j + i))) (P := uP s₀ + BitVec.ofNat 64 (1024 * i))
    hI.rbx (by rw [hI.rbp, Nat.mul_zero, add_ofNat_zero]) ?_ ?_ ?_
    ((dAC hp :).sub_left (sub_v _ e)) ((dUC hp :).sub_left (sub_v _ hiu))
    (((hp.2.2.1).sub_left (sub_v _ hiu)).sub_right (sub_v _ e))
    (by rw [hret]; exact (rA hp :).sub_right (sub_v _ e)) (by rw [hret]; exact (rU hp :).sub_right (sub_v _ hiu))
    (by rw [hret]; exact rC hp) hA.1 hI.yh.1 hI.tab hX) fun s1 ⟨hP1, hf1, hcs1, hrd1, hwr1⟩ => ?_)
  · vrunm [hI.rbx, hI.r12, hI.rbp, sx1024]
    refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
    · rw [Nat.mul_zero, show BitVec.signExtend 64 (0#32) = 0#64 from rfl, BitVec.add_zero]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]
  · rw [hsr, hsw]
    exact (cov_one (by simp) (in_vec _ hkk e)).cons ((cov_one (by simp) (in_c (by decide))).cons
      ((cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_vec _ (by omega_using [hk]) hiu)).cons
      ((cov_one (by simp) (in_c0 _)).cons ((cov_one (by simp) (in_c (by decide))).cons Covers.nil)))))
  · rw [hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hiu)).cons ((cov_one (by simp) (in_c0 _)).cons
      ((cov_one (by simp) (in_c (by decide))).cons Covers.nil))
  rw [hA.2, hI.yh.2, ← accE_succ hj hi] at hP1
  obtain ⟨fs, fhi, ftab, fy, fu⟩ := prod_frame hp hk hiu
  obtain hb1 : Base k s₀ s1 := hI.toBase.step hf1 fs fhi hrd1 hwr1 hcs1
  vrunm [hcs1 .rbp (by decide), hcs1 .r12 (by decide), hcs1 .r14 (by decide), hI.rbp, hI.r12, hI.r14, sx1024]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' => ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb1.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb1.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb1.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb1.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb1.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb1.saved
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hi]), Nat.sub_sub]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [hcs1 .r13 (by decide), hI.r13]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [hcs1 .r15 (by decide), hI.r15]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact polyIs_frame hf1 fy hI.yh
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact T.frame hf1 ftab hI.tab
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    by_cases h : i' = i
    · subst h; rw [ifp (Nat.lt_succ_self _)]; exact hP1
    · have := R.frame hf1 (fu i' hi' h) (hI.acc i' hi')
      by_cases h' : i' < i
      · rw [ifp h', ifp (by omega_using [h'])] at *; with_reducible assumption
      · rw [ifn h', ifn (by omega_using [h, h'])] at *; with_reducible assumption
  · try simp only [RegUpd.zf_arithFlags]
    rw [sx255, r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hi]), Nat.sub_sub,
      show BitVec.ofNat 64 255 = 255 from rfl, r14v_test hk (by omega_using [hk]) (by omega_using [hk])]
    exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hi], fun h => by omega_using [h]⟩

set_option linter.unusedSimpArgs false in
/-- An iteration of the outer loop: `ŷ[j]`, the terms `j` of every sum. -/
theorem termE_ok {j : Nat} (hj : j < k) {s : State} (hE : EInv k s₀ R T j s)
    (h14 : s.gpr .r14 = r14v k (k - j) 0) :
    WP isa (KpkeMul.termE B) s fun s' => (EInv k s₀ R T (j + 1) s' ∧
      s'.gpr .r14 = r14v k (k - (j + 1)) 0) ∧ s'.zf = some (decide (j + 1 = k)) := by
  obtain hsr : s.rd = [vR (aP s₀) (k * k), vR (tP s₀) k, vR (yP s₀) k] := by rw [hE.rd, hp.1]
  obtain hsw : s.wr = [vR (uP s₀) (k + 1), cR (cP s₀)] := by rw [hE.wr, hp.2.1]
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hY := y_frame hp hE.frame hj
  unfold KpkeMul.termE
  -- `ŷ[j]` to `scratch + 1024`
  refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = yP s₀ + BitVec.ofNat 64 (1024 * j) ∧
      s1.gpr .rsi = cP s₀ ∧ s1.gpr .r10 = cP s₀ + BitVec.ofNat 64 1024 ∧ s1.mem = s.mem ∧
      Keep [.rdi, .rsi, .r10] s s1) (by
        vrunm [hE.r13, hE.rbx, sx1024]
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s1 ⟨h1di, h1si, h1r10, hm1, k1⟩ => ?_)
  obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hE.rsp]
  refine WP.seq (WP.inline (k := nttOK) hB.nttO (rd := [pR (yP s₀ + BitVec.ofNat 64 (1024 * j))])
    (wr := [pR (cP s₀ + BitVec.ofNat 64 1024), pR (cP s₀)]) ?_ ?_ ?_
    (fun s2 hrd2 hwr2 habi2 hf2 _ hpost2 => ?_) hB.nc.1)
  · simp only [nttOK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h1di, h1si, h1r10, hsp1, hm1, retR]
    exact ⟨trivial, trivial, (dYC hp :).sub_left (sub_v _ hj) |>.sub_right (sub_c0 _),
      Offset.disjoint_base _ (by decide) (by decide), (rC hp :).sub_right (sub_c (by decide)),
      (rC hp :).sub_right (sub_c0 _), hY.1⟩
  · rw [k1.2.1, k1.2.2, hsr, hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hj)).cons ((cov_one (by simp) (in_c (by decide))).cons
      ((cov_one (by simp) (in_c0 _)).cons Covers.nil))
  · rw [k1.2.2, hsw]
    exact (cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_c0 _)).cons Covers.nil)
  simp only [nttOK, State.withRegions_gpr, State.withRegions_mem, h1di, h1r10, hm1, hY.2] at hpost2
  rw [← vecAt_map_get _ _ hj] at hpost2
  rw [hm1] at hf2
  obtain hhi2 : ∀ r ∈ [pR (cP s₀ + BitVec.ofNat 64 1024), pR (cP s₀)], (hiR (cP s₀)).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hi_dis_c (by decide), hi_dis_c0 _]
  obtain hb2 : Base k s₀ s2 := hE.toBase.step hf2 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [.inr (sub_c (by decide)), .inr (sub_c0 _)]) hhi2
    (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) (fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr])
  obtain g2 : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr]
  obtain hacc2 : ∀ i < k + 1, R.is s2.mem (uP s₀ + BitVec.ofNat 64 (1024 * i)) (accE k s₀ j i) := fun i hi =>
    R.frame hf2 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain hd := (dUC hp :).sub_left (sub_v (uP s₀) hi)
      rcases hr with rfl | rfl
      exacts [hd.sub_right (sub_c (by decide)), hd.sub_right (sub_c0 _)]) (hE.acc i hi)
  obtain htab2 : T.is s2.mem (cP s₀) := T.frame hf2 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [Offset.disjoint _ (.inr (by decide)) (by decide) (by decide),
        (DecMul.prod_dis (cP s₀)).2.2.2.1.symm]) hE.tab
  -- the inner loop's count
  refine WP.seq (WP.mono (Q := fun (s3 : State) => s3.gpr .r14 = r14v k (k - j) (k - 0) ∧
      s3.mem = s2.mem ∧ Keep [.rax, .r14] s2 s3) (by
        vrunm [KpkeMul.kOf, execShift, g2 .r14 (by decide), h14,
          r14v_shr hk (by omega_using [hk] : k - j < 256) (by decide : 0 < 256)]
        refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
        · rw [r14v_add, Nat.zero_add, Nat.sub_zero]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s3 ⟨h314, hm3, k3⟩ => ?_)
  obtain g3 : ∀ r ∈ calleeSaved, r ≠ .r14 → s3.gpr r = s.gpr r := fun r hr hne => by
    rw [k3.gpr (by simp [hne]; rintro rfl; simp [calleeSaved] at hr), g2 r hr]
  -- the products of `Â`'s row `j`
  refine WP.seq (WP.mono (loop_until (Q := LInv k s₀ R T j k) (by omega_using [hj]) (LInv k s₀ R T j)
    (fun i hi u hI => innerStep_ok hp hk hB hj hi hI) (fun _ h => h)
    ⟨⟨by rw [k3.gpr (by decide)]; exact hb2.rbx, by rw [k3.gpr (by decide)]; exact hb2.rsp,
      by rw [k3.2.1]; exact hb2.rd, by rw [k3.2.2]; exact hb2.wr, by rw [hm3]; exact hb2.frame,
      by rw [hm3]; exact hb2.saved⟩, h314,
      by rw [g3 .rbp (by decide) (by decide), hE.rbp, Nat.mul_zero, add_ofNat_zero],
      by rw [g3 .r12 (by decide) (by decide), hE.r12, Nat.add_zero],
      by rw [g3 .r13 (by decide) (by decide), hE.r13], by rw [g3 .r15 (by decide) (by decide), hE.r15],
      by rw [hm3]; exact hpost2, by rw [hm3]; exact htab2,
      fun i' hi' => by rw [ifn (Nat.not_lt_zero _), hm3]; exact hacc2 i' hi'⟩) fun u hI => ?_)
  -- the term of `t̂`
  obtain hret : retR u = retR s₀ := by simp only [retR, hI.rsp]
  obtain hT := t_frame hp hI.frame hj
  obtain hX := hI.acc k (by omega_using [])
  rw [ifn (Nat.lt_irrefl k)] at hX
  obtain usr : u.rd = [vR (aP s₀) (k * k), vR (tP s₀) k, vR (yP s₀) k] := by rw [hI.rd, hp.1]
  obtain usw : u.wr = [vR (uP s₀) (k + 1), cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  obtain hk31 : 1024 * k < 2 ^ 31 := by omega_using [hk]
  obtain hku : k < k + 1 := by omega_using []
  refine WP.seq (WP.mono (prodAcc_ok hB (o := 0) (by decide) (f := [.mov .rsi (.reg .r15)]) (C := cP s₀)
    (F := tP s₀ + BitVec.ofNat 64 (1024 * j)) (P := uP s₀ + BitVec.ofNat 64 (1024 * k)) hI.rbx
    (by rw [hI.rbp, Nat.mul_zero, add_ofNat_zero]) ?_ ?_ ?_
    ((dTC hp :).sub_left (sub_v _ hj)) ((dUC hp :).sub_left (sub_v _ hku))
    (((hp.2.2.2.1).sub_left (sub_v _ hku)).sub_right (sub_v _ hj))
    (by rw [hret]; exact (rT hp :).sub_right (sub_v _ hj)) (by rw [hret]; exact (rU hp :).sub_right (sub_v _ hku))
    (by rw [hret]; exact rC hp) hT.1 hI.yh.1 hI.tab hX) fun s4 ⟨hP4, hf4, hcs4, hrd4, hwr4⟩ => ?_)
  · vrunm [hI.rbx, hI.r15, hI.rbp, sx1024]
    refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
    · rw [Nat.mul_zero, show BitVec.signExtend 64 (0#32) = 0#64 from rfl, BitVec.add_zero]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]
  · rw [usr, usw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hj)).cons ((cov_one (by simp) (in_c (by decide))).cons
      ((cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_vec _ (by omega_using [hk]) hku)).cons
      ((cov_one (by simp) (in_c0 _)).cons ((cov_one (by simp) (in_c (by decide))).cons Covers.nil)))))
  · rw [usw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hku)).cons ((cov_one (by simp) (in_c0 _)).cons
      ((cov_one (by simp) (in_c (by decide))).cons Covers.nil))
  rw [hT.2, hI.yh.2, ← accE_succ_t hj] at hP4
  obtain ⟨fs, fhi, ftab, _, fu⟩ := prod_frame hp hk hku
  obtain hb4 : Base k s₀ s4 := hI.toBase.step hf4 fs fhi hrd4 hwr4 hcs4
  -- the accumulators, `t̂[j]`, `y[j]` and the outer loop's count
  obtain hkj : k - j < 256 := by omega_using [hk]
  obtain hkj0 : 0 < k - j := by omega_using [hj]
  vrunm [KpkeMul.kOf, execShift, hcs4 .rbp (by decide), hcs4 .r13 (by decide), hcs4 .r14 (by decide),
    hcs4 .r15 (by decide), hI.rbp, hI.r13, hI.r14, hI.r15, Nat.sub_self, r14v_shr hk hkj (by decide : 0 < 256),
    k_shl10 hk, sx1024, sx256, r14v_sub256 hk hkj hkj0, r14v_shr hk (by omega_using [hkj] : k - j - 1 < 256) (by decide : 0 < 256)]
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩, ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb4.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb4.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.saved
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_sub_cancel]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [hcs4 .r12 (by decide), hI.r12, ← Nat.mul_succ]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact T.frame hf4 ftab hI.tab
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    by_cases h : i = k
    · subst h; exact hP4
    · have := hI.acc i hi
      rw [ifp (by omega_using [hi, h])] at this
      exact R.frame hf4 (fu i hi h) this
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [Nat.sub_sub]
  · try simp only [RegUpd.zf_arithFlags]
    rw [r14v_cmp hk (by omega_using [hkj])]
    exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hj], fun h => by omega_using [h, hj]⟩

set_option linter.unusedSimpArgs false in
theorem invStep_ok {i : Nat} (hi : i < k + 1) {s : State} (hV : VInv R k s₀ i s) :
    WP isa (KpkeMul.invE B) s fun s' => VInv R k s₀ (i + 1) s' ∧ s'.gpr .r15 = s.gpr .r15 - 1 ∧
      s'.zf = some (s.gpr .r15 - 1 == 0) := by
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hsw : s.wr = [vR (uP s₀) (k + 1), cR (cP s₀)] := by rw [hV.wr, hp.2.1]
  obtain hX := hV.acc i (Nat.le_refl _) hi
  unfold KpkeMul.invE
  refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i) ∧
      s1.gpr .rsi = cP s₀ ∧ s1.mem = s.mem ∧ Keep [.rdi, .rsi] s s1) (by
        vrunm [hV.rbx, hV.rbp]
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s1 ⟨h1di, h1si, hm1, k1⟩ => ?_)
  obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hV.rsp]
  obtain hX1 : R.is s1.mem (uP s₀ + BitVec.ofNat 64 (1024 * i)) (accE k s₀ k i) := by rw [hm1]; exact hX
  refine WP.seq (WP.inline (k := invAccK R) hB.inv (rd := [])
    (wr := [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀)]) ?_ ?_ ?_
    (fun s2 hrd2 hwr2 habi2 hf2 _ hpost2 => ?_) hB.nc.2.1)
  · simp only [invAccK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h1di, h1si, hsp1, retR]
    exact ⟨trivial, trivial, (dUC hp :).sub_left (sub_v _ hi) |>.sub_right (sub_c0 _),
      (rU hp :).sub_right (sub_v _ hi), (rC hp :).sub_right (sub_c0 _), ⟨_, hX1⟩⟩
  · rw [k1.2.1, k1.2.2, hsw]
    exact Covers.right ((cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)).cons ((cov_one (by simp) (in_c0 _)).cons
      Covers.nil))
  · rw [k1.2.2, hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)).cons ((cov_one (by simp) (in_c0 _)).cons Covers.nil)
  simp only [invAccK, State.withRegions_gpr, State.withRegions_mem, h1di] at hpost2
  obtain hP2 := hpost2 _ hX1
  rw [hm1] at hf2
  obtain hhi : ∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀)], (hiR (cP s₀)).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [dUhi hp hi, hi_dis_c0 _]
  obtain hb2 : Base k s₀ s2 := hV.toBase.step hf2 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [.inl (sub_v _ hi), .inr (sub_c0 _)]) hhi
    (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) (fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr])
  obtain fo : ∀ {i'}, i' < k + 1 → i' ≠ i → ∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i)), pR (cP s₀)],
      (pR (uP s₀ + BitVec.ofNat 64 (1024 * i'))).Disjoint r := fun hi' h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [dUU hk hi' hi h, ((dUC hp :).sub_left (sub_v (uP s₀) hi')).sub_right (sub_c0 _)]
  vrunm [habi2.1 .rbp (by decide), habi2.1 .r15 (by decide), k1.gpr (r := .rbp) (by decide),
    k1.gpr (r := .r15) (by decide), sx1024]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun i' hi' => ?_, fun i' hi1 hi2 => ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb2.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb2.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.saved
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [hV.rbp, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    by_cases h : i' = i
    · subst h; exact hP2
    · exact polyIs_frame hf2 (fo (by omega_using [hi, hi']) h) (hV.done i' (by omega_using [hi', h]))
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact R.frame hf2 (fo hi2 (by omega_using [hi1])) (hV.acc i' (by omega_using [hi1]) hi2)

end

/-- The code inside the MXCSR region. -/
abbrev innerE (B : Bodies) : Prog isa :=
  .seq (KpkeMul.startE B) (.seq (.loop (KpkeMul.termE B) .ne)
    (.seq (.block [.mov .r15 (.reg .r14), .shift .shr .r15 16, .alu .add .r15 (.imm 1)])
      (.loop (KpkeMul.invE B) .ne)))

theorem saveE_eq : KpkeMul.saveE = Spill.saveCode .r8 KpkeMul.slots := rfl

theorem accE_zero (k : Nat) (s₀ : State) (i : Nat) : accE k s₀ 0 i = zero := by
  simp only [accE]; split <;> exact dotP_zero _ _

theorem accE_full {k : Nat} {s₀ : State} {i : Nat} (hi : i < k) :
    accE k s₀ k i = dot (colE s₀.mem (aP s₀) k i) (yv k s₀) := by
  simp only [accE, ifp hi]; exact dotP_full (colE_length _ _ _ _) (by rw [List.length_map, vecAt_length])

theorem accE_full_t (k : Nat) (s₀ : State) : accE k s₀ k k = dot (tv k s₀) (yv k s₀) := by
  simp only [accE, ifn (Nat.lt_irrefl k)]; exact dotP_full (vecAt_length _ _ _) (by rw [List.length_map, vecAt_length])

section
variable {k : Nat} {s₀ : State} (hp : (encMulK k).pre s₀) (hk : k ≤ 4) {B : Bodies} {R : AccRep} {T : TabRep}
  (hB : BodiesOk B R T)
include hp hk hB

theorem wp_all (hk0 : 0 < k) (h9 : s₀.gpr .r9 = BitVec.ofNat 64 k) :
    WP isa (encryptMul B) s₀ fun s' => gprPreserved s₀ s' ∧ (encMulK k).post s₀ s' := by
  obtain hcw : cR (cP s₀) ∈ s₀.wr := by rw [hp.2.1]; simp
  unfold encryptMul
  refine WP.seq ?_
  rw [saveE_eq]
  refine Spill.save_then .r8 KpkeMul.slots (fun p hp' => ⟨_, hcw, in_c (by
    have := DecMul.slots_bound p hp'; omega_using [this])⟩) ?_
  refine WP.mono (Q := fun (s1 : State) => s1.gpr .rbx = cP s₀ ∧ s1.gpr .rbp = uP s₀ ∧ s1.gpr .r12 = aP s₀ ∧
      s1.gpr .r13 = yP s₀ ∧ s1.gpr .r15 = tP s₀ ∧ s1.gpr .r14 = r14v k k 0 ∧ s1.gpr .rsp = s₀.gpr .rsp ∧
      s1.rd = s₀.rd ∧ s1.wr = s₀.wr ∧ s1.mem = Spill.saveMem s₀.mem (cP s₀) s₀.gpr KpkeMul.slots) (by
        vrunm [execShift, h9, r14v_init hk]) fun s1 ⟨h1bx, h1bp, h112, h113, h115, h114, h1sp, h1rd, h1wr, hm1⟩ => ?_
  -- the memory after the prologue
  obtain hsv : Spill.Saved s1.mem (cP s₀) s₀.gpr KpkeMul.slots := by
    rw [hm1]; exact Spill.saveMem_saved _ _ _ _ (by decide)
  obtain hf1 : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem s1.mem := by
    rw [hm1]
    exact (Spill.saveMem_frame_base s₀.mem (cP s₀) s₀.gpr KpkeMul.slots (L := 4096)
      (fun p hp' => by have := DecMul.slots_bound p hp'; omega_using [this]) (by decide)).sub
      (fun r hr => ⟨r, by simp at hr ⊢; exact .inr hr, fun _ h => h⟩)
  obtain hmx : ∀ r ∈ [mxR (cP s₀)], (hiR (cP s₀)).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide)
  refine WP.seq (WP.mono (noMx_ok (sP := cP s₀)
    (Q := fun s' => Base k s₀ s' ∧ ∀ i < k + 1, PolyIs s'.mem (uP s₀ + BitVec.ofNat 64 (1024 * i))
      (nttInv (accE k s₀ k i)))
    (fun s2 k2 f2 => ?_)) fun s5 ⟨s4, ⟨hb4, hacc4⟩, hf5, k5⟩ => ?_)
  · -- the table and the accumulators of zero, the loops
    obtain hb2 : Base k s₀ s2 := ⟨by rw [k2.gpr (by decide), h1bx], by rw [k2.gpr (by decide), h1sp],
      by rw [k2.2.1, h1rd], by rw [k2.2.2, h1wr],
      hf1.trans (f2.sub fun r hr => ⟨cR (cP s₀), by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_c (by decide)⟩),
      hsv.frame f2 fun p hp' r hr => (hmx r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1
        (by have := (DecMul.slots_bound p hp').2; omega_using [this]))⟩
    refine WP.seq (WP.mono (startE_ok hp hk hB (s := s2) hb2 (by rw [k2.gpr (by decide), h1bp])
      (by rw [k2.gpr (by decide), h114])) fun s3 ⟨hb3, hcs3, htab3, hacc3⟩ => ?_)
    obtain e3 : ∀ r ∈ calleeSaved, s3.gpr r = s1.gpr r := fun r hr => by
      rw [hcs3 r hr]; exact k2.gpr (by simp [calleeSaved] at hr ⊢; rcases hr with h | h | h | h | h | h | h <;> simp [h])
    refine WP.seq (WP.mono (loop_until (Q := fun s => EInv k s₀ R T k s ∧ s.gpr .r14 = r14v k (k - k) 0) hk0
      (fun j s => EInv k s₀ R T j s ∧ s.gpr .r14 = r14v k (k - j) 0)
      (fun j hj u hE => WP.mono (termE_ok hp hk hB hj hE.1 hE.2) fun _ h => h) (fun _ h => h)
      ⟨⟨hb3, by rw [e3 .rbp (by decide), h1bp],
        by rw [e3 .r12 (by decide), h112, Nat.mul_zero, Nat.mul_zero, add_ofNat_zero],
        by rw [e3 .r13 (by decide), h113, Nat.mul_zero, add_ofNat_zero],
        by rw [e3 .r15 (by decide), h115, Nat.mul_zero, add_ofNat_zero], htab3,
        fun i hi => by rw [accE_zero]; exact hacc3 i hi⟩, by rw [e3 .r14 (by decide), h114, Nat.sub_zero]⟩)
      fun u ⟨hE, hu14⟩ => ?_)
    -- `NTT⁻¹` of each sum
    refine WP.seq (WP.mono (Q := fun (s6 : State) => s6.gpr .rbp = uP s₀ ∧
        s6.gpr .r15 = BitVec.ofNat 64 (k + 1) ∧ s6.mem = u.mem ∧ Keep [.rbp, .r15] u s6) (by
          vrunm [execShift, hE.rbp, hu14, Nat.sub_self, r14v_shr hk (by decide : 0 < 256) (by decide : 0 < 256),
            k1_ofNat]
          refine ⟨fun r hr => ?_, rfl, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s6 ⟨h6bp, h615, hm6, k6⟩ => ?_)
    refine wp_countdown (cnt := .r15) (N := k + 1) (by omega_using [hk]) (by omega_using []) (VInv R k s₀)
      (fun i hi u hV _ => invStep_ok hp hk hB hi hV) (fun u hV => ⟨hV.toBase, fun i hi => hV.done i hi⟩)
      ⟨⟨by rw [k6.gpr (by decide)]; exact hE.rbx, by rw [k6.gpr (by decide)]; exact hE.rsp,
        by rw [k6.2.1]; exact hE.rd, by rw [k6.2.2]; exact hE.wr, by rw [hm6]; exact hE.frame,
        by rw [hm6]; exact hE.saved⟩, by rw [h6bp, Nat.mul_zero, add_ofNat_zero],
        fun _ h => absurd h (Nat.not_lt_zero _), fun i _ hi => by rw [hm6]; exact hE.acc i hi⟩ h615
  · -- the epilogue
    obtain h5bx : s5.gpr .rbx = cP s₀ := by rw [k5.gpr (by decide), hb4.rbx]
    obtain hf : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem s5.mem :=
      hb4.frame.trans (hf5.sub fun r hr => ⟨cR (cP s₀), by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_c (by decide)⟩)
    obtain hs5 : Spill.Saved s5.mem (s5.gpr .rbx) s₀.gpr KpkeMul.slots := by
      rw [h5bx]
      exact hb4.saved.frame hf5 fun p hp' r hr => (hmx r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1
        (by have := (DecMul.slots_bound p hp').2; omega_using [this]))
    rw [DecMul.restore_eq]
    refine WP.mono (Spill.restore_ok .rbx KpkeMul.slots s₀.gpr s5 (by decide) (fun p hp' => ?_) hs5)
      fun s' ⟨g1, g2, hm', _, _⟩ => ⟨⟨Spill.calleeSaved_ok g1 g2 (by decide) (by rw [k5.gpr (by decide), hb4.rsp]), ?_⟩, ?_⟩
    · rw [h5bx, k5.2.1, k5.2.2, hb4.rd, hb4.wr]
      exact ⟨_, List.mem_append_right _ hcw, in_c (by have := DecMul.slots_bound p hp'; omega_using [this])⟩
    · rw [hm']
      refine hf.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [rU hp, rC hp]
    · refine ⟨by rw [List.length_append, mulMatTVec_length]; rfl, fun i hi => ?_⟩
      rw [hm']
      have := polyIs_frame hf5 (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ((dUC hp :).sub_left (sub_v _ hi)).sub_right (sub_c (by decide))) (hacc4 i hi)
      by_cases h : i < k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [mulMatTVec_length]; exact h),
          ← List.getD_eq_getElem?_getD, mulMatTVec_getD _ _ _ _ h, ← accE_full h]
        exact this
      · have hik : i = k := by omega_using [hi, h]
        subst hik
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [mulMatTVec_length]),
          mulMatTVec_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ← accE_full_t]
        exact this

end

end EncMul

end VG.Proof.MlKem.X86_64
