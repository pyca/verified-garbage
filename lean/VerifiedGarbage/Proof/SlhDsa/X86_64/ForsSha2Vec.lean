module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Out
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsCT
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineRel
import VerifiedGarbage.Proof.Framework.X86_64.CallFlat
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
public meta import VerifiedGarbage.Impl.SlhDsa.X86_64.ForsSha2
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHA2) on x86-64: the leaves of a subtree of FORS side by side, verified

`Vec.fleaves` can take the place of `Fors.leaves` (`leavesFn`), for the
operations of AVX-512 and of AVX2. `fleaves_ok` is about its code with the
calls of the hash inlined, in a state that may access `scratch` and the
signature's value alone; its regions are then widened. Every address and
branch depends on `rbx` and the signature's address alone, which is one check
of the taint analysis.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Proof.SlhDsa.X86_64.Wots4 (taintR nospB)
open VG.Proof.SlhDsa.X86_64.Levels (relSeq)
open VG.Proof.SlhDsa.X86_64.Fors (LoopC LP LeavesFn)

variable {V : Vec}

/-- `fpro` after its first load. -/
def ftail (V : Vec) : List Instr :=
  V.head ++ (V.fshared ++ (V.frows ++ [.mov .r11 (.mem (Impl.SlhDsa.X86_64.Fors.var 4)),
    .alu .add .r11 (.mem (Impl.SlhDsa.X86_64.Fors.var 2)), .mov32 .rsi (.imm 0)]))

/-- What the proof asks of the code of `V`. -/
structure LGroup (V : Vec) : Prop where
  ok : Ok V
  inl : V.fleaves.InlineOk = true
  nosp : NoSp V.fleaves
  mx : ctlOk V.fleaves = true
  ct : ∃ hc, (taint.check (Taint.ofRegs [Reg.rbx, .rdi]) (.seq (.block (ftail V)) (.seq (.loop V.fgroup.inline .ne)
    (.seq (.block [.mov32 .r10 (.imm 0)]) (.seq (.loop (.block V.fsigLane) .ne) (.block [.vop .vzeroupper]))))) hc).isSome = true

section
variable {stack : Nat} {S AU : Addr} {KP : BitVec 64} {V4 U2 idx : Nat} {pk a16 sk : List Byte} {t₀ : State}

/-- The regions that the code uses. -/
def nW (S AU : Addr) : List Region := [⟨S, 2 ^ 16⟩, ⟨AU, 8⟩, ⟨AU + BitVec.ofNat 64 8, 8⟩]

/-- `t₀`, with access to those alone. -/
abbrev nar (S AU : Addr) (t₀ : State) : State := t₀.withRegions [] (nW S AU)

abbrev cx (S AU : Addr) (kp V4 U2 idx : Nat) (pk a16 sk : List Byte) (t₀ : State) : Ctx :=
  ⟨S, AU, kp, V4, U2, idx, pk, a16, sk, nar S AU t₀⟩

theorem from_loop (C : LoopC sha2_128s stack S AU KP V4 U2 idx t₀)
    (h : LP sha2_128s stack S AU pk a16 sk KP.toNat V4 U2 idx t₀ 0 t₀) : From (cx S AU KP.toNat V4 U2 idx pk a16 sk t₀) where
  bx := C.bx
  r12 := C.r12.trans (BitVec.ofNat_toNat 64 KP |>.trans (BitVec.setWidth_eq KP)).symm
  hk := C.kp
  r13 := C.r13
  hi := C.ia
  hw := List.mem_cons_self ..
  hS := C.fit
  hX := C.K
  out w hw := by
    match w, hw with
    | 0, _ => exact ⟨⟨AU, 8⟩, by simp [nW, State.withRegions], by rw [show AU + BitVec.ofNat 64 (8 * 0) = AU from BitVec.add_zero _]; exact Region.contains_self _ _⟩
    | 1, _ => exact ⟨⟨AU + BitVec.ofNat 64 8, 8⟩, by simp [nW, State.withRegions], Region.contains_self _ _⟩
  d := C.d
  env := h.env
  sk := h.sk
  v1 := h.v1
  v2 := h.v2
  v4 := h.v4

theorem hole_stk (hst : 8 ≤ stack) (hs63 : stack < 2 ^ 63) {sp : Addr} : Region.Sub (hole sp) (below sp stack) := fun x hx =>
  below_sub (a := 8) (b := stack) hst (by omega_using [hs63]) x (hole_sub (Nat.le_refl 8) (by decide) x hx)

theorem nar_clear (hst : 8 ≤ stack) (hs63 : stack < 2 ^ 63) (C : LoopC sha2_128s stack S AU KP V4 U2 idx t₀) :
    Clear (hole ((nar S AU t₀).gpr .rsp)) (nar S AU t₀) := fun r hr => by
  have hs := hole_stk hst hs63 (sp := t₀.gpr .rsp)
  simp only [nar, nW, State.withRegions, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (C.stk.sub_left hs).symm
  · exact (C.As.sub_left (Region.sub_prefix (by decide))).sub_right hs
  · exact (C.As.sub_left (Offset.sub_base AU (by decide))).sub_right hs

theorem nar_covers (C : LoopC sha2_128s stack S AU KP V4 U2 idx t₀) : Covers (nW S AU) t₀.wr := by
  have h := C.out 0 (by decide)
  rw [show AU + BitVec.ofNat 64 (8 * 0) = AU from BitVec.add_zero _] at h
  exact .cons (.of_mem fun r hr => by rw [List.mem_singleton.mp hr]; exact C.w) (.pair (.one h) (.one (C.out 1 (by decide))))

/-- A run from `nar` is one from `t₀`. -/
theorem nar_run (C : LoopC sha2_128s stack S AU KP V4 U2 idx t₀) {c : Prog isa} {t : List Leak} {s' : State}
    (h : Exec isa c (nar S AU t₀) t s') : Exec isa c t₀ t (s'.withRegions t₀.rd t₀.wr) :=
  Exec.widen (s := nar S AU t₀) h (rd := t₀.rd) (wr := t₀.wr)
    (.right (nar_covers C)) (nar_covers C)

/-- What the groups leave of `scratch`. -/
theorem Fin.scr {C : Ctx} {u : State} (F : From C) (h : Fin C u) {q : Nat} (hq : 1600 ≤ q ∧ q < 12640) :
    u.mem (at' C.S q) = C.t₀.mem (at' C.S q) := by
  refine VG.Proof.SlhDsa.X86_64.frame_at h.frame fun r hr => ?_
  simp only [LF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact Offset.disjoint_base C.S hq.1 (by omega_using [hq])
  · exact Offset.disjoint C.S (.inl hq.2) (by omega_using [hq]) (by decide)
  · exact (F.aS (o := q) (l := 1) (by omega_using [hq])).symm

theorem fl_ok (G : LGroup V) (hst : 8 ≤ stack) (hs63 : stack < 2 ^ 63) (C : LoopC sha2_128s stack S AU KP V4 U2 idx t₀)
    (h : LP sha2_128s stack S AU pk a16 sk KP.toNat V4 U2 idx t₀ 0 t₀) :
    WP isa V.fleaves t₀ (LP sha2_128s stack S AU pk a16 sk KP.toNat V4 U2 idx t₀ 512) := by
  have F := from_loop C h
  have hs := hole_stk hst hs63 (sp := t₀.gpr .rsp)
  refine wp_ctl G.mx ?_
  obtain ⟨t, _, e, b, hv, un, rfl, _, f⟩ := WP.of_inline G.inl (nar_clear hst hs63 C) (fleaves_ok G.ok F)
  refine ⟨t, _, nar_run C e, fun mx => ?_⟩
  -- the return address is in the stack, away from all else
  have hf : Frame [hole (t₀.gpr .rsp)] b.mem (overlay (hole (t₀.gpr .rsp)) hv b.mem) := frame_overlay _ _ _
  have dS : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [hole (t₀.gpr .rsp)], Region.Disjoint ⟨at' S o, l⟩ r := fun h r hr => by
    rw [List.mem_singleton.mp hr]; exact ((C.stk.sub_left hs).sub_right (Offset.sub_base S h)).symm
  have byte : ∀ q, 1600 ≤ q ∧ q < 12640 → overlay (hole (t₀.gpr .rsp)) hv b.mem (at' S q) = t₀.mem (at' S q) := fun q hq =>
    (VG.Proof.SlhDsa.X86_64.frame_at hf (dS (by omega_using [hq]))).trans (f.scr F hq)
  have var : ∀ i < 9, (overlay (hole (t₀.gpr .rsp)) hv b.mem).readW (at' S (Layout.oVar 2 i)) 64 = t₀.mem.readW (at' S (Layout.oVar 2 i)) 64 :=
    fun i hi => Mem.readW_congr fun j hj => by rw [Levels.add_add]; exact byte _ (by rw [Fors.oVar2]; omega_using [hi, hj])
  refine ⟨⟨f.gpr, rfl, rfl, mx⟩, Fors.env_bytes (by decide) h.env fun q hq => byte q ?_,
    Fors.sk_bytes h.sk fun q h₁ h₂ => byte q ?_, (var 1 (by decide)).trans h.v1, (var 2 (by decide)).trans h.v2,
    (var 4 (by decide)).trans h.v4, fun i hi => ?_, fun j hj => ?_, ?_⟩
  · simp only [Fors.EnvB] at hq; omega_using [hq]
  · have : q < 3168 + 16 := h₂
    omega_using [h₁, this]
  · exact (bytesAt_frame hf (dS (by show 12640 + i * 16 + 16 ≤ _; omega_using [hi])) (by decide)).trans (f.nd i hi)
  · refine (hf.bytes (R := aR AU) (fun r hr => ?_) (show 16 ≤ 2 ^ 64 by decide) hj).trans (f.sig j hj)
    rw [List.mem_singleton.mp hr]; exact C.As.sub_right hs
  · refine (f.frame.sub fun r hr => ?_).trans (hf.sub fun r hr => ?_)
    · simp only [LF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · exact ⟨⟨S, 1600⟩, by simp, fun _ h => h⟩
      · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp, Region.sub_prefix (by decide)⟩
      · exact ⟨⟨AU, 16⟩, by simp [sha2_128s], fun _ h => h⟩
    · rw [List.mem_singleton.mp hr]; exact ⟨below (t₀.gpr .rsp) stack, by simp, hs⟩

/-- The code, inlined, in two runs. -/
theorem fl_inl_ct (G : LGroup V) {C₁ C₂ : Ctx} (F₁ : From C₁) (F₂ : From C₂) (hS : C₁.S = C₂.S) (hA : C₁.AU = C₂.AU) :
    RelCT isa (fun a b => a = C₁.t₀ ∧ b = C₂.t₀) V.fleaves.inline fun _ _ => True := by
  have w : ∀ {C : Ctx}, From C → ∀ a, a = C.t₀ → WP isa (.block [.mov .rdi (.mem (Impl.SlhDsa.X86_64.Fors.var 1))]) a
      fun u => u.gpr .rbx = C.S ∧ u.gpr .rdi = C.AU := fun F a e => by
    subst e
    exact wp_movm (ea_var F.bx) (by rw [Fors.oVar2]; exact Levels.in_scr' F.hw (by decide)) fun u w => WP.block_nil
      ⟨(w.other _ (by decide)).trans F.bx, w.gpr.trans F.v1⟩
  refine RelCT.block_seq (l₁ := [.mov .rdi (.mem (Impl.SlhDsa.X86_64.Fors.var 1))]) (l₂ := ftail V) ?_
  refine relSeq (Fors.ct_load _ _ fun x y ⟨hx, hy⟩ r hr => ?_) (w F₁) (w F₂) (taintR _ (fun x y ⟨hx, hy⟩ r hr => ?_) G.ct.choose_spec)
  · rw [List.mem_singleton.mp hr, hx, hy, F₁.bx, F₂.bx, hS]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.1, hy.1, hS]
    · rw [hx.2, hy.2, hA]

end

/-- The leaves side by side can take the place of `leaves`. -/
theorem leavesFn (G : LGroup V) (hd : V.fleaves.depth ≤ 2) (T : Thash4Impl .sha2 16) (hT : 1 ≤ T.code.depth) :
    LeavesFn sha2_128s T V.fleaves := by
  refine ⟨fun hst hs63 C h => fl_ok G (by omega_using [hst]) hs63 C h, ?_, G.nosp, by omega_using [hd, hT]⟩
  intro stack S AU V4 U2 KP₁ KP₂ idx₁ idx₂ pk₁ a₁ sk₁ pk₂ a₂ sk₂ t₁ t₂ hst hs63 C₁ C₂ hsp h₁ h₂
  have hst8 : 8 ≤ stack := by omega_using [hst]
  have F₁ := from_loop C₁ h₁
  have F₂ := from_loop C₂ h₂
  have ct : RelCT isa (fun a b => a = nar S AU t₁ ∧ b = nar S AU t₂) V.fleaves fun _ _ => True :=
    RelCT.of_inline G.inl (fun x y ⟨hx, hy⟩ => by
        subst hx hy
        obtain ⟨_, _, x₁, _⟩ := fleaves_ok G.ok F₁
        obtain ⟨_, _, x₂, _⟩ := fleaves_ok G.ok F₂
        exact ⟨⟨_, _, x₁⟩, _, _, x₂⟩)
      (fun x y ⟨hx, hy⟩ => by subst hx hy; exact ⟨nar_clear hst8 hs63 C₁, nar_clear hst8 hs63 C₂⟩)
      (fun x y ⟨hx, hy⟩ => by subst hx hy; exact hsp) (fl_inl_ct G F₁ F₂ rfl rfl)
  intro x y tx ty x' y' ⟨hx, hy⟩ e₁ e₂
  subst hx hy
  obtain ⟨u₁, _, r₁, _⟩ := WP.of_inline G.inl (nar_clear hst8 hs63 C₁) (fleaves_ok G.ok F₁)
  obtain ⟨u₂, _, r₂, _⟩ := WP.of_inline G.inl (nar_clear hst8 hs63 C₂) (fleaves_ok G.ok F₂)
  rw [(Exec.det e₁ (nar_run C₁ r₁)).1, (Exec.det e₂ (nar_run C₂ r₂)).1]
  exact ⟨(ct _ _ _ _ _ _ ⟨rfl, rfl⟩ r₁ r₂).1, trivial⟩

/-! ## The implementations -/

theorem lgroup_avx512 : LGroup avx512 where
  ok := avx512_ok
  inl := by kernel_rfl
  nosp := nospB (by kernel_rfl)
  mx := by kernel_rfl
  ct := ⟨_, by taint_decide⟩

theorem lgroup_avx2 : LGroup avx2 where
  ok := avx2_ok
  inl := by kernel_rfl
  nosp := nospB (by kernel_rfl)
  mx := by kernel_rfl
  ct := ⟨_, by taint_decide⟩

theorem ldepth (V : Vec) : V.fleaves.depth ≤ 2 := by
  simp [Vec.fleaves, Vec.fgroup, Vec.hash, Vec.rounds8, Code.depth]

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
