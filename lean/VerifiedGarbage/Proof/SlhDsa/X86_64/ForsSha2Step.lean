module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Group
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsTree
public import VerifiedGarbage.Impl.SlhDsa.X86_64.ForsSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the two hashes of a group of leaves, apart from what surrounds them.

/-!
# SLH-DSA (SHA2) on x86-64: the hashes of a group of FORS leaves

What the code of `Vec.fleaves` keeps from its entry state on (`K`), and what
it has done of the leaves (`GI`). `hash1_ok` and `hash2_ok` are the two hashes
of a group: from `SK.seed` to the private key values, one of which may be
captured, and from those to the leaves.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (zf_eq sext_ofNat eval_ne wp_range_flatMap)
open VG.Proof.SlhDsa.X86_64.Levels (in_scr in_scr')
open VG.Proof.SlhDsa.X86_64.Fors (leafv skv)
open Ver (VB vtmp vrw)

/-- What the leaves are computed from: `scratch`, the tree's signature, the
key pair, the first leaf of the tree and of the subtree in it, the tree's
index, the seeds and addresses, and the entry state. -/
structure Ctx where
  S : Addr
  AU : Addr
  kp : Nat
  V4 : Nat
  U2 : Nat
  idx : Nat
  pk : List Byte
  a16 : List Byte
  sk : List Byte
  t₀ : State

variable {V : Vec} {C : Ctx}

/-- The entry state is as the context says. -/
structure From (C : Ctx) : Prop where
  bx : C.t₀.gpr .rbx = C.S
  r12 : C.t₀.gpr .r12 = BitVec.ofNat 64 C.kp
  hk : C.kp < 2 ^ 32
  r13 : C.t₀.gpr .r13 = BitVec.ofNat 64 C.idx
  hi : C.idx < 4096
  hw : (⟨C.S, 2 ^ 16⟩ : Region) ∈ C.t₀.wr
  hS : C.S.toNat + 2 ^ 16 ≤ 2 ^ 64
  hX : C.V4 + C.U2 + 512 ≤ 57344
  out : ∀ w < 2, InRegions C.t₀.wr (C.AU + BitVec.ofNat 64 (8 * w)) 8
  d : Region.Disjoint ⟨C.AU, 16⟩ ⟨C.S, Layout.oSigTmp⟩
  env : X86_64.Env sha2_128s C.t₀.mem C.S C.pk C.a16
  sk : SkAt sha2_128s C.t₀.mem C.S C.sk
  v1 : C.t₀.mem.readW (at' C.S (Layout.oVar 2 1)) 64 = C.AU
  v2 : C.t₀.mem.readW (at' C.S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 C.U2
  v4 : C.t₀.mem.readW (at' C.S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 C.V4

/-- The private key value of leaf `x`, and the leaf. -/
def Ctx.pv (C : Ctx) (x : Nat) : List Byte := Spec.SlhDsa.prf sha2_128s C.pk C.sk (fld C.a16 6 C.kp 0 x)
def Ctx.lv (C : Ctx) (x : Nat) : List Byte := leafv sha2_128s C.pk C.a16 C.sk C.kp x

/-- The third shared word for the type `ty`. -/
def tyw (a16 : List Byte) (kp ty : Nat) : Word :=
  a16.getD 15 0 ++ BitVec.ofNat 8 ty ++ (BitVec.ofNat 32 kp).extractLsb' 24 8 ++ (BitVec.ofNat 32 kp).extractLsb' 16 8

/-! ## What the code keeps -/

/-- The nodes that the code writes. -/
abbrev nR (S : Addr) : Region := ⟨at' S 12640, 8192⟩

/-- What the groups change. -/
def LF (S : Addr) : List Region := [⟨S, 1600⟩, nR S]

/-- What holds in the groups, with the type `ty`. -/
structure K (V : Vec) (C : Ctx) (δ ty : Nat) (u : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, u.gpr r = C.t₀.gpr r
  rd : u.rd = C.t₀.rd
  wr : u.wr = C.t₀.wr
  frame : Frame (LF C.S) C.t₀.mem u.mem
  rdy : Rdy V δ u
  rdi : u.gpr .rdi = C.AU
  w0 : rw' V u 23 uW0 = C.a16.getD 3 0 ++ C.a16.getD 8 0 ++ C.a16.getD 9 0 ++ C.a16.getD 10 0
  w1 : rw' V u 23 uW1 = C.a16.getD 11 0 ++ C.a16.getD 12 0 ++ C.a16.getD 13 0 ++ C.a16.getD 14 0
  w2 : rw' V u 23 uW2 = tyw C.a16 C.kp ty
  hash : rw' V u 23 uHash = 0
  ust : rw' V u 23 uStep = BitVec.ofNat 32 (C.V4 + C.idx)
  pad : rw' V u 23 uPad = 0x8000
  len : rw' V u 23 uLen = 816
  ones : rw' V u 23 uOnes = 0xffffffff
  kps : ∀ j < 4 * V.G, rw' V u 20 j = BitVec.ofNat 32 C.kp <<< 16

variable {δ ty ty' : Nat} {u u' : State}

theorem K.bx (F : From C) (h : K V C δ ty u) : u.gpr .rbx = C.S := (h.gpr _ (by decide)).trans F.bx
theorem K.hw (F : From C) (h : K V C δ ty u) : (⟨C.S, 2 ^ 16⟩ : Region) ∈ u.wr := by rw [h.wr]; exact F.hw

/-- `K` through code that writes only rows. -/
theorem K.step (H : Ok V) (F : From C) (h : K V C δ ty u) (hg : ∀ r, r ∈ calleeSaved ∨ r = .r8 ∨ r = .rdi → u'.gpr r = u.gpr r)
    (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (hf : Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem)
    (h2 : rw' V u' 23 uW2 = tyw C.a16 C.kp ty') (hs : ∀ k < 8, k ≠ uW2 → rw' V u' 23 k = rw' V u 23 k)
    (h20 : ∀ j < 4 * V.G, rw' V u' 20 j = rw' V u 20 j) : K V C δ ty' u' :=
  ⟨fun r hr => (hg r (.inl hr)).trans (h.gpr r hr), hrd.trans h.rd, hwr.trans h.wr,
    h.frame.trans ((rows_scr H h.rdy (h.bx F) hf).sub fun q hq => ⟨q, by rw [List.mem_singleton.mp hq]; exact .head _, fun _ h => h⟩),
    ⟨h.rdy.hδ, by rw [hg _ (.inr (.inl rfl)), hg _ (.inl (by decide))]; exact h.rdy.r8,
      by rw [hg _ (.inl (by decide)), hwr]; exact h.rdy.scr⟩,
    (hg _ (.inr (.inr rfl))).trans h.rdi, (hs _ (by decide) (by decide)).trans h.w0, (hs _ (by decide) (by decide)).trans h.w1, h2,
    (hs _ (by decide) (by decide)).trans h.hash, (hs _ (by decide) (by decide)).trans h.ust, (hs _ (by decide) (by decide)).trans h.pad,
    (hs _ (by decide) (by decide)).trans h.len, (hs _ (by decide) (by decide)).trans h.ones, fun j hj => (h20 j hj).trans (h.kps j hj)⟩

/-- `K` and the rows through a write of nodes. -/
theorem K.far (H : Ok V) (F : From C) (h : K V C δ ty u) (hg : u'.gpr = u.gpr) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (hf : Frame [nR C.S] u.mem u'.mem) : K V C δ ty u' ∧ ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l := by
  have hm := rows_le H
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hδ := h.rdy.hδ
  have R : ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l := fun r hr l hl => by
    have := at_lt H hr hl
    unfold rw' rowW
    rw [hg, h.rdy.r8, h.bx F, Offset.add_add]
    refine hf.readW (r := ⟨at' C.S (δ + V.at r l), 4⟩) (by simp [Region.Contains]) (fun q hq => ?_) (by decide)
    rw [List.mem_singleton.mp hq]
    exact Offset.disjoint C.S (by omega_using [this, hm, hδ]) (by omega_using [this, hm, hδ]) (by omega_using [])
  have s : ∀ k < 8, rw' V u' 23 k = rw' V u 23 k := fun k hk => R 23 (by decide) k (Nat.lt_of_lt_of_le hk hG)
  exact ⟨⟨fun r hr => by rw [hg]; exact h.gpr r hr, hrd.trans h.rd, hwr.trans h.wr,
    h.frame.trans (hf.sub fun q hq => ⟨q, by rw [List.mem_singleton.mp hq]; exact .tail _ (.head _), fun _ h => h⟩),
    h.rdy.of hg hwr, by rw [hg]; exact h.rdi, (s _ (by decide)).trans h.w0, (s _ (by decide)).trans h.w1, (s _ (by decide)).trans h.w2,
    (s _ (by decide)).trans h.hash, (s _ (by decide)).trans h.ust, (s _ (by decide)).trans h.pad, (s _ (by decide)).trans h.len,
    (s _ (by decide)).trans h.ones, fun j hj => (R 20 (by decide) j hj).trans (h.kps j hj)⟩, R⟩

/-- A part of `scratch` that the groups leave alone. -/
theorem LF_disj {S : Addr} {o l : Nat} (h₁ : 1600 ≤ o) (h₂ : o + l ≤ 12640 ∨ 20832 ≤ o) (h₃ : o + l ≤ 65536) :
    ∀ r ∈ LF S, Region.Disjoint ⟨at' S o, l⟩ r := fun r hr => by
  simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint_base S h₁ (by omega_using [h₃])
  · exact Offset.disjoint S (by omega_using [h₂]) (by omega_using [h₃]) (by omega_using [])

theorem K.sk (F : From C) (h : K V C δ ty u) : SkAt sha2_128s u.mem C.S C.sk :=
  (bytesAt_frame h.frame (LF_disj (o := 3168) (l := 16) (by decide) (by decide) (by decide)) (by decide)).trans F.sk

/-- The hash value after `PK.seed`'s block. -/
theorem K.mid (F : From C) (h : K V C δ ty u) : Spec.Sha256.stateAt u.mem (C.S + BitVec.ofNat 64 1600) =
    Proof.Sha256.md.compressList Spec.Sha256.H0 (C.pk ++ Spec.SlhDsa.toByte 0 (64 - C.pk.length)) 1 := by
  refine (sha2Fam.tab_frame (pk := C.pk) F.env.rc h.frame fun q h₁ h₂ r hr => ?_ : MidTable C.pk u.mem C.S)
  exact LF_disj (l := 1) h₁ (by omega_using [h₂]) (by omega_using [h₂]) r hr

/-! ## What is done of the leaves -/

/-- The first `n` nodes are the subtree's leaves. -/
def Nodes (C : Ctx) (n : Nat) (m : Mem) : Prop := ∀ i < n, bytesAt m (at' C.S (12640 + i * 16)) 16 = C.lv (C.V4 + C.U2 + i)

theorem Nodes.rows {n : Nat} {m m' : Mem} (h : Nodes C n m) (hn : n ≤ 512) (hf : Frame [⟨C.S, 1600⟩] m m') : Nodes C n m' := fun i hi =>
  (bytesAt_frame hf (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base C.S (by omega_using []) (by omega_using [hi, hn])) (by decide)).trans (h i hi)

/-- What lane `j` has captured after the first `c` leaves: the private key
value of the tree's index, if the lane computed it, and else zeros. -/
def capv (V : Vec) (C : Ctx) (c j : Nat) : List Byte :=
  if C.U2 ≤ C.idx ∧ C.idx < C.U2 + c ∧ (C.idx - C.U2) % (4 * V.G) = j then C.pv (C.V4 + C.idx) else List.replicate 16 0

/-- Between two parts of a group: the addresses of `a` leaves are laid out,
and the private key values of `c` and `n` nodes are computed. -/
structure GI (V : Vec) (C : Ctx) (δ ty a c n : Nat) (u : State) : Prop where
  k : K V C δ ty u
  cap : ∀ j < 4 * V.G, vb (col V (u.gpr .r8) u.mem j) 16 = capv V C c j
  nd : Nodes C n u.mem
  rsi : u.gpr .rsi = BitVec.ofNat 64 (16 * n)
  r11 : u.gpr .r11 = BitVec.ofNat 64 (C.V4 + C.U2 + a)

/-- The registers that the code of a group changes. -/
abbrev ltmp : List Reg := [.rax, .rcx, .rdx, .r9, .r10]

theorem ltmp_k {r : Reg} (h : r ∈ calleeSaved ∨ r = .r8 ∨ r = .rdi) : r ∉ ltmp := by
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> decide

theorem ltmp_v {r : Reg} (h : r ∈ ltmp) : r ∈ vtmp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

variable {a c n : Nat}

theorem GI.step (H : Ok V) (F : From C) (hn : n ≤ 512) (h : GI V C δ ty a c n u) (hg : ∀ r, r ∉ ltmp → u'.gpr r = u.gpr r)
    (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (hf : Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem)
    (hs : ∀ k < 8, rw' V u' 23 k = rw' V u 23 k) (hr : ∀ r, 16 ≤ r → r < 21 → ∀ j < 4 * V.G, rw' V u' r j = rw' V u r j) :
    GI V C δ ty a c n u' :=
  ⟨h.k.step H F (fun r hr => hg r (ltmp_k hr)) hrd hwr hf ((hs _ (by decide)).trans h.k.w2) (fun k hk _ => hs k hk) (hr 20 (by decide) (by decide)),
    fun j hj => (vb_congr fun k hk => hr (16 + k) (Nat.le_add_right ..) (by omega_using [hk]) j hj).trans (h.cap j hj),
    h.nd.rows hn (rows_scr H h.k.rdy (h.k.bx F) hf), (hg _ (by decide)).trans h.rsi, (hg _ (by decide)).trans h.r11⟩

theorem GI.upd (H : Ok V) (F : From C) (hn : n ≤ 512) (h : GI V C δ ty a c n u) {d : Reg} {v : BitVec 64} (w : Upd u u' d v)
    (hd : d ∈ ltmp) : GI V C δ ty a c n u' :=
  h.step H F hn (fun r hr => w.other r fun e => hr (e ▸ hd)) w.rd w.wr (by rw [w.mem]; exact Frame.refl _ _)
    (fun _ _ => vrw w (ltmp_v hd) _ _) fun _ _ _ _ _ => vrw w (ltmp_v hd) _ _

theorem GI.same (H : Ok V) (F : From C) (hn : n ≤ 512) (h : GI V C δ ty a c n u) {r j : Nat} {v : Word} (e : RowSet V u u' r j v)
    (hr : r = 21 ∨ r = 22) : GI V C δ ty a c n u' := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  exact h.step H F hn (fun _ _ => by rw [e.gpr]) e.rd e.wr e.frame
    (fun k hk => (e.rw' (by decide) (Nat.lt_of_lt_of_le hk hG)).trans (ite_eq_right (by omega_using [hr])))
    fun q h₁ h₂ l hl => (e.rw' (by omega_using [h₂]) hl).trans (ite_eq_right (by omega_using [hr, h₂]))

/-- Flags only. -/
theorem GI.flg (h : GI V C δ ty a c n u) (hg : u'.gpr = u.gpr) (hm : u'.mem = u.mem) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)  :
    GI V C δ ty a c n u' := by
  have R : ∀ r l, rw' V u' r l = rw' V u r l := fun r l => by unfold rw'; rw [hg, hm]
  exact ⟨⟨fun r hr => by rw [hg]; exact h.k.gpr r hr, hrd.trans h.k.rd, hwr.trans h.k.wr, by rw [hm]; exact h.k.frame, h.k.rdy.of hg hwr,
    by rw [hg]; exact h.k.rdi, (R _ _).trans h.k.w0, (R _ _).trans h.k.w1, (R _ _).trans h.k.w2, (R _ _).trans h.k.hash, (R _ _).trans h.k.ust,
    (R _ _).trans h.k.pad, (R _ _).trans h.k.len, (R _ _).trans h.k.ones, fun j hj => (R _ _).trans (h.k.kps j hj)⟩,
    by rw [hg, hm]; exact h.cap, by rw [hm]; exact h.nd, by rw [hg]; exact h.rsi, by rw [hg]; exact h.r11⟩

/-! ## The type -/

/-- `xor r32, imm32`. -/
theorem wp_xor32i {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (((s.gpr d).setWidth 32 ^^^ v).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu32 .xor d (.imm v) :: is)) s Q := WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

theorem ty_xor (b c d : Byte) : (b ++ BitVec.ofNat 8 6 ++ c ++ d : Word) ^^^ 0x50000 = b ++ BitVec.ofNat 8 3 ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem ty_xor' (b c d : Byte) : (b ++ BitVec.ofNat 8 3 ++ c ++ d : Word) ^^^ 0x50000 = b ++ BitVec.ofNat 8 6 ++ c ++ d := by
  rw [← ty_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The other of the types 3 and 6. -/
theorem fturn_ok (H : Ok V) (F : From C) (h : K V C δ ty u) (hty : ty = 6 ∧ ty' = 3 ∨ ty = 3 ∧ ty' = 6) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', K V C δ ty' u' → (∀ g, g ≠ .rax → u'.gpr g = u.gpr g) → Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem →
      (∀ r < 23, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l) → WP isa (.block is) u' Q) :
    WP isa (.block (V.fturn ++ is)) u Q := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  unfold Vec.fturn
  refine wp_mov32m (at_off ..) (inRegions_rw (h.rdy.row H (at_lt H (r := 23) (j := uW2) (by decide) (hw _ (by decide))))) fun u₁ w₁ =>
    wp_xor32i fun u₂ w₂ => ?_
  have g₂ : ∀ g, g ≠ .rax → u₂.gpr g = u.gpr g := fun g hg => by rw [w₂.other g hg, w₁.other g hg]
  have m₂ : u₂.mem = u.mem := by rw [w₂.mem, w₁.mem]
  have r₂ : Rdy V δ u₂ := ⟨h.rdy.hδ, by rw [g₂ _ (by decide), g₂ _ (by decide)]; exact h.rdy.r8,
    by rw [g₂ _ (by decide), w₂.wr, w₁.wr]; exact h.rdy.scr⟩
  have x₂ : (u₂.gpr .rax).setWidth 32 = tyw C.a16 C.kp ty' := by
    rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id]
    refine (congrArg (· ^^^ (0x50000 : Word)) (h.w2 : rw' V u 23 uW2 = _)).trans ?_
    rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ty_xor _ _ _
    · exact ty_xor' _ _ _
  refine wp_rowSet H r₂ (r := 23) (j := uW2) (by decide) (hw _ (by decide)) fun u₃ e₃ => ?_
  have R : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₃ r l = if r = 23 ∧ l = uW2 then tyw C.a16 C.kp ty' else rw' V u r l := fun r hr l hl => by
    rw [e₃.rw' hr hl, x₂, vrw w₂ (by decide), vrw w₁ (by decide)]
  have g₃ : ∀ g, g ≠ .rax → u₃.gpr g = u.gpr g := fun g hg => by rw [e₃.gpr, g₂ g hg]
  have f₃ : Frame [⟨u.gpr .r8, V.sz⟩] u.mem u₃.mem := by have := e₃.frame; rwa [g₂ _ (by decide), m₂] at this
  have R' : ∀ r < 23, ∀ l < 4 * V.G, rw' V u₃ r l = rw' V u r l := fun r hr l hl =>
    (R r (by omega_using [hr]) l hl).trans (ite_eq_right (by omega_using [hr]))
  exact k u₃ (h.step H F (fun r hr => g₃ r fun e => ltmp_k hr (by rw [e]; decide)) (e₃.rd.trans (w₂.rd.trans w₁.rd)) (e₃.wr.trans (w₂.wr.trans w₁.wr)) f₃
    ((R 23 (by decide) _ (hw _ (by decide))).trans (ite_eq_left ⟨rfl, rfl⟩))
    (fun k hk h₂ => (R 23 (by decide) k (hw k hk)).trans (ite_eq_right fun c => h₂ c.2)) (R' 20 (by decide))) g₃ f₃ R'

/-! ## The hashes -/

/-- A lane's words are those of leaf `x`. -/
theorem K.msg (h : K V C δ ty u) {j x : Nat} (hj : j < 4 * V.G) (hx : x < 65536) (h21 : rw' V u 21 j = BitVec.ofNat 32 x) :
    Msg (envOf V u) (col V (u.gpr .r8) u.mem j) C.a16 ty C.kp 0 x where
  w0 := h.w0
  w1 := h.w1
  w2 := h.w2
  w3 := (h.kps j hj).trans BitVec.or_zero.symm
  w4 := by
    show rw' V u 21 j >>> 16 <<< 16 = _
    rw [h21, shr16_zero hx]; rfl
  w5 := by
    show rw' V u 23 uHash ||| rw' V u 21 j <<< 16 = _
    rw [h.hash, h21]; exact BitVec.zero_or
  pad := h.pad
  len := h.len

/-- The mask of the lanes whose index is the captured one. -/
theorem mask_eq {x y : Nat} (hx : x < 65536) (hy : y < 65536) :
    (((BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 y) + 0xffffffff).sshiftRight 31 : Word) = if x = y then 0xffffffff else 0 := by
  by_cases c : x = y
  · subst c; rw [ite_eq_left rfl, BitVec.xor_self]; decide
  rw [ite_eq_right c]
  generalize hz : BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 y = z
  have h0 : z.toNat ≠ 0 := fun e => c (by
    have e' : BitVec.ofNat 32 x = BitVec.ofNat 32 y := by
      rw [← BitVec.xor_eq_zero_iff, hz]; exact BitVec.eq_of_toNat_eq e
    have := congrArg BitVec.toNat e'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx]), Nat.mod_eq_of_lt (by omega_using [hy])] at this
    exact this)
  have h1 : z.toNat < 2 ^ 16 := by
    rw [← hz, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx]), Nat.mod_eq_of_lt (by omega_using [hy])]
    exact Nat.xor_lt_two_pow hx hy
  have e : (z + 0xffffffff).toNat = z.toNat - 1 := by
    rw [BitVec.toNat_add, show (0xffffffff : Word).toNat = 4294967295 from rfl]; omega_using [h0, h1]
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_decide, e]; exact decide_eq_false (by omega_using [h1]))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (by omega_using [h1])

/-- A lane's captured value after the next leaves. -/
theorem capv_succ (H : Ok V) {x j : Nat} (hx : 4 * V.G ∣ x) (hj : j < 4 * V.G) :
    capv V C (x + 4 * V.G) j = if C.U2 + x + j = C.idx then C.pv (C.V4 + C.idx) else capv V C x j := by
  have hG := H.hG
  unfold capv
  by_cases c : C.U2 + x + j = C.idx
  · rw [ite_eq_left c, ite_eq_left]
    rcases hG with hG | hG <;> rw [hG] at hx hj ⊢ <;> omega_using [hx, hj, c]
  · rw [ite_eq_right c]
    have : (C.U2 ≤ C.idx ∧ C.idx < C.U2 + (x + 4 * V.G) ∧ (C.idx - C.U2) % (4 * V.G) = j) ↔
        (C.U2 ≤ C.idx ∧ C.idx < C.U2 + x ∧ (C.idx - C.U2) % (4 * V.G) = j) := by
      rcases hG with hG | hG <;> rw [hG] at hx hj ⊢ <;> omega_using [hx, hj, c]
    simp only [this]

/-- Before the first hash: the leaves from `x` on are laid out in the lanes below `n`. -/
structure PL (V : Vec) (C : Ctx) (δ x n : Nat) (u : State) : Prop where
  gi : GI V C δ 6 (x + n) x x u
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  seed : ∀ w < 4, ∀ j < 4 * V.G, rw' V u w j = seedW C.sk w
  adr : ∀ j < n, rw' V u 21 j = BitVec.ofNat 32 (C.V4 + C.U2 + x + j)
  ix : ∀ j < n, rw' V u 22 j = BitVec.ofNat 32 (C.V4 + C.U2 + x + j)

/-- After a hash: the lanes hold the values `f` of the leaves from `x` on. -/
structure HL (V : Vec) (C : Ctx) (δ ty x : Nat) (f : Nat → List Byte) (u : State) : Prop where
  gi : GI V C δ ty (x + 4 * V.G) (x + 4 * V.G) x u
  adr : ∀ j < 4 * V.G, rw' V u 21 j = BitVec.ofNat 32 (C.V4 + C.U2 + x + j)
  vals : ∀ j < 4 * V.G, vb (col V (u.gpr .r8) u.mem j) 0 = f (C.V4 + C.U2 + x + j)

theorem K.hm (F : From C) (h : K V C δ ty u) : ∀ k, (hk : k < 8) →
    (envOf V u).mid k = (Spec.Sha256.stateAt u.mem (C.S + BitVec.ofNat 64 1600))[k] := fun k hk => by
  simp only [envOf, Spec.Sha256.stateAt, Vector.getElem_ofFn]
  rw [h.bx F, Offset.add_add]

/-- `SameH` changes none of the registers that the groups keep. -/
theorem sameH_g {s s' : State} (e : SameH V s s') {r : Reg} (h : r ∉ ltmp) : s'.gpr r = s.gpr r :=
  e.gpr r fun c => h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c ⊢; rcases c with c | c | c | c <;> simp [c])

/-- The private key values. -/
theorem hash1_ok (H : Ok V) (F : From C) {x : Nat} (hx : 4 * V.G ∣ x) (hx' : x + 4 * V.G ≤ 512) (h : PL V C δ x (4 * V.G) u) :
    WP isa (.seq V.hash (.block (V.capture ++ V.fturn))) u (HL V C δ 3 x C.pv) := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hX := F.hX
  have hi := F.hi
  have k := h.gi.k
  have hmid := k.mid F
  have hm := k.hm F
  generalize Spec.Sha256.stateAt u.mem (C.S + BitVec.ofNat 64 1600) = HV at hmid hm
  have hpk : C.pk.length = 16 := F.env.pk_length
  have h16 := F.env.a16_length
  have hsk : C.sk.length = 16 := by rw [← (F.sk : bytesAt _ _ _ = _)]; simp [bytesAt]; rfl
  refine step_vec H (st_of k.rdy) hm fun u₁ E' L' e₁ a s₁ S' => ?_
  have low : ∀ r < 23, ∀ j < 4 * V.G, rw' V u₁ r j = (L' j).m r := s₁.m
  have shr : ∀ k < 8, rw' V u₁ 23 k = rw' V u 23 k := fun k hk => (s₁.sh k (by omega_using [hk])).trans (a.sh k hk)
  have hi20 : ∀ r, 20 ≤ r → r < 23 → ∀ j < 4 * V.G, rw' V u₁ r j = rw' V u r j := fun r h₁ h₂ j hj =>
    (low r h₂ j hj).trans ((S' j).keep r h₁)
  have k₁ : K V C δ 6 u₁ := k.step H F (fun r hr => sameH_g e₁ (ltmp_k hr)) e₁.rd e₁.wr e₁.frame ((shr _ (by decide)).trans k.w2)
    (fun k hk _ => shr k hk) (hi20 20 (by decide) (by decide))
  rw [← List.append_nil V.fturn]
  refine fturn_ok H F k₁ (.inl ⟨rfl, rfl⟩) fun u₂ k₂ g₂ f₂ R₂ => WP.block_nil ?_
  -- A lane's new value.
  have new : ∀ j < 4 * V.G, ∀ (m' : Nat → Word) (r : Nat), (∀ k, (hk : k < 4) → m' (r + k) =
      (Spec.Sha256.compress HV (msg (envOf V u) (col V (u.gpr .r8) u.mem j)))[k]) → vb m' r = C.pv (C.V4 + C.U2 + x + j) := fun j hj m' r hk => by
    rw [(k.msg hj (by omega_using [hX, hx', hj]) (h.adr j hj)).th hpk h16 hmid hk, vb_seed hsk fun w hw => h.seed w hw j hj]
    exact sz.fam.tw.prf _ _ _ hpk (fld_length h16 _ _ _ _)
  refine ⟨⟨k₂, fun j hj => ?_, ?_, ?_, ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · rw [capv_succ H hx hj]
    have hmk : mask (envOf V u) (col V (u.gpr .r8) u.mem j) = if C.V4 + C.U2 + x + j = C.V4 + C.idx then 0xffffffff else 0 := by
      have e₁ : (envOf V u).sh uStep = BitVec.ofNat 32 (C.V4 + C.idx) := k.ust
      have e₂ : (envOf V u).sh uOnes = 0xffffffff := k.ones
      rw [mask, e₁, e₂, show col V (u.gpr .r8) u.mem j 22 = _ from h.ix j hj]
      exact mask_eq (by omega_using [hX, hx', hj]) (by omega_using [hX, hi])
    have cap : ∀ q, (hq : q < 4) → rowW V (u₂.gpr .r8) u₂.mem (16 + q) j = _ := fun q hq =>
      (R₂ (16 + q) (by omega_using [hq]) j hj).trans ((low (16 + q) (by omega_using [hq]) j hj).trans ((S' j).cap q hq))
    by_cases c : C.U2 + x + j = C.idx
    · rw [ite_eq_left (by omega_using [c])] at hmk
      rw [ite_eq_left c, show C.V4 + C.idx = C.V4 + C.U2 + x + j by omega_using [c]]
      refine new j hj _ 16 fun q hq => (cap q hq).trans ?_
      show _ ^^^ (_ &&& mask (envOf V u) (col V (u.gpr .r8) u.mem j)) = _
      rw [hmk]; exact sel_ones _ _
    · rw [ite_eq_right (by omega_using [c])] at hmk
      rw [ite_eq_right c, ← h.gi.cap j hj]
      refine vb_congr fun q hq => (cap q hq).trans ?_
      show _ ^^^ (_ &&& mask (envOf V u) (col V (u.gpr .r8) u.mem j)) = _
      rw [hmk]; exact sel_zero _ _
  · exact (h.gi.nd.rows (by omega_using [hx']) (rows_scr H k.rdy (k.bx F) e₁.frame)).rows (by omega_using [hx'])
      (rows_scr H k₁.rdy (k₁.bx F) f₂)
  · rw [g₂ _ (by decide), sameH_g e₁ (by decide)]; exact h.gi.rsi
  · rw [g₂ _ (by decide), sameH_g e₁ (by decide)]; exact h.gi.r11
  · rw [R₂ 21 (by decide) j hj, hi20 21 (by decide) (by decide) j hj]; exact h.adr j hj
  · refine new j hj _ 0 fun q hq => (R₂ (0 + q) (by omega_using [hq]) j hj).trans ((low (0 + q) (by omega_using [hq]) j hj).trans ?_)
    rw [Nat.zero_add]; exact (S' j).val q hq

/-- The words after a hash alone. -/
theorem fin_sem {E E' : WotsSha2.Env} (a : Ag E E') {L L₁ : Lane} {H : Spec.Sha256.HashValue} (hm : ∀ k, (h : k < 8) → E.mid k = H[k])
    (h : Before H (msg E L.m) L.m 8 L₁) : let L' := sem E' (finalOps ++ []) L₁
    (∀ k, (h : k < 4) → L'.m k = (Spec.Sha256.compress H (msg E L.m))[k]) ∧ ∀ r, 16 ≤ r → L'.m r = L.m r := by
  intro L'
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := h.1
  have v0 : L₁.x .xmm0 = (Spec.Sha256.rounds H (msg E L.m) 64)[0] := h0
  have v1 : L₁.x .xmm1 = (Spec.Sha256.rounds H (msg E L.m) 64)[1] := h1
  have v2 : L₁.x .xmm2 = (Spec.Sha256.rounds H (msg E L.m) 64)[2] := h2
  have v3 : L₁.x .xmm3 = (Spec.Sha256.rounds H (msg E L.m) 64)[3] := h3
  refine ⟨fun k hk => ?_, fun r hr => (sem_keep E' _ (n := 4) (by decide) L₁ (by omega_using [hr])).trans (h.2.2 r hr)⟩
  show _ = (Vector.zipWith (· + ·) (Spec.Sha256.rounds H (msg E L.m) 64) H)[k]
  rw [Vector.getElem_zipWith, ← hm k (by omega_using [hk]), ← a.mid k]
  match k, hk with
  | 0, _ => rw [← v0]; rfl
  | 1, _ => rw [← v1]; rfl
  | 2, _ => rw [← v2]; rfl
  | 3, _ => rw [← v3]; rfl

/-- The leaves. -/
theorem hash2_ok (H : Ok V) (F : From C) {x : Nat} (hx' : x + 4 * V.G ≤ 512) (h : HL V C δ 3 x C.pv u) :
    WP isa (.seq V.hash (.block (V.fturn ++ ([.mov32 .r10 (.imm 0)] : List Instr)))) u fun u' => HL V C δ 6 x C.lv u' ∧ u'.gpr .r10 = BitVec.ofNat 64 0 := by
  have hX := F.hX
  have k := h.gi.k
  have hmid := k.mid F
  have hm := k.hm F
  generalize Spec.Sha256.stateAt u.mem (C.S + BitVec.ofNat 64 1600) = HV at hmid hm
  have hpk : C.pk.length = 16 := F.env.pk_length
  have h16 := F.env.a16_length
  refine hash_vec H (st_of k.rdy) hm (os := []) (fun _ h => absurd h List.not_mem_nil) rfl fun u₁ E' L₁ L' e₁ a s₁ b eL => ?_
  have q := fun l => fin_sem a hm (b l)
  have low : ∀ r < 23, ∀ j < 4 * V.G, rw' V u₁ r j = (L' j).m r := s₁.m
  have hi : ∀ r, 16 ≤ r → r < 23 → ∀ j < 4 * V.G, rw' V u₁ r j = rw' V u r j := fun r h₁ h₂ j hj => by
    rw [low r h₂ j hj, eL j]; exact (q j).2 r h₁
  have g₁ : GI V C δ 3 (x + 4 * V.G) (x + 4 * V.G) x u₁ := h.gi.step H F (by omega_using [hx']) (fun r hr => sameH_g e₁ hr) e₁.rd e₁.wr e₁.frame
    (fun k hk => (s₁.sh k (by omega_using [hk])).trans (a.sh k hk)) fun r h₁ h₂ => hi r h₁ (by omega_using [h₂])
  refine fturn_ok H F g₁.k (.inr ⟨rfl, rfl⟩) fun u₂ k₂ g₂ f₂ R₂ => wp_mov32i fun u₃ w₃ => WP.block_nil ?_
  have G₂ : GI V C δ 6 (x + 4 * V.G) (x + 4 * V.G) x u₂ :=
    ⟨k₂, fun j hj => (vb_congr fun k hk => R₂ (16 + k) (by omega_using [hk]) j hj).trans (g₁.cap j hj),
      g₁.nd.rows (by omega_using [hx']) (rows_scr H g₁.k.rdy (g₁.k.bx F) f₂), (g₂ _ (by decide)).trans g₁.rsi, (g₂ _ (by decide)).trans g₁.r11⟩
  have R : ∀ r < 23, ∀ j < 4 * V.G, rw' V u₃ r j = rw' V u₁ r j := fun r hr j hj => (vrw w₃ (by decide) r j).trans (R₂ r hr j hj)
  refine ⟨⟨G₂.upd H F (by omega_using [hx']) w₃ (by decide), fun j hj => ?_, fun j hj => ?_⟩, w₃.gpr⟩
  · rw [R 21 (by decide) j hj, hi 21 (by decide) (by decide) j hj]; exact h.adr j hj
  · refine ((k.msg hj (by omega_using [hX, hx', hj]) (h.adr j hj)).th hpk h16 hmid fun q' hq => (R (0 + q') (by omega_using [hq]) j hj).trans
      ((low (0 + q') (by omega_using [hq]) j hj).trans ?_)).trans ?_
    · rw [eL j, Nat.zero_add]; exact (q j).1 q' hq
    · rw [h.vals j hj]
      exact sz.fam.tw.F _ _ _ hpk (fld_length h16 _ _ _ _)

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
