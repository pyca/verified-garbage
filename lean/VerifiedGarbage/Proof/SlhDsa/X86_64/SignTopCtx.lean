module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Contracts
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shake
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SetupCalls
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4AvxCorrect
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsGroup

/-!
# SLH-DSA (SHAKE) on x86-64, `sign`: where everything is

Untrusted: everything here is checked by Lean. A run of `sign` (`SL`): the
stack it uses, `st + 80` bytes from `B` up (the calls' `st + 8` bytes, `CS`,
then the frame of nine words, `FR`, from `SP`), `scratch` at `S`, and the
buffers. `Ctx` is what holds in the frame once its prologue has saved the
callee-saved registers and set up `scratch`: the permissions, `rsp`, `rbx`,
the callee-saved registers, the frame's slots and the formatted message's
two bytes, the saved registers, the table of the family's `thash4`, the four keys at
`oKeys`, `PK.seed` in every lane, and that memory changed only in
`scratch`, the stack and the signature. Writes elsewhere in `scratch`, in
`CS` or in the signature keep it (`Ctx.of_frame`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG VG.X86_64
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout savedRegs)
open VG.Impl.SlhDsa.X86_64.Shake (oKgSave)

/-- A run of `sign`. -/
structure SL where
  /-- The lowest byte of the stack it uses. -/
  B : Addr
  /-- The stack of its calls but their return address. -/
  st : Nat
  S : Addr
  sk : Addr
  msg : Addr
  len : BitVec 64
  ctx : Addr
  ctxLen : BitVec 64
  rnd : Addr
  sig : Addr
  sigL : Nat
  n : Nat
  /-- The family of hash functions, whose table `thash4` reads. -/
  fam : Spec.SlhDsa.Family

namespace SL

variable (L : SL)

abbrev SP : Addr := L.B + BitVec.ofNat 64 (L.st + 8)
abbrev FR : Region := ⟨L.SP, 72⟩
abbrev STK : Region := ⟨L.B, L.st + 80⟩
abbrev CS : Region := ⟨L.B, L.st + 8⟩
abbrev RET : Region := ⟨L.B + BitVec.ofNat 64 (L.st + 80), 8⟩
abbrev ARGS : Region := ⟨L.B + BitVec.ofNat 64 (L.st + 88), 16⟩
abbrev SCR : Region := ⟨L.S, 65536⟩
abbrev SK : Region := ⟨L.sk, 4 * L.n⟩
abbrev MSG : Region := ⟨L.msg, L.len.toNat⟩
abbrev CTX : Region := ⟨L.ctx, L.ctxLen.toNat⟩
abbrev RND : Region := ⟨L.rnd, L.n⟩
abbrev SIG : Region := ⟨L.sig, L.sigL⟩
abbrev rd : List Region := [L.SK, L.MSG, L.CTX, L.RND, L.ARGS]

/-- The parts of `scratch` `Ctx` keeps: the round constants, the keys, the
saved registers, and the lanes' `PK.seed`. -/
def prot : List Region :=
  [⟨at' L.S 1600, 768⟩, ⟨at' L.S Layout.oKeys, 128⟩, ⟨at' L.S oKgSave, 48⟩] ++
    (List.range 4).flatMap fun k => [⟨at' L.S (Layout.laneA k), L.n⟩, ⟨at' L.S (Layout.laneB k), L.n⟩]

/-- What the precondition says of where everything is. -/
structure Ok : Prop where
  nB : L.B.toNat + L.st + 104 ≤ 2 ^ 64
  st62 : L.st < 2 ^ 62
  nS : L.S.toNat + 65536 ≤ 2 ^ 64
  nSk : L.sk.toNat + 4 * L.n ≤ 2 ^ 64
  nMsg : L.msg.toNat + L.len.toNat ≤ 2 ^ 64
  nCtx : L.ctx.toNat + L.ctxLen.toNat ≤ 2 ^ 64
  nRnd : L.rnd.toNat + L.n ≤ 2 ^ 64
  nSig : L.sig.toNat + L.sigL ≤ 2 ^ 64
  ctxLt : L.ctxLen.toNat < 256
  n : L.n = 16 ∨ L.n = 24 ∨ L.n = 32
  sigN : L.n ≤ L.sigL
  sSk : L.SCR.Disjoint L.SK
  sMsg : L.SCR.Disjoint L.MSG
  sCtx : L.SCR.Disjoint L.CTX
  sRnd : L.SCR.Disjoint L.RND
  sSig : L.SCR.Disjoint L.SIG
  sArgs : L.SCR.Disjoint L.ARGS
  kSk : L.STK.Disjoint L.SK
  kMsg : L.STK.Disjoint L.MSG
  kCtx : L.STK.Disjoint L.CTX
  kRnd : L.STK.Disjoint L.RND
  kSig : L.STK.Disjoint L.SIG
  kScr : L.STK.Disjoint L.SCR
  rScr : L.RET.Disjoint L.SCR
  rSig : L.RET.Disjoint L.SIG
  gSk : L.SIG.Disjoint L.SK
  gMsg : L.SIG.Disjoint L.MSG
  gCtx : L.SIG.Disjoint L.CTX
  gRnd : L.SIG.Disjoint L.RND
  gArgs : L.SIG.Disjoint L.ARGS

end SL

/-- The formatted message `M′`: the frame's two bytes, then the context
string and the message as on entry. -/
abbrev Mp (L : SL) (m₀ : Mem) : List Byte :=
  [0, BitVec.ofNat 8 L.ctxLen.toNat] ++ bytesAt m₀ L.ctx L.ctxLen.toNat ++ bytesAt m₀ L.msg L.len.toNat

/-- A part of `scratch` `Ctx` does not keep, of the calls' stack, or of the
signature. -/
def Free (L : SL) (r : Region) : Prop :=
  (Region.Sub r L.SCR ∧ ∀ q ∈ L.prot, r.Disjoint q) ∨ Region.Sub r L.CS ∨ Region.Sub r L.SIG

/-- In the frame, after its prologue: `g` are the registers on entry, `m₀`
the memory. -/
structure Ctx (L : SL) (g : Reg → BitVec 64) (m₀ : Mem) (t : State) : Prop where
  rd : t.rd = L.rd
  wr : t.wr = L.FR :: [L.SIG, L.SCR]
  rsp : t.gpr .rsp = L.SP
  rbx : t.gpr .rbx = L.S
  cs : ∀ r ∈ calleeSaved, r ≠ .rsp → r ≠ .rbx → t.gpr r = g r
  saved : ∀ i < 5, t.mem.readW (at' L.S (oKgSave + 8 * i)) 64 = g (savedRegs.getD i .rbx)
  pScr : t.mem.readW (L.SP + BitVec.ofNat 64 8) 64 = L.S
  pRnd : t.mem.readW (L.SP + BitVec.ofNat 64 16) 64 = L.rnd
  pSig : t.mem.readW (L.SP + BitVec.ofNat 64 24) 64 = L.sig
  pCtxLen : t.mem.readW (L.SP + BitVec.ofNat 64 32) 64 = L.ctxLen
  pCtx : t.mem.readW (L.SP + BitVec.ofNat 64 40) 64 = L.ctx
  pLen : t.mem.readW (L.SP + BitVec.ofNat 64 48) 64 = L.len
  pMsg : t.mem.readW (L.SP + BitVec.ofNat 64 56) 64 = L.msg
  pKey : t.mem.readW (L.SP + BitVec.ofNat 64 64) 64 = L.sk
  hdr : bytesAt t.mem L.SP 2 = [0, BitVec.ofNat 8 L.ctxLen.toNat]
  frame : Frame [L.SCR, L.STK, L.SIG] m₀ t.mem
  rc : (Thash4Fam.of L.fam).Tab (bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n) t.mem L.S
  keys : ∀ c < 4, bytesAt t.mem (at' L.S (Layout.oKeys + 32 * c)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * c)) L.n
  seedA : ∀ k < 4, bytesAt t.mem (at' L.S (Layout.laneA k)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n
  seedB : ∀ k < 4, bytesAt t.mem (at' L.S (Layout.laneB k)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n

/-- `Ctx` but for the table of `thash4`: what the prologue of a family
whose table it computes afterwards leaves. -/
structure Ctx0 (L : SL) (g : Reg → BitVec 64) (m₀ : Mem) (t : State) : Prop where
  rd : t.rd = L.rd
  wr : t.wr = L.FR :: [L.SIG, L.SCR]
  rsp : t.gpr .rsp = L.SP
  rbx : t.gpr .rbx = L.S
  cs : ∀ r ∈ calleeSaved, r ≠ .rsp → r ≠ .rbx → t.gpr r = g r
  saved : ∀ i < 5, t.mem.readW (at' L.S (oKgSave + 8 * i)) 64 = g (savedRegs.getD i .rbx)
  pScr : t.mem.readW (L.SP + BitVec.ofNat 64 8) 64 = L.S
  pRnd : t.mem.readW (L.SP + BitVec.ofNat 64 16) 64 = L.rnd
  pSig : t.mem.readW (L.SP + BitVec.ofNat 64 24) 64 = L.sig
  pCtxLen : t.mem.readW (L.SP + BitVec.ofNat 64 32) 64 = L.ctxLen
  pCtx : t.mem.readW (L.SP + BitVec.ofNat 64 40) 64 = L.ctx
  pLen : t.mem.readW (L.SP + BitVec.ofNat 64 48) 64 = L.len
  pMsg : t.mem.readW (L.SP + BitVec.ofNat 64 56) 64 = L.msg
  pKey : t.mem.readW (L.SP + BitVec.ofNat 64 64) 64 = L.sk
  hdr : bytesAt t.mem L.SP 2 = [0, BitVec.ofNat 8 L.ctxLen.toNat]
  frame : Frame [L.SCR, L.STK, L.SIG] m₀ t.mem
  keys : ∀ c < 4, bytesAt t.mem (at' L.S (Layout.oKeys + 32 * c)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * c)) L.n
  seedA : ∀ k < 4, bytesAt t.mem (at' L.S (Layout.laneA k)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n
  seedB : ∀ k < 4, bytesAt t.mem (at' L.S (Layout.laneB k)) L.n = bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n

/-- `Ctx0` and the table. -/
theorem Ctx.of0 {L : SL} {g : Reg → BitVec 64} {m₀ : Mem} {t : State} (h : Ctx0 L g m₀ t)
    (rc : (Thash4Fam.of L.fam).Tab (bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n) t.mem L.S) :
    Ctx L g m₀ t :=
  ⟨h.rd, h.wr, h.rsp, h.rbx, h.cs, h.saved, h.pScr, h.pRnd, h.pSig, h.pCtxLen, h.pCtx, h.pLen, h.pMsg, h.pKey,
    h.hdr, h.frame, rc, h.keys, h.seedA, h.seedB⟩

namespace SL.Ok

variable {L : SL}

theorem n32 (h : L.Ok) : L.n ≤ 32 := by have := h.n; omega

/-- Two parts of the stack. -/
theorem stk (h : L.Ok) {d n e k : Nat} (h₁ : d + n ≤ e ∨ e + k ≤ d) (h₂ : d + n ≤ L.st + 104)
    (h₃ : e + k ≤ L.st + 104) :
    Region.Disjoint ⟨L.B + BitVec.ofNat 64 d, n⟩ ⟨L.B + BitVec.ofNat 64 e, k⟩ :=
  Offset.disjoint L.B h₁ (by have := h.nB; omega) (by have := h.nB; omega)

theorem stk_sub (_h : L.Ok) {d n : Nat} (h₂ : d + n ≤ L.st + 80) :
    Region.Sub ⟨L.B + BitVec.ofNat 64 d, n⟩ L.STK := Offset.sub_base L.B h₂

theorem scr_sub (_h : L.Ok) {o l : Nat} (h₂ : o + l ≤ 65536) : Region.Sub ⟨at' L.S o, l⟩ L.SCR :=
  Offset.sub_base L.S h₂

theorem sp_eq (L : SL) {d : Nat} : L.SP + BitVec.ofNat 64 d = L.B + BitVec.ofNat 64 (L.st + 8 + d) := by
  rw [SL.SP, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The frame and the calls' stack, apart. -/
theorem fr_cs (h : L.Ok) {d n : Nat} (hd : d + n ≤ 72) :
    Region.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩ L.CS := by
  rw [sp_eq]
  have := h.stk (d := L.st + 8 + d) (n := n) (e := 0) (k := L.st + 8) (by omega) (by omega) (by omega)
  simpa only [BitVec.add_zero] using this

theorem fr_stk (h : L.Ok) {d n : Nat} (hd : d + n ≤ 72) :
    Region.Sub ⟨L.SP + BitVec.ofNat 64 d, n⟩ L.STK := by
  rw [sp_eq]; exact h.stk_sub (by omega)

theorem fr_scr (h : L.Ok) {d n : Nat} (hd : d + n ≤ 72) :
    Region.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩ L.SCR :=
  h.kScr.sub_left (h.fr_stk hd)

theorem fr_sig (h : L.Ok) {d n : Nat} (hd : d + n ≤ 72) :
    Region.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩ L.SIG :=
  h.kSig.sub_left (h.fr_stk hd)

theorem cs_stk (_h : L.Ok) : Region.Sub L.CS L.STK := fun a ha => Region.sub_prefix (base := L.B) (by omega) a ha

theorem cs_scr (h : L.Ok) : L.CS.Disjoint L.SCR := h.kScr.sub_left h.cs_stk
theorem cs_sig (h : L.Ok) : L.CS.Disjoint L.SIG := h.kSig.sub_left h.cs_stk

/-- The stack below `SP`, within the calls' stack. -/
theorem below_cs (L : SL) {k : Nat} (hk : k ≤ L.st + 8) (_h : L.Ok) : Region.Sub (below L.SP k) L.CS := by
  have e : L.SP - BitVec.ofNat 64 k = L.B + BitVec.ofNat 64 (L.st + 8 - k) := by
    rw [Offset.sub_ofNat_eq L.SP hk, SL.SP, BitVec.add_sub_cancel]
  show Region.Sub ⟨L.SP - BitVec.ofNat 64 k, k⟩ L.CS
  rw [e]; exact Offset.sub_base L.B (by omega)

theorem prot_scr (h : L.Ok) : ∀ q ∈ L.prot, Region.Sub q L.SCR := by
  intro q hq
  have := h.n32
  have e1 : Layout.oKeys = 3168 := rfl
  have e3 : oKgSave = 34080 := rfl
  have e4 : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have e5 : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
  simp only [SL.prot, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hq
  rcases hq with ((rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩)
  · exact h.scr_sub (by omega)
  · exact h.scr_sub (by rw [e1]; omega)
  · exact h.scr_sub (by rw [e3]; omega)
  · exact h.scr_sub (by rw [e4]; omega)
  · exact h.scr_sub (by rw [e5]; omega)

end SL.Ok

theorem free_cs {L : SL} (hL : L.Ok) {r : Region} (h : Free L r) :
    (∀ d n, d + n ≤ 72 → r.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩) ∧ ∀ q ∈ L.prot, r.Disjoint q := by
  rcases h with ⟨hs, hq⟩ | hs | hs
  · exact ⟨fun d n hd => (hL.fr_scr hd).symm.sub_left hs, hq⟩
  · exact ⟨fun d n hd => (hL.fr_cs hd).symm.sub_left hs,
      fun q hq => (hL.cs_scr.sub_left hs).sub_right (hL.prot_scr q hq)⟩
  · exact ⟨fun d n hd => (hL.fr_sig hd).symm.sub_left hs,
      fun q hq => (hL.sSig.symm.sub_left hs).sub_right (hL.prot_scr q hq)⟩

theorem free_stk {L : SL} (hL : L.Ok) {r : Region} (h : Free L r) :
    ∃ r' ∈ [L.SCR, L.STK, L.SIG], Region.Sub r r' := by
  rcases h with ⟨hs, _⟩ | hs | hs
  · exact ⟨_, List.mem_cons_self .., hs⟩
  · exact ⟨_, by simp, fun a ha => hL.cs_stk a (hs a ha)⟩
  · exact ⟨_, by simp, hs⟩

namespace Ctx

variable {L : SL} {g : Reg → BitVec 64} {m₀ : Mem} {t t' : State}

/-- A state whose memory differs from that of a `Ctx` state only in free parts. -/
theorem of_frame (hL : L.Ok) (hc : Ctx L g m₀ t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.gpr .rsp = t.gpr .rsp) (hbx : t'.gpr .rbx = t.gpr .rbx)
    (hcs : ∀ r ∈ calleeSaved, r ≠ .rsp → r ≠ .rbx → t'.gpr r = t.gpr r)
    {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hrs : ∀ r ∈ rs, Free L r) : Ctx L g m₀ t' := by
  have hn := hL.n32
  have keepF : ∀ d, d + 8 ≤ 72 →
      t'.mem.readW (L.SP + BitVec.ofNat 64 d) 64 = t.mem.readW (L.SP + BitVec.ofNat 64 d) 64 :=
    fun d hd => Thash4Avx.readW_frame hf fun r hr => ((free_cs hL (hrs r hr)).1 d 8 hd).symm
  have mem_prot : ∀ {q : Region}, q ∈ L.prot → ∀ r ∈ rs, q.Disjoint r := fun hq r hr =>
    ((free_cs hL (hrs r hr)).2 _ hq).symm
  have bq : ∀ {o l : Nat}, (⟨at' L.S o, l⟩ : Region) ∈ L.prot → l ≤ 32 →
      bytesAt t'.mem (at' L.S o) l = bytesAt t.mem (at' L.S o) l := fun {o l} hq hl =>
    bytesAt_frame hf (mem_prot hq) (by omega)
  have kq : ∀ c < 4, Region.Sub ⟨at' L.S (Layout.oKeys + 32 * c), L.n⟩ ⟨at' L.S Layout.oKeys, 128⟩ := fun c hc =>
    Offset.sub L.S (by omega) (by omega)
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.rsp, hbx.trans hc.rbx,
    fun r hr h1 h2 => (hcs r hr h1 h2).trans (hc.cs r hr h1 h2), fun i hi => ?_,
    (keepF 8 (by omega)).trans hc.pScr, (keepF 16 (by omega)).trans hc.pRnd, (keepF 24 (by omega)).trans hc.pSig,
    (keepF 32 (by omega)).trans hc.pCtxLen, (keepF 40 (by omega)).trans hc.pCtx, (keepF 48 (by omega)).trans hc.pLen,
    (keepF 56 (by omega)).trans hc.pMsg, (keepF 64 (by omega)).trans hc.pKey, ?_,
    hc.frame.trans (Frame.sub hf fun r hr => free_stk hL (hrs r hr)),
    (Thash4Fam.of L.fam).tab_words hc.rc fun r hr k hk => ?_, fun c hc' => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · rw [Thash4Avx.readW_frame hf fun r hr => (mem_prot (q := ⟨at' L.S oKgSave, 48⟩) (by simp [SL.prot]) r hr).sub_left
      (by rw [← Levels.at_add]; exact Offset.sub_base _ (by omega))]
    exact hc.saved i hi
  · have : bytesAt t'.mem L.SP 2 = bytesAt t.mem L.SP 2 :=
      bytesAt_frame hf (fun r hr => by
        have := ((free_cs hL (hrs r hr)).1 0 2 (by omega)).symm
        simpa only [BitVec.add_zero] using this) (by omega)
    rw [this]; exact hc.hdr
  · exact Thash4Avx.readW_frame hf fun r' hr' => (mem_prot (q := ⟨at' L.S 1600, 768⟩) (by simp [SL.prot]) r' hr').sub_left
      (by rw [show L.S + BitVec.ofNat 64 (1600 + 32 * r + 8 * k) = at' L.S 1600 + BitVec.ofNat 64 (32 * r + 8 * k) by
            rw [Levels.at_add, Nat.add_assoc]]
          exact Offset.sub_base _ (by omega))
  · rw [bytesAt_frame hf (fun r hr => (mem_prot (q := ⟨at' L.S Layout.oKeys, 128⟩) (by simp [SL.prot]) r hr).sub_left
      (kq c hc')) (by omega)]
    exact hc.keys c hc'
  · rw [bq (by simp only [SL.prot, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨k, hk, by simp⟩) hn]
    exact hc.seedA k hk
  · rw [bq (by simp only [SL.prot, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨k, hk, by simp⟩) hn]
    exact hc.seedB k hk

/-- Code that changes only caller-saved registers and flags. -/
theorem regs (hc : Ctx L g m₀ t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hm : t'.mem = t.mem)
    (hg : ∀ r ∈ calleeSaved, t'.gpr r = t.gpr r) : Ctx L g m₀ t' where
  rd := hrd.trans hc.rd
  wr := hwr.trans hc.wr
  rsp := (hg .rsp (by decide)).trans hc.rsp
  rbx := (hg .rbx (by decide)).trans hc.rbx
  cs z hz h1 h2 := (hg z hz).trans (hc.cs z hz h1 h2)
  saved := by rw [hm]; exact hc.saved
  pScr := by rw [hm]; exact hc.pScr
  pRnd := by rw [hm]; exact hc.pRnd
  pSig := by rw [hm]; exact hc.pSig
  pCtxLen := by rw [hm]; exact hc.pCtxLen
  pCtx := by rw [hm]; exact hc.pCtx
  pLen := by rw [hm]; exact hc.pLen
  pMsg := by rw [hm]; exact hc.pMsg
  pKey := by rw [hm]; exact hc.pKey
  hdr := by rw [hm]; exact hc.hdr
  frame := by rw [hm]; exact hc.frame
  rc := by rw [hm]; exact hc.rc
  keys := by rw [hm]; exact hc.keys
  seedA := by rw [hm]; exact hc.seedA
  seedB := by rw [hm]; exact hc.seedB

/-- A slot of the frame is readable. -/
theorem inFr (hc : Ctx L g m₀ t) {d : Nat} (h₂ : d + 8 ≤ 72) :
    InRegions (t.rd ++ t.wr) (L.SP + BitVec.ofNat 64 d) 8 :=
  ⟨L.FR, by rw [hc.rd, hc.wr]; simp, Offset.contains_base _ h₂ (by omega)⟩

/-- `scratch` is writable. -/
theorem inScr (hc : Ctx L g m₀ t) : (⟨L.S, 2 ^ 16⟩ : Region) ∈ t.wr := by
  rw [hc.wr]; simp

/-- Bytes apart from `scratch`, the stack and the signature are as on entry. -/
theorem bytesAt_eq (hc : Ctx L g m₀ t) {a : Addr} {n : Nat} (hs : L.SCR.Disjoint ⟨a, n⟩)
    (hk : L.STK.Disjoint ⟨a, n⟩) (hg : L.SIG.Disjoint ⟨a, n⟩) (hn : n ≤ 2 ^ 64) :
    bytesAt t.mem a n = bytesAt m₀ a n :=
  bytesAt_frame hc.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hs.symm, hk.symm, hg.symm]) hn

end Ctx

/-- `Ctx0` of a state whose memory differs only in free parts, or in the
table's bytes. -/
theorem Ctx0.of_frame {L : SL} {g : Reg → BitVec 64} {m₀ : Mem} {t t' : State} (hL : L.Ok) (hc : Ctx0 L g m₀ t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.gpr .rsp = t.gpr .rsp) (hbx : t'.gpr .rbx = t.gpr .rbx)
    (hcs : ∀ r ∈ calleeSaved, r ≠ .rsp → r ≠ .rbx → t'.gpr r = t.gpr r)
    {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hrs : ∀ r ∈ rs, Free L r ∨ Region.Sub r ⟨at' L.S 1600, 768⟩) : Ctx0 L g m₀ t' := by
  have hn := hL.n32
  have eK : oKgSave = 34080 := rfl
  have eY : Layout.oKeys = 3168 := rfl
  have eA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have eB : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
  -- what is kept: the frame's slots and the parts of `scratch` but the table
  have keepFr : ∀ {d n}, d + n ≤ 72 → ∀ r ∈ rs, r.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩ := fun hd r hr => by
    rcases hrs r hr with h | h
    · exact (free_cs hL h).1 _ _ hd
    · exact (hL.fr_scr hd).symm.sub_left fun a ha => hL.scr_sub (by omega) a (h a ha)
  have keepS : ∀ {o n}, (o + n ≤ 65536) → (2368 ≤ o) → (⟨at' L.S o, n⟩ : Region) ∈ L.prot →
      ∀ r ∈ rs, r.Disjoint ⟨at' L.S o, n⟩ := fun h₁ h₂ hq r hr => by
    rcases hrs r hr with h | h
    · exact (free_cs hL h).2 _ hq
    · exact (Levels.disj_scr L.S (by omega) (by omega) (by omega)).sub_left h
  have keepF : ∀ d, d + 8 ≤ 72 →
      t'.mem.readW (L.SP + BitVec.ofNat 64 d) 64 = t.mem.readW (L.SP + BitVec.ofNat 64 d) 64 :=
    fun d hd => Thash4Avx.readW_frame hf fun r hr => (keepFr (by omega) r hr).symm
  have kq : ∀ c < 4, Region.Sub ⟨at' L.S (Layout.oKeys + 32 * c), L.n⟩ ⟨at' L.S Layout.oKeys, 128⟩ := fun c hc =>
    Offset.sub L.S (by omega) (by omega)
  have inA : ∀ k < 4, (⟨at' L.S (Layout.laneA k), L.n⟩ : Region) ∈ L.prot := fun k hk => by
    simp only [SL.prot, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨k, hk, by simp⟩
  have inB : ∀ k < 4, (⟨at' L.S (Layout.laneB k), L.n⟩ : Region) ∈ L.prot := fun k hk => by
    simp only [SL.prot, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨k, hk, by simp⟩
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.rsp, hbx.trans hc.rbx,
    fun r hr h1 h2 => (hcs r hr h1 h2).trans (hc.cs r hr h1 h2), fun i hi => ?_,
    (keepF 8 (by omega)).trans hc.pScr, (keepF 16 (by omega)).trans hc.pRnd, (keepF 24 (by omega)).trans hc.pSig,
    (keepF 32 (by omega)).trans hc.pCtxLen, (keepF 40 (by omega)).trans hc.pCtx, (keepF 48 (by omega)).trans hc.pLen,
    (keepF 56 (by omega)).trans hc.pMsg, (keepF 64 (by omega)).trans hc.pKey, ?_,
    hc.frame.trans (Frame.sub hf fun r hr => ?_), fun c hc' => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Thash4Avx.readW_frame hf fun r hr => (keepS (o := oKgSave) (n := 48) (by rw [eK]; omega) (by rw [eK]; omega)
      (by simp [SL.prot]) r hr).symm.sub_left (by rw [← Levels.at_add]; exact Offset.sub_base _ (by omega))]
    exact hc.saved i hi
  · have : bytesAt t'.mem L.SP 2 = bytesAt t.mem L.SP 2 :=
      bytesAt_frame hf (fun r hr => by
        have := (keepFr (d := 0) (n := 2) (by omega) r hr).symm
        simpa only [BitVec.add_zero] using this) (by omega)
    rw [this]; exact hc.hdr
  · rcases hrs r hr with h | h
    · exact free_stk hL h
    · exact ⟨_, List.mem_cons_self .., fun a ha => hL.scr_sub (by omega) a (h a ha)⟩
  · rw [bytesAt_frame hf (fun r hr => (keepS (o := Layout.oKeys) (n := 128) (by rw [eY]; omega) (by rw [eY]; omega)
      (by simp [SL.prot]) r hr).symm.sub_left (kq c hc')) (by omega)]
    exact hc.keys c hc'
  · rw [bytesAt_frame hf (fun r hr => (keepS (by rw [eA]; omega) (by rw [eA]; omega) (inA k hk) r hr).symm) (by omega)]
    exact hc.seedA k hk
  · rw [bytesAt_frame hf (fun r hr => (keepS (by rw [eB]; omega) (by rw [eB]; omega) (inB k hk) r hr).symm) (by omega)]
    exact hc.seedB k hk

/-! ## Calls of the setup code

Their return address goes to the 8 bytes below the stack pointer
(`WP.of_straight`), which hold nothing that `Ctx` says. -/

section
variable {L : SL}

theorem SL.Ok.below8 (hL : L.Ok) : Region.Sub (below L.SP 8) L.CS := SL.Ok.below_cs L (by omega) hL

theorem SL.Ok.below8_scr (hL : L.Ok) : (below L.SP 8).Disjoint ⟨L.S, 2 ^ 16⟩ := hL.cs_scr.sub_left hL.below8

theorem clear_sp (hL : L.Ok) {t : State} (hr : t.rd = L.rd) (hw : t.wr = L.FR :: [L.SIG, L.SCR])
    (hs : t.gpr .rsp = L.SP) : Clear (hole (t.gpr .rsp)) t := fun r h => by
  have k : ∀ {x : Region}, L.STK.Disjoint x → x.Disjoint (below L.SP 8) := fun d =>
    ((d.sub_left hL.cs_stk).sub_left hL.below8).symm
  rw [hs]
  rw [hr, hw] at h
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k hL.kSk
  · exact k hL.kMsg
  · exact k hL.kCtx
  · exact k hL.kRnd
  · refine Region.Disjoint.symm (Region.Disjoint.sub_left ?_ hL.below8)
    simpa only [BitVec.add_zero] using
      hL.stk (d := 0) (n := L.st + 8) (e := L.st + 88) (k := 16) (by omega) (by omega) (by omega)
  · have := hL.fr_cs (d := 0) (n := 72) (by omega)
    simp only [BitVec.add_zero] at this
    exact this.sub_right hL.below8
  · exact k hL.kSig
  · exact k hL.kScr

/-- `WP.of_straight` in the frame. -/
theorem wp_flat (hL : L.Ok) {t : State} (hr : t.rd = L.rd) (hw : t.wr = L.FR :: [L.SIG, L.SCR])
    (hs : t.gpr .rsp = L.SP) {c : Prog isa} (hf : c.isStraight = true) (hc : c.InlineOk = true) {Q' Q : State → Prop}
    (h : WP isa (.block c.straight) t Q') (k : ∀ b hv u, Q' b → Q (b.patch (hole L.SP) hv u)) : WP isa c t Q :=
  WP.mono (WP.of_straight hf hc (clear_sp hL hr hw hs) h) fun _ ⟨b, hv, u, e, _, hb⟩ => by rw [e, hs]; exact k b hv u hb

theorem patch_frame (L : SL) (b : State) (hv : Mem) (u : Nat → BitVec 64) :
    Frame [below L.SP 8] b.mem (b.patch (hole L.SP) hv u).mem := frame_overlay _ _ _

theorem patch_scr (hL : L.Ok) {o l : Nat} (h : o + l ≤ 65536) :
    ∀ r ∈ [below L.SP 8], Region.Disjoint ⟨at' L.S o, l⟩ r := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact (hL.below8_scr.sub_right (hL.scr_sub h)).symm

theorem patch_read (hL : L.Ok) {b : State} {o : Nat} (h : o + 8 ≤ 65536) (hv : Mem) (u : Nat → BitVec 64) :
    (b.patch (hole L.SP) hv u).mem.readW (at' L.S o) 64 = b.mem.readW (at' L.S o) 64 :=
  Thash4Avx.readW_frame (patch_frame L b hv u) (patch_scr hL h)

theorem patch_bytes (hL : L.Ok) {b : State} {o l : Nat} (h : o + l ≤ 65536) (hv : Mem) (u : Nat → BitVec 64) :
    bytesAt (b.patch (hole L.SP) hv u).mem (at' L.S o) l = bytesAt b.mem (at' L.S o) l :=
  bytesAt_frame (patch_frame L b hv u) (patch_scr hL h) (by omega)

theorem patch_sig (hL : L.Ok) {b : State} {a : Addr} {l : Nat} (h : Region.Sub ⟨a, l⟩ L.SIG) (hl : l ≤ 2 ^ 64) (hv : Mem)
    (u : Nat → BitVec 64) : bytesAt (b.patch (hole L.SP) hv u).mem a l = bytesAt b.mem a l :=
  bytesAt_frame (patch_frame L b hv u) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((hL.cs_sig.sub_left hL.below8).sub_right h).symm) hl

variable {g : Reg → BitVec 64} {m₀ : Mem} {b : State}

theorem Ctx.patch (hL : L.Ok) (h : Ctx L g m₀ b) (hv : Mem) (u : Nat → BitVec 64) :
    Ctx L g m₀ (b.patch (hole L.SP) hv u) :=
  h.of_frame hL rfl rfl rfl rfl (fun _ _ _ _ => rfl) (patch_frame L b hv u) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact .inr (.inl hL.below8)

theorem Ctx0.patch (hL : L.Ok) (h : Ctx0 L g m₀ b) (hv : Mem) (u : Nat → BitVec 64) :
    Ctx0 L g m₀ (b.patch (hole L.SP) hv u) :=
  h.of_frame hL rfl rfl rfl rfl (fun _ _ _ _ => rfl) (patch_frame L b hv u) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact .inl (.inr (.inl hL.below8))

end

end VG.Proof.SlhDsa.X86_64.SignTop
