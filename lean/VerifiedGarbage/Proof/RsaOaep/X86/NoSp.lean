module

public import VerifiedGarbage.Proof.RsaOaep.X86.Base
import VerifiedGarbage.Proof.RsaOaep.X86.Certs
public import VerifiedGarbage.Proof.RsaPss.X86.Hash
public import VerifiedGarbage.Proof.RsaPss.X86.CtBase
import VerifiedGarbage.Proof.Framework.X86.CallWith

/-! ### `RsaPss.X86.NoSp`, which this module and modules that import it used -/

section

/-!
# RSASSA-PSS on x86: code that keeps `esp`

`NoSp` of the pieces both functions share whose immediates depend on the
hash function (`spOk`, from `Certs.sp`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.X86

open VG VG.Impl.RsaPss.X86 VG.Proof.RsaPkcs1Sig.X86
open VG.X86 hiding frameBytes

variable (h : PssHash)

theorem noSp_ite {c : Cond} {t e : Prog isa} (ht : NoSp t) (he : NoSp e) : NoSp (.ite c t e) := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  exacts [ht i h, he i h]

theorem noSp_append {l₁ l₂ : List Instr} (h₁ : NoSp (.block l₁ : Prog isa)) (h₂ : NoSp (.block l₂ : Prog isa)) :
    NoSp (.block (l₁ ++ l₂) : Prog isa) := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  exacts [h₁ i h, h₂ i h]

theorem noSp_seq_inv {a b : Prog isa} (h : NoSp (.seq a b)) : NoSp a ∧ NoSp b :=
  ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩

/-- The blocks whose immediates depend on the hash function, from `Certs.sp`. -/
structure SpOk (H : Impl.Pbkdf2.Md.X86.Hash) : Prop where
  lenSet : NoSp (.block (lenSet H) : Prog isa)
  padBody : NoSp (.block (padBody H) : Prog isa)
  params : NoSp (.block (params) : Prog isa)
  cpDig16 : NoSp (.block (cpDig 20 16) : Prog isa)
  cpDig4 : NoSp (.block (cpDig 10 4) : Prog isa)
  lenArgs19 : NoSp (.block (lenArgs H 19) : Prog isa)
  lenArgs8 : NoSp (.block (lenArgs H 8) : Prog isa)
  cpSalt : NoSp (.block (cpSalt) : Prog isa)
  putH : NoSp (.block (putH) : Prog isa)
  fxSalt : NoSp (.block (fxSalt) : Prog isa)
  cpDb : NoSp (.block (cpDb) : Prog isa)
  passSet : NoSp (.block (passSet) : Prog isa)
  anyLen : NoSp (.block (anyLen H) : Prog isa)
  cmpArgs : NoSp (.block (cmpArgs) : Prog isa)

/-- The blocks that read `scratch` from argument `sj`, from `SjCerts.sp`. -/
structure SjSp (H : Impl.Pbkdf2.Md.X86.Hash) (sj : Nat) : Prop where
  initArgs : NoSp (.block (initArgs sj) : Prog isa)
  scrEbx : NoSp (.block (scrEbx sj) : Prog isa)
  clrB : NoSp (.block (clrArgs sj oLen H.B) : Prog isa)
  padArgs : NoSp (.block (padArgs H sj) : Prog isa)
  blkSet : NoSp (.block (blkSet H sj) : Prog isa)
  cmpSet : NoSp (.block (cmpSet H sj) : Prog isa)
  selSet : NoSp (.block (selSet H sj) : Prog isa)
  outSet : NoSp (.block (outSet sj) : Prog isa)
  mgfArgs : NoSp (.block (mgfArgsT sj) : Prog isa)
  topSet : NoSp (.block (topSet sj) : Prog isa)
  clrY : NoSp (.block (clrArgs sj oY 2048) : Prog isa)

theorem spOk : SpOk h.H := by
  have hsp := h.certs.sp
  simp only [spBlocks, seqs] at hsp
  obtain ⟨s1, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s2, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s3, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s4, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s5, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s6, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s7, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s8, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s9, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s10, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s11, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s12, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s13, s14⟩ := noSp_seq_inv hsp
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩

theorem SjCerts.sjSp {H : Impl.Pbkdf2.Md.X86.Hash} {sj : Nat} (hk : SjCerts H sj) : SjSp H sj := by
  have hsp := hk.sp
  simp only [sjBlocks, seqs] at hsp
  obtain ⟨s1, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s2, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s3, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s4, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s5, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s6, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s7, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s8, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s9, hsp⟩ := noSp_seq_inv hsp
  obtain ⟨s10, s11⟩ := noSp_seq_inv hsp
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

end VG.Proof.RsaPss.X86

end

end

/-!
# RSAES-OAEP on x86: the calls write `esp` only through their frames

The label's hash (`hashLabelT_noSp`) and MGF1's mask (`mgfX_noSp`) with
their table's indirect calls, and the branch on the digest length
(`byLen_noSp`), when every function they may reach writes `esp` only through
its frames.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.Impl.RsaOaep.X86 VG.Proof.RsaPkcs1Sig.X86 VG.Proof.RsaPss.X86
open VG.X86 hiding frameBytes
open VG.Impl.RsaPss.X86 (seqs countLoop)

variable (h g : OHash)

/-- A block none of whose instructions writes `esp`. -/
theorem sjBlock_noSp {l : List Instr} (h : ∀ i ∈ l, Taint.clobbers i .esp = false) : NoSp (.block l : Prog isa) :=
  fun i hi => h i (by simpa [instrs] using hi)

/-- The indirect calls of `ts`'s functions write `esp` only through their
frames when each of them does. -/
theorem icalls_noSp {i : Instr} (hi : Taint.clobbers i .esp = false) :
    ∀ {ts : List (String × Prog isa)}, (∀ q ∈ ts, NoSp q.2) → NoSp (Code.icalls i ts)
  | [], _ => NoSp.of_all rfl
  | (n, b) :: ts, h => fun x hx => by
    simp only [Code.icalls, instrs, List.mem_cons, List.mem_append] at hx
    rcases hx with (rfl | hx) | hx
    · exact hi
    · exact h (n, b) (List.mem_cons_self ..) x hx
    · exact icalls_noSp hi (fun q hq => h q (List.mem_cons_of_mem _ hq)) x hx

theorem tcall_noSp {j : Nat} {ts : List (String × Prog isa)} {rs : List Reg} (h : ∀ q ∈ ts, NoSp q.2) :
    NoSp (tcall j ts rs) :=
  noSp_frame rfl rfl (noSp_seq (fun x hx => by
    simp only [instrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; rfl) (noSp_seq (fun x hx => by
    simp only [instrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; rfl) (icalls_noSp rfl h)))

/-- MGF1 through the table writes `esp` only through its calls' frames, when
each function the calls may reach does. -/
theorem mgfX_noSp {f : Fns} (hi : ∀ q ∈ f.init, NoSp q.2) (hu : ∀ q ∈ f.upd, NoSp q.2) (hf : ∀ q ∈ f.fin, NoSp q.2)
    {sj j : Nat} (hj : NoSp (.block (tabArgs j ++ Impl.RsaPss.X86.mgfInit) : Prog isa)) : NoSp (mgfXor f sj j) := by
  have i : NoSp (callInit f) := tcall_noSp hi
  have u : NoSp (callUpd f) := tcall_noSp hu
  have f' : NoSp (callFin f) := tcall_noSp hf
  simp only [mgfXor, mgfRound, seqs, countLoop]
  repeat' (first
    | with_reducible apply noSp_seq | with_reducible apply noSp_loop
    | exact i | exact u | exact f' | exact hj
    | exact NoSp.of_all (by decide +kernel)
    | exact sjBlock_noSp (by simp [initArgs, updSrcArgs, ctrSet, updCtrArgs, finArgs, xorSet,
        Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.mi, Impl.RsaPss.X86.addi,
        Impl.RsaPss.X86.addSlot, Taint.clobbers, Taint.dst]))

/-- The label's hash through its table, when each function the calls may
reach writes `esp` only through its frames. -/
theorem hashLabelT_noSp {f : Fns} (hi : ∀ q ∈ f.init, NoSp q.2) (hu : ∀ q ∈ f.upd, NoSp q.2)
    (hf : ∀ q ∈ f.fin, NoSp q.2) {sj j o : Nat} (hj : NoSp (.block (updLabArgs sj j) : Prog isa))
    (ho : NoSp (.block (finLabArgs sj j o) : Prog isa)) : NoSp (hashLabelT f sj j o) := by
  have i : NoSp (callInit f) := tcall_noSp hi
  have u : NoSp (callUpd f) := tcall_noSp hu
  have f' : NoSp (callFin f) := tcall_noSp hf
  simp only [hashLabelT, seqs]
  repeat' (first
    | with_reducible apply noSp_seq
    | exact i | exact u | exact f' | exact hj | exact ho
    | exact NoSp.of_all (by decide +kernel)
    | exact sjBlock_noSp (by simp [initArgs, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.addi,
        Taint.clobbers, Taint.dst]))

/-- The branch on the digest length, when each branch writes `esp` only
through its frames. -/
theorem byLen_noSp {b : Nat → Prog isa} : ∀ {ds : List Nat}, (∀ d ∈ ds, NoSp (b d)) → NoSp (byLen b ds)
  | [], _ => NoSp.of_all rfl
  | [d], h => h d (List.mem_singleton_self _)
  | d :: e :: ds, h => noSp_seq (fun x hx => by
      simp only [instrs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; rfl) (RsaPss.X86.noSp_ite (h d (List.mem_cons_self ..))
        (byLen_noSp fun d' hd' => h d' (List.mem_cons_of_mem _ hd')))

/-! ## `ebp`

The same functions leave `ebp` alone when every function they may reach does. -/

theorem icalls_fp {i : Instr} (hi : Taint.clobbers i .ebp = false) :
    ∀ {ts : List (String × Prog isa)}, (∀ q ∈ ts, noFp q.2 = true) → noFp (Code.icalls i ts) = true
  | [], _ => rfl
  | (n, b) :: ts, h => by
    show ((!Taint.clobbers i .ebp && noFp b) && noFp (Code.icalls i ts)) = true
    rw [hi, h (n, b) (List.mem_cons_self ..), icalls_fp hi fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl

theorem tcall_fp {j : Nat} {ts : List (String × Prog isa)} {rs : List Reg} (h : ∀ q ∈ ts, noFp q.2 = true) :
    noFp (tcall j ts rs) = true :=
  noFp_frame rfl (noFp_seq rfl (noFp_seq rfl (icalls_fp rfl h))) rfl

theorem mgfX_fp {f : Fns} (hi : ∀ q ∈ f.init, noFp q.2 = true) (hu : ∀ q ∈ f.upd, noFp q.2 = true) (hf : ∀ q ∈ f.fin, noFp q.2 = true) {sj j : Nat} : noFp (mgfXor f sj j) = true := by
  have i : noFp (callInit f) = true := tcall_fp hi
  have u : noFp (callUpd f) = true := tcall_fp hu
  have f' : noFp (callFin f) = true := tcall_fp hf
  simp only [mgfXor, mgfRound, seqs, countLoop]
  repeat' (first
    | with_reducible apply noFp_seq | with_reducible apply noFp_loop
    | exact i | exact u | exact f' | exact rfl)

theorem hashLabelT_fp {f : Fns} (hi : ∀ q ∈ f.init, noFp q.2 = true) (hu : ∀ q ∈ f.upd, noFp q.2 = true) (hf : ∀ q ∈ f.fin, noFp q.2 = true) {sj j o : Nat} : noFp (hashLabelT f sj j o) = true := by
  have i : noFp (callInit f) = true := tcall_fp hi
  have u : noFp (callUpd f) = true := tcall_fp hu
  have f' : noFp (callFin f) = true := tcall_fp hf
  simp only [hashLabelT, seqs]
  repeat' (first
    | with_reducible apply noFp_seq
    | exact i | exact u | exact f' | exact rfl)

theorem byLen_fp {b : Nat → Prog isa} :
    ∀ {ds : List Nat}, (∀ d ∈ ds, noFp (b d) = true) → noFp (byLen b ds) = true
  | [], _ => rfl
  | [d], h => h d (List.mem_singleton_self _)
  | d :: _ :: _, h => noFp_seq rfl (noFp_ite (h d (List.mem_cons_self ..))
      (byLen_fp fun d' hd' => h d' (List.mem_cons_of_mem _ hd')))

end VG.Proof.RsaOaep.X86
