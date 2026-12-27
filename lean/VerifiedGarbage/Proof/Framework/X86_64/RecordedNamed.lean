module

public import VerifiedGarbage.Proof.Framework.X86_64.Recorded
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Impl.Frame.X86_64.Named
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Frame records in the functions a function calls, by name (x86-64)

`recordNamed names d c` (`Impl/Frame/X86_64/Named.lean`) gives the functions in
`names` that `c` calls a frame record, leaves too. It is one of the forms
`Recs` proves (`Recorded.lean`), so a function's proof without the records
gives one with them (`recordedNamed`), also where it reads tables of constants
(`RecAbi.withConsts`).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64

/-- Tables of constants, which the records are apart from, change nothing. -/
theorem RecAbi.withConsts {A : Abi isa} (h : RecAbi A) (cs : List (String × List (BitVec 64))) :
    RecAbi (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact h
  · exact h
  · rename_i f hf _
    have hs := h.sym f hf
    exact { h with
      args := fun ws g hg n s α U hw hα => h.args ws g hg n s α U hw.1 hα
      room := fun ws n s hw => h.room ws n s hw.1
      wf := fun ws n N s α U hw hn hα => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        have hN := h.room _ _ _ h₁
        refine ⟨h.wf ws n N s α U h₁ hn hα, by rw [h.rd, hs]; exact h₂, ?_, ?_, by rw [hs]; exact h₅⟩
        · rw [hs]
          intro c hc i hi
          rw [← h₃ c hc i hi, h.mem, h.mem]
          obtain ⟨hb, -, hd⟩ := h₄ ⟨f s c.1, 8 * c.2.length⟩ (List.mem_map_of_mem hc)
          rw [h.reserved] at hd
          refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => hα.none_of hN
            (fun q hq => hd q (List.mem_cons_of_mem _ hq)) ?_)
          have hx : (x - (f s c.1 + BitVec.ofNat 64 (8 * i))).toNat < 8 := hx
          simp only [Region.Contains]
          bv_omega
        · rw [hs]
          intro t ht
          obtain ⟨p, q, r⟩ := h₄ t ht
          refine ⟨p, by rw [h.wr] at q ⊢; exact q, fun x hx => ?_⟩
          rw [h.reserved] at r hx
          have hx : x ∈ ⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) n := hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact r _ (List.mem_cons_self ..)
          rcases Nat.eq_zero_or_pos n with rfl | h0
          · cases hx
          rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
          exact (r _ (List.mem_cons_of_mem _ (by
            rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _))).sub_right
            (below_sub hn (Nat.lt_of_le_of_lt hN (s.gpr .rsp).isLt))
      regions := fun ws n s hw r hr => by
        obtain ⟨h₁, h₂, -, h₄, -⟩ := hw
        rcases h.regions ws n s h₁ r hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · rw [← List.take_append_drop ((A.rd s).length - _) (A.rd s)] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact .inl (List.mem_append_left _ hr)
            · rw [h₂] at hr
              have := (h₄ r hr).2.2
              rw [h.reserved] at this
              exact .inr fun q hq => this q (List.mem_cons_of_mem _ hq)
          · exact .inl (List.mem_append_right _ hr)
        · exact .inr hr
      pub := fun _ _ _ _ _ _ hp => ⟨h.pub _ _ _ _ _ _ hp.1, by rw [hs, hs]; exact hp.2⟩
      pubRefl := fun _ => ⟨h.pubRefl _, fun _ _ => rfl⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1
      rd := fun s α U => by show List.take _ _ = List.take _ _; rw [h.rd] }

/-! ## Functions with records in the functions they call, by name -/

theorem recordNamedWith_recs {f : Prog isa → Prog isa} (hf : ∀ b, Recs b (f b)) (names : List String) :
    ∀ c, Recs c (recordNamedWith f names c)
  | .block _ => .block _
  | .seq a b => .seq (recordNamedWith_recs hf names a) (recordNamedWith_recs hf names b)
  | .ite _ t e => .ite (recordNamedWith_recs hf names t) (recordNamedWith_recs hf names e)
  | .loop b _ => .loop (recordNamedWith_recs hf names b)
  | .frame _ b _ => .frame (recordNamedWith_recs hf names b)
  | .call n b => by
    simp only [recordNamedWith]
    split
    · rename_i h
      exact .callRec (Bool.and_eq_true .. ▸ h).2 (hf b)
    · exact .call (recordNamedWith_recs hf names b)
  | .icall _ n b x => by
    simp only [recordNamedWith]
    split
    · rename_i h
      exact .icallRec (Bool.and_eq_true .. ▸ h).2 (hf b) (recordNamedWith_recs hf names x)
    · exact .icall (recordNamedWith_recs hf names b) (recordNamedWith_recs hf names x)

theorem recordNamed_recs (names : List String) : ∀ (d : Nat) (c : Prog isa), Recs c (recordNamed names d c)
  | 0, c => Recs.refl c
  | d + 1, c => recordNamedWith_recs (recordNamed_recs names d) names c

theorem recordNamedWith_depth {f : Prog isa → Prog isa} {e : Nat} (hf : ∀ b, (f b).x86_64Depth ≤ b.x86_64Depth + e)
    (names : List String) : ∀ c : Prog isa, (recordNamedWith f names c).x86_64Depth ≤ c.x86_64Depth + (e + 8)
  | .block _ => Nat.zero_le _
  | .seq a b => by
    have := recordNamedWith_depth hf names a; have := recordNamedWith_depth hf names b
    simp only [recordNamedWith, Code.x86_64Depth]; omega
  | .ite _ t el => by
    have := recordNamedWith_depth hf names t; have := recordNamedWith_depth hf names el
    simp only [recordNamedWith, Code.x86_64Depth]; omega
  | .loop b _ => by
    have := recordNamedWith_depth hf names b
    simp only [recordNamedWith, Code.x86_64Depth]; omega
  | .frame _ b _ => by
    have := recordNamedWith_depth hf names b
    simp only [recordNamedWith, Code.x86_64Depth]; omega
  | .call _ b => by
    have := recordNamedWith_depth hf names b; have := hf b
    simp only [recordNamedWith, Code.x86_64Depth]
    split <;> (try simp only [depth_framedP]) <;> omega
  | .icall _ _ b x => by
    have := recordNamedWith_depth hf names b; have := recordNamedWith_depth hf names x; have := hf b
    simp only [recordNamedWith, Code.x86_64Depth]
    split <;> (try simp only [depth_framedP]) <;> omega

theorem recordNamed_depth (names : List String) : ∀ (d : Nat) (c : Prog isa),
    (recordNamed names d c).x86_64Depth ≤ c.x86_64Depth + 8 * d
  | 0, _ => Nat.le_refl _
  | d + 1, c => by
    have := recordNamedWith_depth (recordNamed_depth names d) names c
    simp only [recordNamed]; omega

/-- Code with its cleanup (`scrubKs`), verified with `stack` bytes of stack,
is verified in a frame with a record, with records in the functions in `names`
that it calls, up to `d` nested in one another (`framed (recordNamed names d
C)`), with `8 * d + 16` more. What it needs of the code is asked of the code
without its cleanup, as `Scrub.framed_scrubKs` does. -/
theorem recordedNamed {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d : Nat}
    {lm : Nat} {v : Impl.Scrub.X86_64.VecLevel} {n : Nat} {ks : List Nat} {c C : Prog isa} {names : List String}
    (hA : RecAbi A) (hF : FrameAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target C (K stack) (sig.retBits A.ptrBits))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hfp : noFp c = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hi : (UpperLock.inames c).isEmpty = true)
    (hsat : ∃ s, (K (stack + 8 * d + 16)).pre s)
    (hC : C = Impl.Scrub.X86_64.scrubKs v (sig.retBits A.ptrBits) n ks c (lm := lm) := by rfl)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 8 * d + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed (recordNamed names d C)) (K (stack + 8 * d + 16)) (sig.retBits A.ptrBits) := by
  have hs : SpSafe C := by subst hC; exact SpSafe.of_all (Scrub.scrubKs_spSafe hsp)
  obtain ⟨hdep, hin⟩ := Scrub.scrubKs_depth (v := v) (rb := sig.retBits A.ptrBits) (ks := ks) (lm := lm) hd
  rw [← hC] at hdep hin
  have hno : UpperLock.inames C = [] := by rw [hin]; exact List.isEmpty_iff.mp hi
  have hfp' : noFp C = true := by
    rw [hC]
    refine Scrub.kSeq_fp _ (Scrub.scrubWith_fp _ _ _ _ _ _ _ (fun q hq => ?_) (fun q hq => ?_) hfp)
    · unfold Impl.Scrub.X86_64.psOf at hq; split at hq <;> simp_all [Impl.Scrub.X86_64.scratchRegs]
    · unfold Impl.Scrub.X86_64.gsAll at hq; split at hq
      · exact hq
      · exact List.mem_of_mem_erase hq
  have hR := recordNamed_recs names d C
  have hd' := recordNamed_depth names d C
  obtain ⟨pre, post, wa, leak, hK, he⟩ := hl
  rw [hK] at h hsat ⊢
  have hsat' : ∃ s, (sig.contract A pre post wa (stack + 8 * d) leak).pre s := by
    obtain ⟨s, hs⟩ := hsat
    exact ⟨s, hF.preMono hk (Nat.le_add_right _ _) hs⟩
  have hr := Recs.scrubbed hR (fun e => (Exec.recs e hR hs hfp').1) h
    (by omega) (by omega) (hA.ghostOk he (Nat.le_add_right _ _) hsat')
    fun _ _ _ _ hf => absurd (hno ▸ hf) List.not_mem_nil
  exact framed_scrubbedS hF hr (fun _ _ _ _ hf => absurd (hno ▸ hR.inames ▸ hf) List.not_mem_nil) hk (hR.spSafe hs)
    (by omega)
    (Scrub.postOut_of_local_pre hF.toScrubAbi fun vs m m₁ m₂ r hl hp hb hq => he.onExit vs m m₁ m₂ r hl hb hp hq)
    hsat h64

/-- What `recordedNamed` needs of code generic over the implementations it
calls (`Scrub.Fill k n a b`): `Scrub.fill_facts`, and that it leaves `rbp`
alone, from `Scrub.stubSide` of its code with a stub. -/
theorem fill_factsFp {ks k : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat} (hf : Scrub.Fill k n a b)
    (hk : ks ≤ k) (ha : Scrub.stubSide a ks n stack [] = true) :
    b.x86_64Depth ≤ stack ∧ (UpperLock.inames b).isEmpty = true ∧ noFp b = true := by
  obtain ⟨hd, hi⟩ := Scrub.fill_facts hf ha
  simp only [Scrub.stubSide, Scrub.lvAll_eq, Bool.and_eq_true] at ha
  refine ⟨hd, hi, (Scrub.lvAll_split (k := k) ?_).2⟩
  rw [Scrub.lvAll_eq]
  exact hf.side (Scrub.side_mono hk ha.1.2)

/-- `framed (recordNamed names d c)` writes `rsp` only as its frames do. -/
theorem recordedNamed_spSafe {names : List String} {d : Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (framed (recordNamed names d c)).all (fun i => !isa.writesSp i) = true :=
  Scrub.framed_spSafe (Code.all_of_allInstrs (by
    rw [Code.allInstrs_eq, List.all_eq_true]
    exact fun i hi => by rw [(recordNamed_recs names d c).spSafe (SpSafe.of_all h) i hi]; rfl))

end VG.X86_64
