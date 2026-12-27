module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldL

/-!
# Programs of blocks, checked faster

`RunL` (`FldL.lean`) and `RunW` (`FldW.lean`) evaluated by their `Decidable` instances cost the kernel much more than
what a block does: the elements after a block are a term over those before it, which every later block evaluates again;
and most of a block's outputs are elements that it does not touch, each checked limb by limb, through all the stores.

Here the elements are evaluated after each block (`kF`), an element that stays where it is needs only that no store
reaches it (`freeSt`), and one that is copied, as a product's loads and stores do, that each limb's term is the one of
where it was (`cpAt`). `chkF` implies `chkS`, so `seqF` proves a `RunL` (`RunL.of_fast`); `FldWFast.lean` has `RunW`'s.
-/

@[expose] public section

/-! ## Any continuation -/

namespace VG.SymRun

variable {T S I : Type}

theorem Tree.get_ex : ∀ (t : Tree T) (k : Nat), ∃ v, ∀ {β : Type} (c : T → β), t.get k c = c v
  | .leaf v, _ => ⟨v, fun _ => rfl⟩
  | .node l r, k => by
    cases h : Nat.beq (Nat.mod k 2) 0 with
    | true =>
      obtain ⟨v, hv⟩ := Tree.get_ex l (Nat.div k 2)
      refine ⟨v, fun {β} c => ?_⟩
      show Bool.rec (motive := fun _ => β) (r.get (Nat.div k 2) c) (l.get (Nat.div k 2) c) (Nat.beq (Nat.mod k 2) 0) = _
      rw [h]; exact hv c
    | false =>
      obtain ⟨v, hv⟩ := Tree.get_ex r (Nat.div k 2)
      refine ⟨v, fun {β} c => ?_⟩
      show Bool.rec (motive := fun _ => β) (r.get (Nat.div k 2) c) (l.get (Nat.div k 2) c) (Nat.beq (Nat.mod k 2) 0) = _
      rw [h]; exact hv c

theorem Tree.set_ex : ∀ (t : Tree T) (k : Nat) (v : T), ∃ t', ∀ {β : Type} (c : Tree T → β), t.set k v c = c t'
  | .leaf _, _, v => ⟨.leaf v, fun _ => rfl⟩
  | .node l r, k, v => by
    cases h : Nat.beq (Nat.mod k 2) 0 with
    | true =>
      obtain ⟨l', hl⟩ := Tree.set_ex l (Nat.div k 2) v
      refine ⟨.node l' r, fun {β} c => ?_⟩
      show Bool.rec (motive := fun _ => β) (r.set (Nat.div k 2) v fun r => c (.node l r)) (l.set (Nat.div k 2) v fun l => c (.node l r))
        (Nat.beq (Nat.mod k 2) 0) = _
      rw [h]; exact hl fun l => c (.node l r)
    | false =>
      obtain ⟨r', hr⟩ := Tree.set_ex r (Nat.div k 2) v
      refine ⟨.node l r', fun {β} c => ?_⟩
      show Bool.rec (motive := fun _ => β) (r.set (Nat.div k 2) v fun r => c (.node l r)) (l.set (Nat.div k 2) v fun l => c (.node l r))
        (Nat.beq (Nat.mod k 2) 0) = _
      rw [h]; exact hr fun r => c (.node l r)

section
variable {β : Type} {seq : T → (T → Option β) → Option β} (hseq : ∀ v c, seq v c = c v) {b : β}
include hseq

theorem put_mono {o : Option T} {t : Tree T} {d : Nat} {s : S} {c c' : Tree T → S → Option β}
    (h : ∀ t s, c t s = some b → c' t s = some b) (hc : put seq o t d s c = some b) : put seq o t d s c' = some b := by
  cases o with
  | none => cases hc
  | some v =>
    obtain ⟨t', ht⟩ := Tree.set_ex t d v
    have hc := (hseq v _).symm.trans hc
    refine (hseq v _).trans ?_
    rw [ht] at hc ⊢
    exact h _ _ hc

theorem go_mono {a : Act T S} {t : Tree T} {s : S} {c c' : Tree T → S → Option β}
    (h : ∀ t s, c t s = some b → c' t s = some b) (hc : a.go seq t s c = some b) : a.go seq t s c' = some b := by
  cases a with
  | bad => cases hc
  | r0 d f => exact put_mono hseq h hc
  | r1 d n f =>
    obtain ⟨x, hx⟩ := t.get_ex n
    exact (hx _).trans (put_mono hseq h ((hx _).symm.trans hc))
  | r2 d n m f =>
    obtain ⟨x, hx⟩ := t.get_ex n
    obtain ⟨y, hy⟩ := t.get_ex m
    exact (hx _).trans ((hy _).trans (put_mono hseq h ((hy _).symm.trans ((hx _).symm.trans hc))))
  | r3 d n m l f =>
    obtain ⟨x, hx⟩ := t.get_ex n
    obtain ⟨y, hy⟩ := t.get_ex m
    obtain ⟨z, hz⟩ := t.get_ex l
    exact (hx _).trans ((hy _).trans ((hz _).trans (put_mono hseq h ((hz _).symm.trans ((hy _).symm.trans ((hx _).symm.trans hc))))))
  | s0 f =>
    replace hc : (Option.rec none (fun s => c t s) (f s) : Option β) = some b := hc
    show (Option.rec none (fun s => c' t s) (f s) : Option β) = some b
    cases h' : f s with
    | none => rw [h'] at hc; cases hc
    | some s' => rw [h'] at hc; exact h _ _ hc
  | s1 n f =>
    obtain ⟨x, hx⟩ := t.get_ex n
    refine (hx _).trans ?_
    replace hc : (Option.rec none (fun s => c t s) (f s x) : Option β) = some b := (hx _).symm.trans hc
    show (Option.rec none (fun s => c' t s) (f s x) : Option β) = some b
    cases h' : f s x with
    | none => rw [h'] at hc; cases hc
    | some s' => rw [h'] at hc; exact h _ _ hc

/-- A run gives what a weaker continuation makes of the state after it. -/
theorem run_mono {act : I → Act T S} {c c' : Tree T → S → Option β} (h : ∀ t s, c t s = some b → c' t s = some b) :
    ∀ (is : List I) {t : Tree T} {s : S}, run seq act is t s c = some b → run seq act is t s c' = some b
  | [], _, _, hc => h _ _ hc
  | i :: is, _, _, hc => go_mono hseq (a := act i) (fun _ _ => run_mono h is) hc

end

end VG.SymRun

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64

/-! ## Evaluated elements -/

/-- `k n`, with `n` evaluated. -/
noncomputable def nF {β : Type} (n : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

theorem nF_eq {β : Type} (n : Nat) (k : Nat → β) : nF n k = k n := by cases n <;> rfl

/-- `k i`, with `i` evaluated. -/
noncomputable def iF {β : Type} (i : Int) (k : Int → β) : β :=
  Int.rec (motive := fun _ => β) (fun n => nF n fun n => k (.ofNat n)) (fun n => nF n fun n => k (.negSucc n)) i

theorem iF_eq {β : Type} (i : Int) (k : Int → β) : iF i k = k i := by
  cases i with
  | ofNat n => exact nF_eq n fun n => k (.ofNat n)
  | negSucc n => exact nF_eq n fun n => k (.negSucc n)

/-- `k K`, with the elements of `K` evaluated. -/
noncomputable def kF {β : Type} (K : List EntS) : (List EntS → β) → β :=
  List.rec (motive := fun _ => (List EntS → β) → β) (fun k => k []) (fun a _ ih k =>
    EntS.rec (motive := fun _ => β) (fun b l h o => nF b fun b => nF l fun l => iF h fun h => iF o fun o =>
      ih fun K => k (⟨b, l, h, o⟩ :: K)) a) K

theorem kF_eq {β : Type} : ∀ (K : List EntS) (k : List EntS → β), kF K k = k K
  | [], _ => rfl
  | ⟨b, l, h, o⟩ :: K, k => by
    show (nF b fun b => nF l fun l => iF h fun h => iF o fun o => kF K fun K => k (⟨b, l, h, o⟩ :: K)) = _
    simp only [nF_eq, iF_eq, kF_eq K]

/-- `K.getD n .zero`. -/
noncomputable def getK (K : List EntS) : Nat → EntS :=
  List.rec (motive := fun _ => Nat → EntS) (fun _ => .zero) (fun a _ ih n => Nat.rec (motive := fun _ => EntS) a (fun m _ => ih m) n) K

theorem getK_eq : ∀ (K : List EntS) (n : Nat), getK K n = K.getD n .zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: K, n + 1 => getK_eq K n

/-! ## Copies -/

theorem bif_false {a b : Bool} (h : (bif a then false else b) = true) : a = false ∧ b = true := by
  cases a with
  | false => exact ⟨rfl, h⟩
  | true => cases h

/-- `i ≤ X`. -/
noncomputable def leX (i : Int) (X : Nat) : Bool := Int.rec (motive := fun _ => Bool) (fun n => Nat.ble n X) (fun _ => true) i

theorem leX_ok {i : Int} {X : Nat} (h : leX i X = true) : i ≤ X := by
  cases i with
  | ofNat n => exact Int.ofNat_le.2 (Nat.ble_eq.mp h)
  | negSucc n => exact Int.le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg X)

/-- Whether no store of `st` reaches the bytes from `lo` to `hi`. -/
noncomputable def freeSt (st : List (Nat × T)) (lo hi : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ ih => bif Nat.ble hi e.1 then ih else bif Nat.ble (Nat.add e.1 32) lo then ih else false) st

theorem freeSt_ok {lo hi d : Nat} (h1 : lo ≤ d) (h2 : d < hi) : ∀ {st : List (Nat × T)}, freeSt st lo hi = true → look st d = .ld .rdi d
  | [], _ => rfl
  | e :: st, h => by
    replace h : (bif Nat.ble hi e.1 then freeSt st lo hi else bif Nat.ble (Nat.add e.1 32) lo then freeSt st lo hi else false) = true := h
    have key : e.1 ≠ d ∧ freeSt st lo hi = true := by
      cases a : Nat.ble hi e.1 with
      | true => rw [a] at h; have := Nat.ble_eq.mp a; exact ⟨by omega, h⟩
      | false =>
        rw [a] at h
        obtain ⟨b, h⟩ := bif_true h
        have : e.1 + 32 ≤ lo := Nat.ble_eq.mp b
        exact ⟨by omega, h⟩
    show (bif Nat.beq e.1 d then e.2 else look st d) = _
    rw [show Nat.beq e.1 d = false from Bool.eq_false_iff.mpr fun hb => key.1 (Nat.beq_eq.mp hb)]
    exact freeSt_ok h1 h2 key.2

noncomputable def isRdi (r : Reg) : Bool :=
  Reg.rec (motive := fun _ => Bool) false false false false false false false true false false false false false false false false r

theorem isRdi_ok {r : Reg} (h : isRdi r = true) : r = .rdi := by cases r <;> first | rfl | cases h

/-- Whether `t` is what was in register `r`. -/
noncomputable def isReg (r : Nat) (t : T) : Bool :=
  T.rec (motive := fun _ => Bool) (fun r' => Nat.beq r r') (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ _ _ => false) t

theorem isReg_ok {r : Nat} {t : T} (h : isReg r t = true) : t = .reg r := by
  cases t <;> first | exact congrArg T.reg (Nat.beq_eq.mp h).symm | cases h

/-- Whether `t` is what was at offset `d` of the working space. -/
noncomputable def isLd (d : Nat) (t : T) : Bool :=
  T.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ _ => false) (fun b d' => bif Nat.beq d d' then isRdi b else false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ _ => false) t

theorem isLd_ok {d : Nat} {t : T} (h : isLd d t = true) : t = .ld .rdi d := by
  cases t <;> first
    | (obtain ⟨a, b⟩ := bif_true h; rw [isRdi_ok b, Nat.beq_eq.mp a])
    | cases h

/-- `f` of what is at offset `d` after the stores `st`, and `e` if none is there. -/
noncomputable def lookK (st : List (Nat × T)) (d : Nat) (e : Bool) (f : T → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) e (fun a _ ih => bif Nat.beq a.1 d then f a.2 else ih) st

theorem lookK_ok {d : Nat} {e : Bool} {f : T → Bool} : ∀ {st : List (Nat × T)}, lookK st d e f = true →
    f (look st d) = true ∨ look st d = .ld .rdi d ∧ e = true
  | [], h => .inr ⟨rfl, h⟩
  | a :: st, h => by
    replace h : (bif Nat.beq a.1 d then f a.2 else lookK st d e f) = true := h
    show f (bif Nat.beq a.1 d then a.2 else look st d) = true ∨ (bif Nat.beq a.1 d then a.2 else look st d) = _ ∧ _
    cases b : Nat.beq a.1 d with
    | true => rw [b] at h; exact .inl h
    | false => rw [b] at h; exact lookK_ok h

/-- The offset of place `p`, from `32`. -/
noncomputable def offs (al p : Nat) : Nat := Nat.add al (Nat.mul 32 (Nat.sub p 32))

theorem offs_eq (al p : Nat) : offs al p = al + 32 * (p - 32) := rfl

/-- Whether place `p` holds what place `q` held. -/
noncomputable def cpAt (P : Par) (t : SymRun.Tree T) (st : List (Nat × T)) (p q : Nat) : Bool :=
  bif Nat.blt p 32 then (bif Nat.blt q 32 then t.get p (isReg q) else t.get p (isLd (offs P.al q)))
  else (bif Nat.blt q 32 then lookK st (offs P.al p) false (isReg q) else lookK st (offs P.al p) (Nat.beq p q) (isLd (offs P.al q)))

theorem linT_reg (al k : Nat) {q : Nat} (hq : Nat.blt q 32 = true) : linT al (.reg q) k = some [(kP q k, 1)] := by
  show (bif Nat.blt q 32 then some [(kP q k, 1)] else none) = _
  rw [hq]; rfl

theorem linT_ld {al : Nat} (hal : al < 32) (k : Nat) {q : Nat} (hq : Nat.blt q 32 = false) :
    linT al (.ld .rdi (offs al q)) k = some [(kP q k, 1)] := by
  have hq : 32 ≤ q := Nat.not_lt.1 fun h => by rw [Nat.blt_eq.mpr h] at hq; cases hq
  show (if Reg.rdi = Reg.rdi ∧ offs al q % 32 = al then some [(kP (Nat.add 32 (Nat.div (offs al q) 32)) k, 1)] else none) = _
  rw [offs_eq, ite_eq_left ⟨rfl, by omega⟩, show Nat.add 32 (Nat.div (al + 32 * (q - 32)) 32) = q by
    show 32 + (al + 32 * (q - 32)) / 32 = q; omega]

/-- The form of a lane of place `p`, as `limbOk` finds it. -/
noncomputable def formAt (P : Par) (t : SymRun.Tree T) (st : List (Nat × T)) (p k : Nat) : Option LF :=
  bif Nat.blt p 32 then t.get p (fun v => linT P.al v k)
  else bif Nat.ble (Nat.add (Nat.add P.al (Nat.mul 32 (Nat.sub p 32))) 32) P.win then
    linT P.al (look st (Nat.add P.al (Nat.mul 32 (Nat.sub p 32)))) k else none

theorem cpAt_ok {P : Par} (hal : P.al < 32) {t : SymRun.Tree T} {st : List (Nat × T)} {p q : Nat} (h : cpAt P t st p q = true)
    (hw : 32 ≤ p → offs P.al p + 32 ≤ P.win) (k : Nat) : formAt P t st p k = some [(kP q k, 1)] := by
  unfold cpAt at h
  unfold formAt
  cases hp : Nat.blt p 32 with
  | true =>
    rw [hp] at h
    obtain ⟨v, hv⟩ := t.get_ex p
    show t.get p _ = _
    rw [hv]
    replace h : (bif Nat.blt q 32 then t.get p (isReg q) else t.get p (isLd (offs P.al q))) = true := h
    cases hq : Nat.blt q 32 with
    | true => rw [hq] at h; rw [isReg_ok ((hv _).symm.trans h)]; exact linT_reg _ _ hq
    | false => rw [hq] at h; rw [isLd_ok ((hv _).symm.trans h)]; exact linT_ld hal _ hq
  | false =>
    rw [hp] at h
    have h32 : 32 ≤ p := Nat.not_lt.1 fun h => by rw [Nat.blt_eq.mpr h] at hp; cases hp
    show (bif Nat.ble (offs P.al p + 32) P.win then linT P.al (look st (offs P.al p)) k else none) = _
    rw [Nat.ble_eq.mpr (hw h32)]
    replace h : (bif Nat.blt q 32 then lookK st (offs P.al p) false (isReg q) else
      lookK st (offs P.al p) (Nat.beq p q) (isLd (offs P.al q))) = true := h
    show linT P.al _ k = _
    cases hq : Nat.blt q 32 with
    | true =>
      rw [hq] at h
      rcases lookK_ok h with h | ⟨_, h⟩
      · rw [isReg_ok h]; exact linT_reg _ _ hq
      · cases h
    | false =>
      rw [hq] at h
      rcases lookK_ok h with h | ⟨h, e⟩
      · rw [isLd_ok h]; exact linT_ld hal _ hq
      · rw [h, Nat.beq_eq.mp e]; exact linT_ld hal _ hq

theorem add_one1 (a c : Nat) : LF.add [(a, 1)] [(a, c)] = [(a, Nat.add 1 c)] := by
  show (bif Nat.blt a a then _ else bif Nat.beq a a then _ else _) = _
  rw [show Nat.blt a a = false from Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl _ (Nat.blt_eq.mp h), show Nat.beq a a = true from Nat.beq_eq.mpr rfl]
  rfl

theorem allM_one {M a c : Nat} (h : Nat.mod c M = 0) : allM M [(a, c)] = true := by
  show (bif Nat.beq (Nat.mod c M) 0 then true else false) = true
  rw [h]; rfl

theorem one_neg : Nat.mod (Nat.add 1 (Nat.mul (2 ^ 64 - 1) 1)) (2 ^ 64) = 0 := by decide

theorem negL_one (K : List EntS) (i j c : Nat) :
    negL (entsS K) j [⟨i, c, false⟩] = [(kP (Nat.add (K.getD i .zero).b j) (K.getD i .zero).k, Nat.mul (2 ^ 64 - 1) c)] := by
  show Ent.rec (motive := fun _ => LF) (fun b k _ => LF.add [(kP (Nat.add b j) k, Nat.mul (2 ^ 64 - 1) c)] []) ((entsS K).getD i .zero) = _
  rw [entsS_getD]; rfl

/-- A limb copied is right. -/
theorem limbOk_cp {P : Par} {K : List EntS} {t : SymRun.Tree T} {st : List (Nat × T)} {b k i j c : Nat}
    (hc : Nat.mod (Nat.add 1 (Nat.mul (2 ^ 64 - 1) c)) (2 ^ 64) = 0)
    (h : formAt P t st (Nat.add b j) k = some [(kP (Nat.add (K.getD i .zero).b j) (K.getD i .zero).k, 1)]) :
    limbOk P (entsS K) t st ⟨b, k, [⟨i, c, false⟩]⟩ j = true := by
  show Option.rec (motive := fun _ => Bool) false (fun f => allM (2 ^ 64) (LF.add f (negL (entsS K) j [⟨i, c, false⟩])))
    (formAt P t st (Nat.add b j) k) = true
  rw [h, negL_one]
  show allM (2 ^ 64) (LF.add _ _) = true
  rw [add_one1]
  exact allM_one hc

theorem allLt_of {f : Nat → Bool} : ∀ {n : Nat}, (∀ j < n, f j = true) → allLt f n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (bif f n then allLt f n else false) = true
    rw [h n (Nat.lt_succ_self n)]; exact allLt_of fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- Whether `o` is a copy of an element, its limbs where they were and not stored to, or each found where it is copied to;
with its bounds. -/
noncomputable def cpy (P : Par) (n X : Nat) (K : List EntS) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) : Bool :=
  Out.rec (motive := fun _ => Bool) (fun b k l => List.rec (motive := fun _ => Bool) false (fun tm l' _ =>
    List.rec (motive := fun _ => Bool) (Tm.rec (motive := fun _ => Bool) (fun i c s =>
      bif s then false else bif Nat.beq c 1 then
        EntS.rec (motive := fun _ => Bool) (fun b' k' hi lo =>
          bif Nat.beq k k' then bif Nat.blt i K.length then bif leX hi X then bif leX lo X then bif Nat.blt k' 4 then
            bif (bif Nat.ble 32 (Nat.add b n) then Nat.ble (offs P.al (Nat.add b n)) P.win else true) then
              bif (bif Nat.beq b b' then bif Nat.ble 32 b then freeSt st (offs P.al b) (offs P.al (Nat.add b n)) else false else false) then true
              else allLt (fun j => cpAt P t st (Nat.add b j) (Nat.add b' j)) n
            else false else false else false else false else false else false) (getK K i)
      else false) tm) (fun _ _ _ => false) l') l) o

/-- What `chkS` checks of an output. -/
def OutOk (P : Par) (n X : Nat) (K : List EntS) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) : Prop :=
  Nat.blt o.k 4 = true ∧ evHS K o.l ≤ X ∧ evLS K o.l ≤ X ∧ inK (entsS K) o.l = true ∧ allLt (limbOk P (entsS K) t st o) n = true

theorem cpy_ok {P : Par} (hal : P.al < 32) {n X : Nat} {K : List EntS} {t : SymRun.Tree T} {st : List (Nat × T)} {o : Out}
    (h : cpy P n X K t st o = true) : OutOk P n X K t st o := by
  obtain ⟨b, k, l⟩ := o
  revert h
  match l with
  | [] => exact fun h => nomatch h
  | _ :: _ :: _ => exact fun h => nomatch h
  | [⟨i, c, true⟩] => exact fun h => nomatch h
  | [⟨i, c, false⟩] =>
    intro h₀
    obtain ⟨hc, h⟩ := bif_true (show (bif Nat.beq c 1 then _ else false) = true from h₀)
    clear h₀
    obtain rfl := Nat.beq_eq.mp hc
    rw [getK_eq] at h
    generalize ha : K.getD i .zero = a at h
    obtain ⟨b', k', hi, lo⟩ := a
    obtain ⟨e1, h⟩ := bif_true (show (bif Nat.beq k k' then _ else false) = true from h)
    obtain rfl := Nat.beq_eq.mp e1
    obtain ⟨hl, h⟩ := bif_true h
    obtain ⟨hh, h⟩ := bif_true h
    obtain ⟨hlo, h⟩ := bif_true h
    obtain ⟨h4, h⟩ := bif_true h
    obtain ⟨hw, h⟩ := bif_true h
    have hw' : ∀ j < n, 32 ≤ b + j → offs P.al (b + j) + 32 ≤ P.win := by
      intro j hj hb
      rw [show Nat.ble 32 (Nat.add b n) = true from Nat.ble_eq.mpr (show 32 ≤ b + n by omega)] at hw
      have : offs P.al (b + n) ≤ P.win := Nat.ble_eq.mp hw
      rw [offs_eq] at this ⊢; omega
    refine ⟨h4, ?_, ?_, ?_, allLt_of fun j hj => limbOk_cp one_neg ?_⟩
    · simp only [evHS, ha, Bool.cond_false]; have := leX_ok hh; omega
    · simp only [evLS, ha, Bool.cond_false]; have := leX_ok hlo; omega
    · show (bif Nat.blt i (entsS K).length then (bif Nat.blt ((entsS K).getD i .zero).k 4 then true else false) else false) = true
      rw [entsS_length, hl, entsS_getD, ha]
      show (bif Nat.blt k 4 then true else false) = true
      rw [h4]; rfl
    rw [ha]
    cases hs : (bif Nat.beq b b' then bif Nat.ble 32 b then freeSt st (offs P.al b) (offs P.al (Nat.add b n)) else false else false) with
    | true =>
      obtain ⟨e, hs₁⟩ := bif_true hs
      obtain ⟨h32, hs₂⟩ := bif_true hs₁
      clear hs hs₁
      obtain rfl := Nat.beq_eq.mp e
      have h32 : 32 ≤ b := Nat.ble_eq.mp h32
      have hp : Nat.blt (Nat.add b j) 32 = false := Bool.eq_false_iff.mpr fun hb => by
        have : b + j < 32 := Nat.blt_eq.mp hb; omega
      unfold formAt
      rw [hp]
      show (bif Nat.ble (offs P.al (b + j) + 32) P.win then linT P.al (look st (offs P.al (b + j))) k else none) = _
      rw [Nat.ble_eq.mpr (hw' j hj (by omega)),
        freeSt_ok (by simp only [offs_eq]; omega) (by simp only [offs_eq]; show _ < P.al + 32 * (b + n - 32); omega) hs₂]
      exact linT_ld hal _ hp
    | false =>
      rw [hs] at h
      exact cpAt_ok hal (allLt_ok h j hj) (hw' j hj) k

/-! ## A block -/

/-- `look`. -/
noncomputable def lookF (st : List (Nat × T)) (d : Nat) : T :=
  List.rec (motive := fun _ => T) (.ld .rdi d) (fun e _ ih => bif Nat.beq e.1 d then e.2 else ih) st

theorem lookF_eq (d : Nat) : ∀ st : List (Nat × T), lookF st d = look st d
  | [] => rfl
  | e :: st => congrArg (fun t => bif Nat.beq e.1 d then e.2 else t) (lookF_eq d st)

/-- `pick4`. -/
noncomputable def pickF {α : Type} (a b c d : α) (k : Nat) : α :=
  Nat.rec (motive := fun _ => α) a (fun k _ => Nat.rec (motive := fun _ => α) b (fun k _ => Nat.rec (motive := fun _ => α) c (fun _ _ => d) k) k) k

theorem pickF_eq {α : Type} (a b c d : α) : ∀ k, pickF a b c d k = pick4 a b c d k
  | 0 | 1 | 2 | _ + 3 => rfl

theorem lf2_congr {a a' b b' : Option LF} (f : LF → LF → LF) (ha : a = a') (hb : b = b') : lf2 a b f = lf2 a' b' f := by
  rw [ha, hb]

/-- `linT`. -/
noncomputable def linF1 (al : Nat) (t : T) : Nat → Option LF :=
  T.rec (motive := fun _ => Nat → Option LF) (fun r k => bif Nat.blt r 32 then some [(kP r k, 1)] else none) (fun a b c d k => some [(0, pickF a b c d k)])
    (fun b d k => bif isRdi b then bif Nat.beq (Nat.mod d 32) al then some [(kP (Nat.add 32 (Nat.div d 32)) k, 1)] else none else none)
    (fun _ _ a b k => lf2 (a k) (b k) LF.add)
    (fun _ _ a b k => lf2 (a k) (b k) fun x y => LF.add x (LF.smul (2 ^ 64 - 1) y))
    (fun _ n a k => lf1 (a k) (LF.smul (Nat.pow 2 n))) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ j0 j1 j2 j3 a k => bif Nat.beq (pickF j0 j1 j2 j3 k) 0 then some [] else bif Nat.beq (pickF j0 j1 j2 j3 k) 64 then a k else none)
    (fun _ _ m a b k => bif Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 k)) 2) 1 then b k else a k) (fun _ o a k => a (VG.Proof.Poly1305.X86_64.Avx2.sel4 o k))
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none) t

theorem linF1_eq (al : Nat) (t : T) : ∀ k, linF1 al t k = linT al t k := by
  induction t with
  | lit a b c d => exact fun k => congrArg (fun x => some [(0, x)]) (pickF_eq a b c d k)
  | ld b d =>
    intro k
    show (bif isRdi b then bif Nat.beq (Nat.mod d 32) al then _ else none else none) = if b = .rdi ∧ d % 32 = al then _ else none
    by_cases hb : b = .rdi
    · subst hb
      by_cases hd : d % 32 = al
      · rw [ite_eq_left ⟨rfl, hd⟩, show Nat.beq (Nat.mod d 32) al = true from Nat.beq_eq.mpr hd]; rfl
      · rw [ite_eq_right fun h => hd h.2, show Nat.beq (Nat.mod d 32) al = false from Bool.eq_false_iff.mpr fun h => hd (Nat.beq_eq.mp h)]; rfl
    · rw [ite_eq_right fun h => hb h.1, show isRdi b = false from Bool.eq_false_iff.mpr fun h => hb (isRdi_ok h)]; rfl
  | add a b ha hb => exact fun k => lf2_congr _ (ha k) (hb k)
  | sub a b ha hb => exact fun k => lf2_congr _ (ha k) (hb k)
  | shl a n ha => exact fun k => congrArg (lf1 · _) (ha k)
  | mask a j0 j1 j2 j3 ha =>
    intro k
    show (bif Nat.beq (pickF j0 j1 j2 j3 k) 0 then some [] else bif Nat.beq (pickF j0 j1 j2 j3 k) 64 then linF1 al a k else none) =
      if pick4 j0 j1 j2 j3 k = 0 then some [] else if pick4 j0 j1 j2 j3 k = 64 then linT al a k else none
    rw [pickF_eq, ha k]
    generalize pick4 j0 j1 j2 j3 k = j
    by_cases h0 : j = 0
    · rw [ite_eq_left h0, Nat.beq_eq.mpr h0]; rfl
    · rw [ite_eq_right h0, show Nat.beq j 0 = false from Bool.eq_false_iff.mpr fun h => h0 (Nat.beq_eq.mp h)]
      by_cases h1 : j = 64
      · rw [ite_eq_left h1, Nat.beq_eq.mpr h1]; rfl
      · rw [ite_eq_right h1, show Nat.beq j 64 = false from Bool.eq_false_iff.mpr fun h => h1 (Nat.beq_eq.mp h)]; rfl
  | blend a b m ha hb =>
    intro k
    show (bif Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 k)) 2) 1 then linF1 al b k else linF1 al a k) =
      Bool.rec (linT al a k) (linT al b k) (m.testBit k)
    rw [ha k, hb k, Nat.testBit_eq_decide_div_mod_eq]
    show (bif Nat.beq (m / 2 ^ k % 2) 1 then _ else _) = _
    by_cases h : m / 2 ^ k % 2 = 1
    · rw [Nat.beq_eq.mpr h, decide_eq_true h]; rfl
    · rw [show Nat.beq (m / 2 ^ k % 2) 1 = false from Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h'), decide_eq_false h]; rfl
  | perm a o ha => exact fun k => ha (VG.Proof.Poly1305.X86_64.Avx2.sel4 o k)
  | _ => exact fun _ => rfl

/-- `negL`. -/
noncomputable def negF (K : List EntS) (j : Nat) (l : List Tm) : LF :=
  List.rec (motive := fun _ => LF) [] (fun t _ ih => EntS.rec (motive := fun _ => LF)
    (fun b k _ _ => LF.add [(kP (Nat.add b j) k, bif t.s then t.c else Nat.mul (2 ^ 64 - 1) t.c)] ih) (getK K t.i)) l

theorem negF_eq (K : List EntS) (j : Nat) : ∀ l : List Tm, negF K j l = negL (entsS K) j l
  | [] => rfl
  | t :: l => by
    show EntS.rec (motive := fun _ => LF) (fun b k _ _ => LF.add [(kP (Nat.add b j) k, bif t.s then t.c else Nat.mul (2 ^ 64 - 1) t.c)] (negF K j l)) (getK K t.i) =
      Ent.rec (motive := fun _ => LF) (fun b k _ => LF.add [(kP (Nat.add b j) k, bif t.s then t.c else Nat.mul (2 ^ 64 - 1) t.c)] (negL (entsS K) j l)) ((entsS K).getD t.i .zero)
    rw [getK_eq, entsS_getD, negF_eq K j l]; rfl

/-- `inK`. -/
noncomputable def inKF (K : List EntS) (l : List Tm) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => bif Nat.blt t.i K.length then (bif Nat.blt (getK K t.i).k 4 then ih else false) else false) l

theorem inKF_eq (K : List EntS) : ∀ l : List Tm, inKF K l = inK (entsS K) l
  | [] => rfl
  | t :: l => by
    show (bif Nat.blt t.i K.length then (bif Nat.blt (getK K t.i).k 4 then inKF K l else false) else false) =
      bif Nat.blt t.i (entsS K).length then (bif Nat.blt ((entsS K).getD t.i .zero).k 4 then inK (entsS K) l else false) else false
    rw [getK_eq, entsS_getD, entsS_length, inKF_eq K l]; rfl

/-- `limbOk`. -/
noncomputable def limbF (P : Par) (K : List EntS) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) (j : Nat) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun f => allM (2 ^ 64) (LF.add f (negF K j o.l)))
    (bif Nat.blt (Nat.add o.b j) 32 then t.get (Nat.add o.b j) (fun v => linF1 P.al v o.k)
      else bif Nat.ble (Nat.add (offs P.al (Nat.add o.b j)) 32) P.win then linF1 P.al (lookF st (offs P.al (Nat.add o.b j))) o.k else none)

theorem limbF_eq (P : Par) (K : List EntS) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) (j : Nat) :
    limbF P K t st o j = limbOk P (entsS K) t st o j := by
  unfold limbF limbOk
  rw [negF_eq, linF1_eq, lookF_eq, funext fun v => linF1_eq P.al v o.k]; rfl

/-- `chkS`, with copies by `cpy`. -/
noncomputable def chkF (P : Par) (n X : Nat) (K : List EntS) (outs : List Out) (t : SymRun.Tree T) (st : List (Nat × T)) : Option Unit :=
  bif List.rec (motive := fun _ => Bool) true (fun o _ ih => bif cpy P n X K t st o then ih else
    bif Nat.blt o.k 4 then (bif leX (evHS K o.l) X then (bif leX (evLS K o.l) X then
      (bif inKF K o.l then (bif allLt (limbF P K t st o) n then ih else false) else false) else false) else false) else false) outs
  then some () else none

theorem chkF_ok {P : Par} (hal : P.al < 32) {n X : Nat} {K : List EntS} {outs : List Out} (t : SymRun.Tree T) (st : List (Nat × T))
    (h : chkF P n X K outs t st = some ()) : chkS P n X K outs t st = some () := by
  unfold chkF at h
  unfold chkS
  refine congrArg (fun b : Bool => bif b then some () else none) (?_ : _ = true)
  replace h : (List.rec (motive := fun _ => Bool) true (fun o _ ih => bif cpy P n X K t st o then ih else
      bif Nat.blt o.k 4 then (bif leX (evHS K o.l) X then (bif leX (evLS K o.l) X then
        (bif inKF K o.l then (bif allLt (limbF P K t st o) n then ih else false) else false) else false) else false) else false)
      outs : Bool) = true := by
    revert h
    generalize (List.rec _ _ outs : Bool) = b
    cases b <;> intro h
    · cases h
    · rfl
  induction outs with
  | nil => rfl
  | cons o outs ih =>
    have key : ∀ {r r' : Bool}, (r = true → r' = true) → (bif cpy P n X K t st o then r else
        bif Nat.blt o.k 4 then (bif leX (evHS K o.l) X then (bif leX (evLS K o.l) X then
        (bif inKF K o.l then (bif allLt (limbF P K t st o) n then r else false) else false) else false) else false) else false) = true →
        (bif Nat.blt o.k 4 then (bif decide (evHS K o.l ≤ X) then (bif decide (evLS K o.l ≤ X) then
        (bif inK (entsS K) o.l then (bif allLt (limbOk P (entsS K) t st o) n then r' else false) else false) else false) else false) else false) = true := by
      intro r r' hr h
      have : OutOk P n X K t st o ∧ r = true := by
        cases hc : cpy P n X K t st o with
        | true => rw [hc] at h; exact ⟨cpy_ok hal hc, h⟩
        | false =>
          rw [hc] at h
          obtain ⟨a1, h⟩ := bif_true h
          obtain ⟨a2, h⟩ := bif_true h
          obtain ⟨a3, h⟩ := bif_true h
          obtain ⟨a4, h⟩ := bif_true h
          obtain ⟨a5, h⟩ := bif_true h
          exact ⟨⟨a1, leX_ok a2, leX_ok a3, (inKF_eq K _).symm.trans a4, (congrArg (allLt · n) (funext (limbF_eq P K t st o))).symm.trans a5⟩, h⟩
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, h⟩ := this
      rw [a1, decide_eq_true a2, decide_eq_true a3, a4, a5, hr h]; rfl
    exact key ih h

noncomputable def okU (o : Option Unit) : Bool := Option.rec (motive := fun _ => Bool) false (fun _ => true) o

theorem okU_ok {o : Option Unit} (h : okU o = true) : o = some () := by
  cases o with
  | none => cases h
  | some _ => rfl

/-- `linChkS`, fast. -/
noncomputable def linF (P : Par) (n X : Nat) (K : List EntS) (outs : List Out) (is : List Instr) : Bool :=
  okU (VSym.runK P is (chkF P n X K outs))

/-- `linChkSK`, fast. -/
noncomputable def linFK (P : Par) (km : List (KReg × Nat)) (n X : Nat) (K : List EntS) (outs : List Out) (is : List Instr) : Bool :=
  okU (VSym.runKK P km is (chkF P n X K outs))

theorem linF_ok {P : Par} (hal : P.al < 32) {n X : Nat} {K : List EntS} {outs : List Out} {is : List Instr} (h : linF P n X K outs is = true) :
    linChkS P n X K outs is = some () :=
  SymRun.run_mono T.seq_eq (chkF_ok hal) is (okU_ok h)

theorem linFK_ok {P : Par} (hal : P.al < 32) {km : List (KReg × Nat)} {n X : Nat} {K : List EntS} {outs : List Out} {is : List Instr}
    (h : linFK P km n X K outs is = true) : linChkSK P km n X K outs is = some () :=
  SymRun.run_mono T.seq_eq (chkF_ok hal) is (okU_ok h)

/-! ## A product's arguments -/

/-- Whether the bytes from `lo` to `hi` are apart from the parts `zs`. -/
noncomputable def freeZ (zs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun z _ ih => bif Nat.ble hi z.1 then ih else bif Nat.ble (Nat.add z.1 z.2) lo then ih else false) zs

theorem freeZ_ok {lo hi : Nat} : ∀ {zs : List (Nat × Nat)}, freeZ zs lo hi = true → ∀ z ∈ zs, hi ≤ z.1 ∨ z.1 + z.2 ≤ lo
  | [], _, _, h => absurd h List.not_mem_nil
  | z :: zs, h, y, hy => by
    replace h : (bif Nat.ble hi z.1 then freeZ zs lo hi else bif Nat.ble (Nat.add z.1 z.2) lo then freeZ zs lo hi else false) = true := h
    have key : (hi ≤ z.1 ∨ z.1 + z.2 ≤ lo) ∧ freeZ zs lo hi = true := by
      cases c : Nat.ble hi z.1 with
      | true => rw [c] at h; exact ⟨.inl (Nat.ble_eq.mp c), h⟩
      | false => rw [c] at h; exact ⟨.inr (Nat.ble_eq.mp (bif_true h).1), (bif_true h).2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact key.1
    · exact freeZ_ok key.2 y hy

/-- `Slot`. -/
noncomputable def slotF (al n : Nat) (zs : List (Nat × Nat)) (a : EntS) : Bool :=
  EntS.rec (motive := fun _ => Bool) (fun b k _ _ => bif Nat.ble 32 b then bif Nat.blt k 4 then
    nF (offs al b) fun lo => nF (offs al (Nat.add b n)) fun hi => bif Nat.ble hi 1048576 then freeZ zs lo hi else false else false else false) a

theorem slotF_ok {al n : Nat} {zs : List (Nat × Nat)} {a : EntS} (h₀ : slotF al n zs a = true) : Slot al n zs a.ent := by
  obtain ⟨b, k, hi, lo⟩ := a
  obtain ⟨h1, h⟩ := bif_true (show (bif Nat.ble 32 b then _ else false) = true from h₀)
  clear h₀
  obtain ⟨h2, h⟩ := bif_true h
  rw [nF_eq, nF_eq] at h
  obtain ⟨h3, h⟩ := bif_true h
  exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h3, freeZ_ok h, Nat.blt_eq.mp h2⟩

noncomputable def allK (f : EntS → Bool) (K : List EntS) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => bif f a then ih else false) K

theorem allK_ok {f : EntS → Bool} : ∀ {K : List EntS}, allK f K = true → ∀ a ∈ K, f a = true
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: K, h, x, hx => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif f a then allK f K else false) = true from h)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact allK_ok h2 x hx

/-- Whether the first `c` elements of `K` are at places 0 and `yb`, in order, `f i` holds of the bounds of each, and the others are in slots. -/
noncomputable def argsF (al n yb : Nat) (f : Nat → Int → Int → Bool) (zs : List (Nat × Nat)) (c : Nat) (K : List EntS) : Bool :=
  bif Nat.ble c K.length then
    bif allLt (fun i => EntS.rec (motive := fun _ => Bool) (fun b k hi lo => bif Nat.beq k (Nat.mod i 4) then
      bif Nat.beq b (bif Nat.blt i 4 then 0 else yb) then f i hi lo else false else false) (getK K i)) c then
      allK (slotF al n zs) (K.drop c) else false else false

theorem argsF_ok {al n yb : Nat} {f : Nat → Int → Int → Bool} {zs : List (Nat × Nat)} {c : Nat} {K : List EntS} (h : argsF al n yb f zs c K = true) :
    c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧
      f i (K.getD i .zero).hi (K.getD i .zero).lo = true) ∧ ∀ a ∈ K.drop c, Slot al n zs a.ent := by
  obtain ⟨h1, h⟩ := bif_true h
  obtain ⟨h2, h3⟩ := bif_true h
  refine ⟨Nat.ble_eq.mp h1, fun i hi => ?_, fun a ha => slotF_ok (allK_ok h3 a ha)⟩
  have h := allLt_ok h2 i hi
  rw [getK_eq] at h
  generalize K.getD i .zero = a at h ⊢
  obtain ⟨b, k, hh, lo⟩ := a
  obtain ⟨e1, h⟩ := bif_true (show (bif Nat.beq k (Nat.mod i 4) then _ else false) = true from h)
  obtain ⟨e2, h⟩ := bif_true h
  refine ⟨(Nat.beq_eq.mp e2).trans ?_, Nat.beq_eq.mp e1, h⟩
  by_cases h4 : i < 4
  · rw [Nat.blt_eq.mpr h4, ite_eq_left h4]; rfl
  · rw [show Nat.blt i 4 = false from Bool.eq_false_iff.mpr fun h => h4 (Nat.blt_eq.mp h), ite_eq_right h4]; rfl

/-! ## Programs -/

/-- A block of `BlkL`: `nx` of the elements after it, if it is right. -/
noncomputable def stepF (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (nx : List EntS → Bool)
    (b : BlkL) : Bool :=
  BlkL.rec (motive := fun _ => Bool)
    (fun o m6 m7 is => bif linFK P (kmL m6 m7) n X K o is then kF (outKS K o) nx else false)
    (fun o m6 m7 body => bif body.all (safeI .r11) then bif linFK P (kmL m6 m7) n X K o (unroll body) then kF (outKS K o) nx else false else false)
    (fun s a b o => bif (bif Nat.beq a 0 then true else linF P n X K (ldOuts (cOf s) K) (ldR s a b)) then
      kF (prodK1 s a K) fun K1 =>
        bif argsF P.al n 8 (fun _ hi lo => bif decide (hi ≤ if s then Ys else Y) then decide (lo ≤ Yl) else false) zs (cOf s) K1 then
          kF (one4S ++ K1.drop (cOf s)) fun K2 =>
            bif Nat.beq o 0 then nx K2 else
              bif linF P n X K2 (stOuts (o / 32 + 32) K2) (LanesK.stR.map (rbI (o : Int))) then kF (outKS K2 (stOuts (o / 32 + 32) K2)) nx else false
        else false else false) b

/-- Whether the blocks can run from `K`, and give `K'`. -/
noncomputable def seqF (P : Par) (n : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K' : List EntS) (l : List BlkL) :
    List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) (fun K => decide (LeKS K K')) (fun b _ ih K => stepF P n Ys Y Yl X zs K ih b) l

theorem stepF_ok {P : Par} (hal : P.al < 32) {n : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS}
    {nx : List EntS → Bool} : ∀ {b : BlkL}, stepF P n Ys Y Yl X zs K nx b = true → b.Ok P n Ys Y Yl X zs K ∧ nx (b.ents K) = true
  | .lin o m6 m7 is, h => by
    obtain ⟨h1, h⟩ := bif_true (show (bif linFK P (kmL m6 m7) n X K o is then kF (outKS K o) nx else false) = true from h)
    exact ⟨linFK_ok hal h1, (kF_eq _ _).symm.trans h⟩
  | .loop o m6 m7 body, h => by
    obtain ⟨h0, h⟩ := bif_true (show (bif body.all (safeI .r11) then _ else false) = true from h)
    obtain ⟨h1, h⟩ := bif_true h
    exact ⟨⟨h0, linFK_ok hal h1⟩, (kF_eq _ _).symm.trans h⟩
  | .prod s a b o, h => by
    obtain ⟨h1, h⟩ := bif_true (show (bif (bif Nat.beq a 0 then true else linF P n X K (ldOuts (cOf s) K) (ldR s a b)) then _ else false) = true from h)
    rw [kF_eq] at h
    obtain ⟨h2, h⟩ := bif_true h
    rw [kF_eq] at h
    replace h : (bif Nat.beq o 0 then nx (prodK2 s a K) else bif linF P n X (prodK2 s a K) (stOuts (o / 32 + 32) (prodK2 s a K))
      (LanesK.stR.map (rbI (o : Int))) then kF (outKS (prodK2 s a K) (stOuts (o / 32 + 32) (prodK2 s a K))) nx else false) = true := h
    have hl : a ≠ 0 → linChkS P n X K (ldOuts (cOf s) K) (ldR s a b) = some () := fun ha => by
      rw [show Nat.beq a 0 = false from Bool.eq_false_iff.mpr fun h => ha (Nat.beq_eq.mp h)] at h1
      exact linF_ok hal h1
    obtain ⟨a1, a2, a3⟩ := argsF_ok h2
    have hA : ArgsS P.al n 8 (if s then Ys else Y) Yl zs (cOf s) (prodK1 s a K) := ⟨a1, fun i hi => by
      obtain ⟨e1, e2, e3⟩ := a2 i hi
      obtain ⟨e3, e4⟩ := bif_true e3
      exact ⟨e1, e2, of_decide_eq_true e3, of_decide_eq_true e4⟩, a3⟩
    show ((a ≠ 0 → _) ∧ _ ∧ (o ≠ 0 → _)) ∧ nx (if o = 0 then _ else _) = true
    by_cases ho : o = 0
    · rw [Nat.beq_eq.mpr ho] at h
      rw [ite_eq_left ho]
      exact ⟨⟨hl, hA, fun h => absurd ho h⟩, h⟩
    · rw [show Nat.beq o 0 = false from Bool.eq_false_iff.mpr fun h => ho (Nat.beq_eq.mp h)] at h
      obtain ⟨h3, h⟩ := bif_true (show (bif linF P n X _ _ _ then _ else false) = true from h)
      rw [kF_eq] at h
      rw [ite_eq_right ho]
      exact ⟨⟨hl, hA, fun _ => linF_ok hal h3⟩, h⟩

/-- `RunL` by the fast check. -/
theorem RunL.of_fast {P : Par} {n : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS} {l : List BlkL} {K' : List EntS}
    (hal : P.al < 32) (h : seqF P n Ys Y Yl X zs K' l K = true) : RunL P n Ys Y Yl X zs K l K' := by
  induction l generalizing K with
  | nil => exact ⟨trivial, of_decide_eq_true h⟩
  | cons b l ih =>
    obtain ⟨h1, h⟩ := stepF_ok hal (show stepF P n Ys Y Yl X zs K (seqF P n Ys Y Yl X zs K' l) b = true from h)
    exact ⟨⟨h1, (ih h).ok⟩, (ih h).le⟩

end VG.Proof.Fe48.X86_64
