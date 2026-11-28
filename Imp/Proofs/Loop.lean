import Imp.Source.Semantics
import Imp.Compiler.Compile
import Imp.Proofs.Steps
import Imp.Proofs.Facts
import Imp.Proofs.Peel

-- Loops whose body ends in an
-- if: the code with two tests
-- (see Command.loopCode).

-- Facts that hold give values
-- that hold.
theorem Facts.val_some {s : State} (F : List Boolean) (x : String) :
    Facts.Hold F s → ∀ n, Facts.val F x = some n → s x = n := by
  fun_induction Facts.val F x <;> intro h n hx
  · simp at hx
  · cases hx
    have := h _ List.mem_cons_self
    simp only [Boolean.eval, Arithmetic.eval] at this
    exact of_decide_eq_true this
  all_goals
    have hF : Facts.Hold _ s :=
      fun g hg => h g (List.mem_cons_of_mem _ hg)
    solve_by_elim

theorem Facts.val_agree {F : List Boolean} {s : State}
    (h : Facts.Hold F s) : (Facts.val F).Agree s :=
  fun x n hx => Facts.val_some F x h n hx

-- T(F, b) has the value of b
-- where F holds.
theorem Boolean.test_eval {F : List Boolean} {s : State}
    (h : Facts.Hold F s) (b : Boolean) :
    Boolean.eval s (Boolean.test F b) = Boolean.eval s b := by
  unfold Boolean.test
  rw [Boolean.eval_dec h, Boolean.eval_subst_simp
    (Facts.val_agree h)]

-- A run of code placed at offset
-- |P₁| inside a bigger program.
theorem Loop.run
    {p code : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    {pc pc' q q' : Int}
    {st st' : List Nat} {s s' : State}
    (hp : p = P₁ ++ code ++ P₂)
    (hq : q = pc + P₁.length)
    (hq' : q' = pc' + P₁.length)
    (h : Steps code ⟨pc, st, s⟩
      ⟨pc', st', s'⟩) :
    Steps p ⟨q, st, s⟩ ⟨q', st', s'⟩ := by
  subst hp hq hq'
  exact Steps.embed P₁ P₂ h

-- Code A then code B.
theorem Loop.app
    {A B : List MachineInstruction}
    {st : List Nat} {s s1 s2 : State}
    (ha : Steps A ⟨0, st, s⟩
      ⟨A.length, st, s1⟩)
    (hb : Steps B ⟨0, st, s1⟩
      ⟨B.length, st, s2⟩) :
    Steps (A ++ B) ⟨0, st, s⟩
      ⟨(A ++ B).length, st, s2⟩ := by
  refine Steps.trans (Loop.run [] B
    (by simp) (by simp) rfl ha) ?_
  exact Loop.run A [] (by simp) (by simp)
    (by simp <;> omega) hb

-- One jmp step.
theorem Loop.jmp
    {p : List MachineInstruction}
    (A B : List MachineInstruction) (k : Int)
    {q q' : Int} {st : List Nat} {s : State}
    (hp : p = A ++ MachineInstruction.jmp k :: B)
    (hq : q = A.length)
    (hq' : q' = q + k) :
    Steps p ⟨q, st, s⟩ ⟨q', st, s⟩ := by
  subst hp hq hq'
  refine Steps.step _ _ _ _ ?_ (Steps.refl _ _)
  have h : ¬ ((A.length : Int) < 0) := by omega
  simp [step, fetch, offset, h]

-- G(ρ, c) is correct for c,
-- from any σ where the facts
-- ρ hold.
def Command.CodeOK (r : List Boolean) (c : Command) : Prop :=
    ∀ {s s' : State}, Facts.Hold r s → Exec c s s' →
    ∀ st, Steps (c.gen r) ⟨0, st, s⟩
      ⟨(c.gen r).length, st, s'⟩

-- L(ρ, c) is correct for c: if
-- L(ρ, c) = (P, e, X, Y), a run
-- of c (from σ where ρ
-- holds) is a run of P, then of X
-- (e true) or of Y (e false).
def Command.LastOK (r : List Boolean) (c : Command) : Prop :=
    ∀ P e X Y, c.lastIf r = some (P, e, X, Y) →
    ∀ {s s' : State}, Facts.Hold r s → Exec c s s' →
    ∃ s2, (∀ st, Steps P ⟨0, st, s⟩
        ⟨P.length, st, s2⟩) ∧
      ((Boolean.eval s2 e = true ∧
        ∀ st, Steps X ⟨0, st, s2⟩
          ⟨X.length, st, s'⟩) ∨
       (Boolean.eval s2 e = false ∧
        ∀ st, Steps Y ⟨0, st, s2⟩
          ⟨Y.length, st, s'⟩))

theorem Command.lastOK_skip (r : List Boolean) :
    Command.LastOK r .skip := by
  intro P e X Y h
  simp [Command.lastIf] at h

theorem Command.lastOK_assign (r : List Boolean)
    (x : String) (a : Arithmetic) :
    Command.LastOK r (.assign x a) := by
  intro P e X Y h
  simp [Command.lastIf] at h

theorem Command.lastOK_whil (r : List Boolean)
    (b : Boolean) (c : Command) :
    Command.LastOK r (.whil b c) := by
  intro P e X Y h
  simp [Command.lastIf] at h

theorem Command.lastOK_ifte (r : List Boolean)
    (e : Boolean) (x y : Command)
    (hx : x.CodeOK (r ++ e.learn true))
    (hy : y.CodeOK (r ++ e.learn false)) :
    Command.LastOK r (.ifte e x y) := by
  intro P e' X Y h s s' hr hex
  simp only [Command.lastIf] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨s, fun st => by
          simpa using Steps.refl _ _, ?_⟩
        rw [Boolean.test_eval hr]
        cases hex with
        | ifTrue _ _ _ _ _ hb h1 =>
          exact Or.inl ⟨hb, hx (Facts.hold_append hr
            (Boolean.learn_hold e true hb)) h1⟩
        | ifFalse _ _ _ _ _ hb h2 =>
          exact Or.inr ⟨hb, hy (Facts.hold_append hr
            (Boolean.learn_hold e false hb)) h2⟩

theorem Command.lastOK_seq (r : List Boolean)
    (c1 c2 : Command)
    (h1 : c1.CodeOK r) (h1L : c1.LastOK r)
    (h2 : c2.CodeOK (c1.post r))
    (h2L : c2.LastOK (c1.post r)) :
    Command.LastOK r (.seq c1 c2) := by
  intro P e X Y h s s' hr hex
  cases hex with
  | seq _ s1 _ _ _ e1 e2 =>
  have hr1 := Command.hold_post c1 r hr e1
  simp only [Command.lastIf] at h
  cases hq : c2.lastIf (c1.post r) with
  | some q =>
    obtain ⟨P', e', X', Y'⟩ := q
    rw [hq] at h
    simp only [Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨s2, hP, hB⟩ := h2L _ _ _ _ hq hr1 e2
    exact ⟨s2, fun st => Loop.app (h1 hr e1 st) (hP st), hB⟩
  | none =>
    rw [hq] at h
    simp only at h
    split at h
    · cases hl : c1.lastIf r with
      | none => rw [hl] at h; simp at h
      | some q =>
        obtain ⟨P', e', X', Y'⟩ := q
        rw [hl] at h
        simp only [Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨s2, hP, hB⟩ := h1L _ _ _ _ hl hr e1
        refine ⟨s2, hP, ?_⟩
        rcases hB with ⟨he, hX⟩ | ⟨he, hY⟩
        · exact Or.inl ⟨he, fun st =>
            Loop.app (hX st) (h2 hr1 e2 st)⟩
        · exact Or.inr ⟨he, fun st =>
            Loop.app (hY st) (h2 hr1 e2 st)⟩
    · simp at h

-- One pass of the loop code,
-- from the start of P (pc |Bf|)
-- with a body run s → s1:
-- back at |Bf| if b holds in
-- s1, else past the end.
theorem Loop.pass
    {b e : Boolean} {c : Command}
    {Bf P E X Bt1 Y Bt2 : List MachineInstruction}
    {n : Nat}
    (hn1 : Bt1.length = n)
    (hn2 : Bt2.length = n)
    {I : State → Prop}
    (hbody : ∀ {s s1 : State}, I s → Exec c s s1 →
      ∃ s2, (∀ st, Steps P ⟨0, st, s⟩
          ⟨P.length, st, s2⟩) ∧
        ((Boolean.eval s2 e = true ∧
          ∀ st, Steps X ⟨0, st, s2⟩
            ⟨X.length, st, s1⟩) ∨
         (Boolean.eval s2 e = false ∧
          ∀ st, Steps Y ⟨0, st, s2⟩
            ⟨Y.length, st, s1⟩)))
    (hE : ∀ st s, Steps E ⟨0, st, s⟩
      ⟨E.length + (if Boolean.eval s e = false
        then ((X.length : Int) + (n : Int) + 1)
        else 0), st, s⟩)
    (hT1 : ∀ st s, Steps Bt1 ⟨0, st, s⟩
      ⟨Bt1.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n)
        else 0), st, s⟩)
    (hT2 : ∀ st s, Steps Bt2 ⟨0, st, s⟩
      ⟨Bt2.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n + 1 + Y.length + n)
        else 0), st, s⟩)
    {s s1 : State} (hI : I s) (h : Exec c s s1)
    (st : List Nat) :
    Steps (Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      ⟨Bf.length, st, s⟩
      ⟨if Boolean.eval s1 b = true
        then Bf.length
        else (Bf ++ P ++ E ++ X ++ Bt1
          ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
          ++ Y ++ Bt2).length, st, s1⟩ := by
  obtain ⟨s2, hP, hB⟩ := hbody hI h
  -- P
  refine Steps.trans (Loop.run Bf
    (E ++ X ++ Bt1
      ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
      ++ Y ++ Bt2)
    (by simp) (by simp)
    (q' := Bf.length + P.length)
    (by omega) (hP st)) ?_
  have hJ : ∀ {q q' : Int}, q = (Bf ++ P ++ E ++ X ++ Bt1).length →
      q' = q + ((Y.length : Int) + (n : Int) + 1) →
      Steps (Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2) ⟨q, st, s1⟩ ⟨q', st, s1⟩ :=
    fun hq hq' => Loop.jmp (Bf ++ P ++ E ++ X ++ Bt1) (Y ++ Bt2)
      _ (by simp) hq hq'
  rcases hB with ⟨he, hX⟩ | ⟨he, hY⟩
  · -- E falls through, then X
    have hE' := hE st s2
    simp only [he, Bool.true_eq_false, ↓reduceIte,
      Int.add_zero] at hE'
    refine Steps.trans (Loop.run (Bf ++ P)
      (X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      (by simp) (by simp)
      (q' := Bf.length + P.length + E.length)
      (by simp; omega) hE') ?_
    refine Steps.trans (Loop.run (Bf ++ P ++ E)
      (Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      (by simp) (by simp; omega)
      (q' := Bf.length + P.length + E.length
        + X.length)
      (by simp; omega) (hX st)) ?_
    have hT := hT1 st s1
    cases hb : Boolean.eval s1 b
    · -- b false: Bt₁ falls,
      -- J jumps past the end
      simp only [hb, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero] at hT
      refine Steps.trans (Loop.run (Bf ++ P ++ E ++ X)
        ([MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
          ++ Y ++ Bt2)
        (by simp) (by simp; omega)
        (q' := Bf.length + P.length + E.length
          + X.length + n)
        (by simp; omega) hT) ?_
      exact hJ (by simp; omega) (by simp; omega)
    · -- b true: Bt₁ jumps back
      simp only [hb, ↓reduceIte] at hT
      exact Loop.run (Bf ++ P ++ E ++ X)
        ([MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
          ++ Y ++ Bt2)
        (by simp) (by simp; omega)
        (by simp; omega) hT
  · -- E jumps to Y
    have hE' := hE st s2
    simp only [he, ↓reduceIte] at hE'
    refine Steps.trans (Loop.run (Bf ++ P)
      (X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      (by simp) (by simp)
      (q' := Bf.length + P.length + E.length
        + X.length + n + 1)
      (by simp; omega) hE') ?_
    refine Steps.trans (Loop.run (Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)])
      Bt2
      (by simp) (by simp; omega)
      (q' := Bf.length + P.length + E.length
        + X.length + n + 1 + Y.length)
      (by simp; omega) (hY st)) ?_
    have hT := hT2 st s1
    cases hb : Boolean.eval s1 b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero] at hT
      exact Loop.run (Bf ++ P ++ E ++ X ++ Bt1
          ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
          ++ Y) []
        (by simp) (by simp; omega)
        (by simp; omega) hT
    · simp only [hb, ↓reduceIte] at hT
      exact Loop.run (Bf ++ P ++ E ++ X ++ Bt1
          ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
          ++ Y) []
        (by simp) (by simp; omega)
        (by simp; omega) hT

-- The loop from the start of P,
-- after a body run s → s1 and
-- a loop run s1 → s'.
-- Induction on the loop run.
theorem Loop.iter
    {b e : Boolean} {c : Command}
    {Bf P E X Bt1 Y Bt2 : List MachineInstruction}
    {n : Nat}
    (hn1 : Bt1.length = n)
    (hn2 : Bt2.length = n)
    {I : State → Prop}
    (hbody : ∀ {s s1 : State}, I s → Exec c s s1 →
      ∃ s2, (∀ st, Steps P ⟨0, st, s⟩
          ⟨P.length, st, s2⟩) ∧
        ((Boolean.eval s2 e = true ∧
          ∀ st, Steps X ⟨0, st, s2⟩
            ⟨X.length, st, s1⟩) ∨
         (Boolean.eval s2 e = false ∧
          ∀ st, Steps Y ⟨0, st, s2⟩
            ⟨Y.length, st, s1⟩)))
    (hE : ∀ st s, Steps E ⟨0, st, s⟩
      ⟨E.length + (if Boolean.eval s e = false
        then ((X.length : Int) + (n : Int) + 1)
        else 0), st, s⟩)
    (hT1 : ∀ st s, Steps Bt1 ⟨0, st, s⟩
      ⟨Bt1.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n)
        else 0), st, s⟩)
    (hT2 : ∀ st s, Steps Bt2 ⟨0, st, s⟩
      ⟨Bt2.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n + 1 + Y.length + n)
        else 0), st, s⟩)
    (hstep : ∀ {s s1 : State}, I s → Exec c s s1 →
      I s1)
    {s s1 s' : State} (hI : I s) (h1 : Exec c s s1)
    (h2 : Exec (.whil b c) s1 s')
    (st : List Nat) :
    Steps (Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      ⟨Bf.length, st, s⟩
      ⟨(Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2).length, st, s'⟩ := by
  generalize hw : Command.whil b c = w at h2
  induction h2 generalizing s with
  | skip => cases hw
  | assign => cases hw
  | seq => cases hw
  | ifTrue => cases hw
  | ifFalse => cases hw
  | whileFalse s1 b' c' hb =>
    cases hw
    have hp := Loop.pass (Bf := Bf) hn1 hn2 hbody hE hT1 hT2 hI h1 st
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
    exact hp
  | whileTrue s1 s3 s4 b' c' hb h13 _ _ ih =>
    cases hw
    have hp := Loop.pass (Bf := Bf) hn1 hn2 hbody hE hT1 hT2 hI h1 st
    simp only [hb, ↓reduceIte] at hp
    exact Steps.trans hp (ih (hstep hI h1) h13 rfl)

-- The whole loop code.
theorem Loop.correct
    {b e : Boolean} {c : Command}
    {Bf P E X Bt1 Y Bt2 : List MachineInstruction}
    {n : Nat}
    (hn1 : Bt1.length = n)
    (hn2 : Bt2.length = n)
    {I : State → Prop}
    (hbody : ∀ {s s1 : State}, I s → Exec c s s1 →
      ∃ s2, (∀ st, Steps P ⟨0, st, s⟩
          ⟨P.length, st, s2⟩) ∧
        ((Boolean.eval s2 e = true ∧
          ∀ st, Steps X ⟨0, st, s2⟩
            ⟨X.length, st, s1⟩) ∨
         (Boolean.eval s2 e = false ∧
          ∀ st, Steps Y ⟨0, st, s2⟩
            ⟨Y.length, st, s1⟩)))
    (hE : ∀ st s, Steps E ⟨0, st, s⟩
      ⟨E.length + (if Boolean.eval s e = false
        then ((X.length : Int) + (n : Int) + 1)
        else 0), st, s⟩)
    (hT1 : ∀ st s, Steps Bt1 ⟨0, st, s⟩
      ⟨Bt1.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n)
        else 0), st, s⟩)
    (hT2 : ∀ st s, Steps Bt2 ⟨0, st, s⟩
      ⟨Bt2.length + (if Boolean.eval s b = true
        then -((P.length : Int) + E.length
          + X.length + n + 1 + Y.length + n)
        else 0), st, s⟩)
    (hstep : ∀ {s s1 : State}, I s → Exec c s s1 →
      I s1)
    {s s' : State}
    (hBf : ∀ st, Steps Bf ⟨0, st, s⟩
      ⟨Bf.length + (if Boolean.eval s b = false
        then ((P.length : Int) + E.length + X.length + n
          + 1 + Y.length + n)
        else 0), st, s⟩)
    (hI : I s) (h : Exec (.whil b c) s s')
    (st : List Nat) :
    Steps (Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      ⟨0, st, s⟩
      ⟨(Bf ++ P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2).length, st, s'⟩ := by
  have hB := hBf st
  cases h with
  | whileFalse _ _ _ hb =>
    simp only [hb, ↓reduceIte] at hB
    exact Loop.run [] (P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      (by simp) (by simp)
      (by simp; omega) hB
  | whileTrue _ s1 _ _ _ hb h1 h2 =>
    simp only [hb, Bool.true_eq_false, ↓reduceIte,
      Int.add_zero] at hB
    refine Steps.trans (Loop.run [] (P ++ E ++ X ++ Bt1
        ++ [MachineInstruction.jmp ((Y.length : Int) + (n : Int) + 1)]
        ++ Y ++ Bt2)
      (by simp) (by simp)
      (q' := Bf.length) (by simp) hB) ?_
    exact Loop.iter hn1 hn2 hbody hE hT1 hT2 hstep hI h1 h2 st

-- The plain loop code
--   Bf ++ Cb ++ Bt,
-- from the test Bt (pc
-- |Bf| + |Cb|) in s1, with a
-- loop run s1 → s'.
-- Induction on the loop run.
theorem Loop.test
    {b : Boolean} {c : Command}
    {Bf Cb Bt : List MachineInstruction}
    {n : Nat} (hn : Bt.length = n)
    {I : State → Prop}
    (hbody : ∀ {s s1 : State}, I s → Exec c s s1 →
      ∀ st, Steps Cb ⟨0, st, s⟩
        ⟨Cb.length, st, s1⟩)
    (hT : ∀ st s, Steps Bt ⟨0, st, s⟩
      ⟨Bt.length + (if Boolean.eval s b = true
        then -((Cb.length : Int) + n)
        else 0), st, s⟩)
    (hstep : ∀ {s s1 : State}, I s → Exec c s s1 →
      I s1)
    {s1 s' : State} (hI : I s1)
    (h : Exec (.whil b c) s1 s')
    (st : List Nat) :
    Steps (Bf ++ Cb ++ Bt)
      ⟨Bf.length + Cb.length, st, s1⟩
      ⟨(Bf ++ Cb ++ Bt).length, st, s'⟩ := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | skip => cases hw
  | assign => cases hw
  | seq => cases hw
  | ifTrue => cases hw
  | ifFalse => cases hw
  | whileFalse s b' c' hb =>
    cases hw
    have hB := hT st s
    simp only [hb, Bool.false_eq_true, ↓reduceIte,
      Int.add_zero] at hB
    exact Loop.run (Bf ++ Cb) [] (by simp) (by simp)
      (by simp; omega) hB
  | whileTrue s s2 s3 b' c' hb h1 _ _ ih =>
    cases hw
    have hB := hT st s
    simp only [hb, ↓reduceIte] at hB
    refine Steps.trans (Loop.run (Bf ++ Cb) []
      (by simp) (by simp)
      (q' := Bf.length) (by simp; omega) hB) ?_
    refine Steps.trans (Loop.run Bf Bt
      (by simp) (by simp)
      (q' := Bf.length + Cb.length) (by omega)
      (hbody hI h1 st)) ?_
    exact ih (hstep hI h1) rfl

-- The whole plain loop code.
theorem Loop.simple
    {b : Boolean} {c : Command}
    {Bf Cb Bt : List MachineInstruction}
    {n : Nat} (hn : Bt.length = n)
    {I : State → Prop}
    (hbody : ∀ {s s1 : State}, I s → Exec c s s1 →
      ∀ st, Steps Cb ⟨0, st, s⟩
        ⟨Cb.length, st, s1⟩)
    (hT : ∀ st s, Steps Bt ⟨0, st, s⟩
      ⟨Bt.length + (if Boolean.eval s b = true
        then -((Cb.length : Int) + n)
        else 0), st, s⟩)
    (hstep : ∀ {s s1 : State}, I s → Exec c s s1 →
      I s1)
    {s s' : State}
    (hBf : ∀ st, Steps Bf ⟨0, st, s⟩
      ⟨Bf.length + (if Boolean.eval s b = false
        then (Cb.length : Int) + n
        else 0), st, s⟩)
    (hI : I s) (h : Exec (.whil b c) s s')
    (st : List Nat) :
    Steps (Bf ++ Cb ++ Bt)
      ⟨0, st, s⟩
      ⟨(Bf ++ Cb ++ Bt).length, st, s'⟩ := by
  have hB := hBf st
  cases h with
  | whileFalse _ _ _ hb =>
    simp only [hb, ↓reduceIte] at hB
    exact Loop.run [] (Cb ++ Bt) (by simp) (by simp)
      (by simp; omega) hB
  | whileTrue _ s1 _ _ _ hb h1 h2 =>
    simp only [hb, Bool.true_eq_false, ↓reduceIte,
      Int.add_zero] at hB
    refine Steps.trans (Loop.run [] (Cb ++ Bt)
      (by simp) (by simp)
      (q' := Bf.length) (by simp) hB) ?_
    refine Steps.trans (Loop.run Bf Bt
      (by simp) (by simp)
      (q' := Bf.length + Cb.length) (by omega)
      (hbody hI h1 st)) ?_
    exact Loop.test hn hbody hT hstep
      (hstep hI h1) h2 st
