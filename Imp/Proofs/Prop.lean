import Imp.Source.Semantics
import Imp.Compiler.Prop
import Imp.Proofs.Peel

-- Constant propagation is
-- sound.

-- σ agrees with ρ: Env.Agree,
-- from Proofs/Peel.lean.

theorem Env.agree_empty (s : State) :
    Env.empty.Agree s := by
  intro x n h
  simp [Env.empty] at h

-- Pa(ρ, a) has the value of a.
theorem Arithmetic.pe_eval
    {e : Env} {s : State} (h : e.Agree s)
    (a : Arithmetic) :
    Arithmetic.eval s (a.pe e) =
      Arithmetic.eval s a := by
  induction a with
  | num n => rfl
  | var x =>
    simp only [Arithmetic.pe]
    cases hx : e x with
    | none => rfl
    | some n =>
      simp [Arithmetic.eval, h x n hx]
  | add a b iha ihb =>
    simp only [Arithmetic.pe]
    split <;> simp_all [Arithmetic.eval]
  | sub a b iha ihb =>
    simp only [Arithmetic.pe]
    split <;> simp_all [Arithmetic.eval]
  | mul a b iha ihb =>
    simp only [Arithmetic.pe]
    split <;> simp_all [Arithmetic.eval]

-- Pb(ρ, b) has the value of b.
theorem Boolean.pe_eval
    {e : Env} {s : State} (h : e.Agree s)
    (b : Boolean) :
    Boolean.eval s (b.pe e) =
      Boolean.eval s b := by
  induction b with
  | tru => rfl
  | fal => rfl
  | eq a b =>
    have ha := Arithmetic.pe_eval h a
    have hb := Arithmetic.pe_eval h b
    simp only [Boolean.pe]
    split
    · rename_i x y hx hy
      rw [hx] at ha
      rw [hy] at hb
      simp only [Arithmetic.eval] at ha hb
      split <;> simp_all [Boolean.eval]
    · simp [Boolean.eval, ha, hb]
  | leq a b =>
    have ha := Arithmetic.pe_eval h a
    have hb := Arithmetic.pe_eval h b
    simp only [Boolean.pe]
    split
    · rename_i x y hx hy
      rw [hx] at ha
      rw [hy] at hb
      simp only [Arithmetic.eval] at ha hb
      split <;> simp_all [Boolean.eval]
    · simp [Boolean.eval, ha, hb]
  | not a ih =>
    simp only [Boolean.pe]
    split <;> rename_i hx <;>
      simp_all [Boolean.eval]
  | and a b iha ihb =>
    simp only [Boolean.pe]
    split <;> rename_i hx hy <;>
      simp_all [Boolean.eval]

-- A run of c leaves alone every
-- variable c does not write.
theorem Exec.frame
    {c : Command} {s s' : State}
    (h : Exec c s s') (x : String)
    (hx : c.assigns x = false) :
    s' x = s x := by
  induction h with
  | skip => rfl
  | assign s y a =>
    simp [Command.assigns] at hx
    simp [State.set]
    intro h
    exact absurd h.symm hx
  | seq s s1 s2 c1 c2 _ _ ih1 ih2 =>
    simp [Command.assigns] at hx
    rw [ih2 hx.2, ih1 hx.1]
  | ifTrue s s' b c1 c2 _ _ ih =>
    simp [Command.assigns] at hx
    exact ih hx.1
  | ifFalse s s' b c1 c2 _ _ ih =>
    simp [Command.assigns] at hx
    exact ih hx.2
  | whileFalse => rfl
  | whileTrue s s1 s2 b c _ _ _ ih1 ih2 =>
    rw [ih2 hx, ih1 (by simpa [Command.assigns] using hx)]

-- Dropping keeps agreement.
theorem Env.agree_drop
    {e : Env} {s : State} (h : e.Agree s)
    (c : Command) :
    (e.drop c).Agree s := by
  intro x n hx
  simp only [Env.drop] at hx
  split at hx
  · simp at hx
  · exact h x n hx

-- ρ without what c writes keeps
-- holding across runs of c.
theorem Env.agree_drop_run
    {e : Env} {c : Command} {s s' : State}
    (h : (e.drop c).Agree s)
    (hc : Exec c s s') :
    (e.drop c).Agree s' := by
  intro x n hx
  have hx' := hx
  simp only [Env.drop] at hx'
  split at hx'
  · simp at hx'
  · rename_i ha
    rw [Exec.frame hc x (by simpa using ha)]
    exact h x n hx

-- The same for one run of a
-- loop body.
theorem Env.agree_drop_body
    {e : Env} {b : Boolean} {c : Command}
    {s s' : State}
    (h : (e.drop (.whil b c)).Agree s)
    (hc : Exec c s s') :
    (e.drop (.whil b c)).Agree s' := by
  intro x n hx
  have hx' := hx
  simp only [Env.drop] at hx'
  split at hx'
  · simp at hx'
  · rename_i ha
    rw [Exec.frame hc x
      (by simpa [Command.assigns] using ha)]
    exact h x n hx

-- Post(ρ, c) holds after c.
theorem Command.after_agree
    {c : Command} {s s' : State}
    (h : Exec c s s') :
    ∀ {e : Env}, e.Agree s →
      (c.after e).Agree s' := by
  induction h with
  | skip => intro e he; exact he
  | assign s x a =>
    intro e he y n hy
    have hv := Arithmetic.pe_eval he a
    simp only [State.set]
    cases hm : a.pe e with
    | num m =>
      simp only [Command.after, hm, Env.put] at hy
      rw [hm] at hv
      simp only [Arithmetic.eval] at hv
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte] at hy ⊢
        cases hy
        exact hv.symm
      · simp only [hyx, ↓reduceIte] at hy ⊢
        exact he y n hy
    | _ =>
      all_goals
        simp only [Command.after, hm, Env.unset] at hy
        by_cases hyx : y = x
        · simp [hyx] at hy
        · simp only [hyx, ↓reduceIte] at hy ⊢
          exact he y n hy
  | seq s s1 s2 c1 c2 _ _ ih1 ih2 =>
    intro e he
    exact ih2 (ih1 he)
  | ifTrue s s' b c1 c2 _ hc ih =>
    intro e he y n hy
    simp only [Command.after, Env.meet] at hy
    split at hy
    case isFalse ha =>
      rw [Exec.frame hc y
        (by simp_all [Command.assigns])]
      exact he y n hy
    split at hy
    · rename_i m hm
      split at hy
      · cases hy
        exact ih he y _ hm
      · simp at hy
    · simp at hy
  | ifFalse s s' b c1 c2 _ hc ih =>
    intro e he y n hy
    simp only [Command.after, Env.meet] at hy
    split at hy
    case isFalse ha =>
      rw [Exec.frame hc y
        (by simp_all [Command.assigns])]
      exact he y n hy
    split at hy
    · split at hy
      · rename_i heq
        cases hy
        exact ih he y _ heq
      · simp at hy
    · simp at hy
  | whileFalse s b c hb =>
    intro e he
    exact Env.agree_drop_run (Env.agree_drop he _)
      (Exec.whileFalse s b c hb)
  | whileTrue s s1 s2 b c hb h1 h2 _ _ =>
    intro e he
    exact Env.agree_drop_run (Env.agree_drop he _)
      (Exec.whileTrue s s1 s2 b c hb h1 h2)
