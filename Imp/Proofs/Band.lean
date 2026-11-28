import Imp.Source.Semantics
import Imp.Compiler.Band

-- Range guards keep meaning:
-- every run of c is a run of
-- c.band.

open Arithmetic Boolean Command

-- Outside its range, b has the
-- value span gives.
theorem Boolean.span_eval : ∀ (b : Boolean) {x : String}
    {l h : Nat} {v : Bool} {s : State},
    b.span = some (x, l, h, v) → (s x < l ∨ h < s x) →
    b.eval s = v := by
  intro b
  induction b with
  | tru => intro x l h v s hs; simp [Boolean.span] at hs
  | fal => intro x l h v s hs; simp [Boolean.span] at hs
  | leq a b => intro x l h v s hs; simp [Boolean.span] at hs
  | eq a b =>
    intro x l h v s hs hr
    cases a <;> cases b <;> simp [Boolean.span] at hs
    all_goals
      obtain ⟨h1, h2, h3, h4⟩ := hs
      subst h1 h2 h3 h4
      simp only [Boolean.eval, Arithmetic.eval]
      exact decide_eq_false (by omega)
  | not b ih =>
    intro x l h v s hs hr
    simp only [Boolean.span] at hs
    split at hs
    · rename_i x' l' h' v' he
      simp at hs
      obtain ⟨h1, h2, h3, h4⟩ := hs
      subst h1 h2 h3 h4
      have := ih he hr
      simp [Boolean.eval, this]
    · simp at hs
  | and a b iha ihb =>
    intro x l h v s hs hr
    simp only [Boolean.span] at hs
    split at hs
    · rename_i _ _ x' l' h' ha
      simp at hs
      obtain ⟨h1, h2, h3, h4⟩ := hs
      subst h1 h2 h3 h4
      simp [Boolean.eval, iha ha hr]
    · rename_i _ _ x' l' h' hb _
      simp at hs
      obtain ⟨h1, h2, h3, h4⟩ := hs
      subst h1 h2 h3 h4
      simp [Boolean.eval, ihb hb hr]
    · rename_i _ _ x1 l1 h1 x2 l2 h2 ha hb
      split at hs
      · rename_i hxy
        subst hxy
        simp at hs
        obtain ⟨e1, e2, e3, e4⟩ := hs
        subst e1 e2 e3 e4
        have ra : s x1 < l1 ∨ h1 < s x1 := by omega
        have rb : s x1 < l2 ∨ h2 < s x1 := by omega
        simp [Boolean.eval, iha ha ra, ihb hb rb]
      · simp at hs
    · simp at hs

-- The guarded if runs as the
-- plain one.
theorem Command.exec_guardRange {x : String} {lo hi : Nat}
    {t : Boolean} {p q : Command} {v : Bool} {s s' : State}
    (hsp : t.span = some (x, lo, hi, v))
    (he : Exec (ifte t p q) s s') :
    Exec (guardRange x lo hi t p q (if v then p else q)) s s' := by
  -- Outside the range: W.
  have hw : (s x < lo ∨ hi < s x) →
      Exec (if v then p else q) s s' := by
    intro hr
    have hv := Boolean.span_eval t hsp hr
    cases he with
    | ifTrue _ _ _ _ _ ht h1 =>
      rw [hv] at ht
      subst ht
      simpa using h1
    | ifFalse _ _ _ _ _ hf h2 =>
      rw [hv] at hf
      subst hf
      simpa using h2
  have hin : Exec (ifte (leq (var x) (num hi)) (ifte t p q)
      (if v then p else q)) s s' := by
    by_cases h2 : s x ≤ hi
    · exact Exec.ifTrue _ _ _ _ _
        (by simp [Boolean.eval, Arithmetic.eval, h2]) he
    · exact Exec.ifFalse _ _ _ _ _
        (by simp [Boolean.eval, Arithmetic.eval, h2])
        (hw (by omega))
  unfold Command.guardRange
  split
  · exact hin
  · by_cases h1 : lo ≤ s x
    · exact Exec.ifTrue _ _ _ _ _
        (by simp [Boolean.eval, Arithmetic.eval, h1]) hin
    · exact Exec.ifFalse _ _ _ _ _
        (by simp [Boolean.eval, Arithmetic.eval, h1])
        (hw (by omega))

theorem Command.exec_bandIf (c : Command) (t : Boolean)
    (p q : Command) {s s' : State}
    (he : Exec (ifte t p q) s s') :
    Exec (c.bandIf t p q) s s' := by
  unfold Command.bandIf
  split
  · rename_i x lo hi v hsp
    by_cases hc : (c.up x || c.down x) = true
    · simp only [hc, ↓reduceIte]
      exact Command.exec_guardRange hsp he
    · simp only [hc]
      exact he
  · exact he

theorem Command.exec_bandIn (c : Command) : ∀ (d : Command)
    {s s' : State}, Exec d s s' → Exec (c.bandIn d) s s' := by
  intro d
  induction d with
  | seq a b iha ihb =>
    intro s s' h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (iha h1) (ihb h2)
  | ifte t p q =>
    intro s s' h
    exact Command.exec_bandIf c t p q h
  | skip => intro s s' h; exact h
  | assign => intro s s' h; exact h
  | whil => intro s s' h; exact h

-- Every run of c is a run of
-- c.band.
theorem Command.exec_band {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.band s s' := by
  induction h with
  | skip => exact Exec.skip _
  | assign => exact Exec.assign _ _ _
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    exact Exec.seq _ _ _ _ _ ih1 ih2
  | ifTrue _ _ _ _ _ hb _ ih =>
    exact Exec.ifTrue _ _ _ _ _ hb ih
  | ifFalse _ _ _ _ _ hb _ ih =>
    exact Exec.ifFalse _ _ _ _ _ hb ih
  | whileFalse _ _ _ hb =>
    exact Exec.whileFalse _ _ _ hb
  | whileTrue _ _ _ b c hb _ _ ih1 ih2 =>
    simp only [Command.band] at ih2 ⊢
    exact Exec.whileTrue _ _ _ _ _ hb
      (Command.exec_bandIn _ _ ih1) ih2
