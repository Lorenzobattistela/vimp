import Imp.Source.Semantics
import Imp.Compiler.Peel
import Imp.Proofs.Simp

-- Constant propagation and loop
-- peeling keep meaning: every
-- run of c is a run of
-- c.cprop.

-- s holds every value E knows.
def Env.Agree (E : Env) (s : State) : Prop :=
    ∀ x n, E x = some n → s x = n

theorem Arithmetic.eval_subst {E : Env} {s : State}
    (h : E.Agree s) (a : Arithmetic) :
    (a.subst E).eval s = a.eval s := by
  induction a with
  | num n => rfl
  | var x =>
    simp only [Arithmetic.subst]
    split
    · rename_i n hx
      simp [Arithmetic.eval, h x n hx]
    · rfl
  | add a b iha ihb =>
    simp [Arithmetic.subst, Arithmetic.eval, iha, ihb]
  | sub a b iha ihb =>
    simp [Arithmetic.subst, Arithmetic.eval, iha, ihb]
  | mul a b iha ihb =>
    simp [Arithmetic.subst, Arithmetic.eval, iha, ihb]

theorem Boolean.eval_subst {E : Env} {s : State}
    (h : E.Agree s) (b : Boolean) :
    (b.subst E).eval s = b.eval s := by
  induction b with
  | tru => rfl
  | fal => rfl
  | eq a b =>
    simp [Boolean.subst, Boolean.eval,
      Arithmetic.eval_subst h]
  | leq a b =>
    simp [Boolean.subst, Boolean.eval,
      Arithmetic.eval_subst h]
  | not b ih =>
    simp [Boolean.subst, Boolean.eval, ih]
  | and a b iha ihb =>
    simp [Boolean.subst, Boolean.eval, iha, ihb]

-- The condition as compiled.
theorem Boolean.eval_subst_simp {E : Env} {s : State}
    (h : E.Agree s) (b : Boolean) :
    ((b.subst E).simp).eval s = b.eval s := by
  rw [Boolean.eval_simp, Boolean.eval_subst h]

theorem Arithmetic.val?_eval {a : Arithmetic} {n : Nat}
    (h : a.val? = some n) (s : State) :
    a.eval s = n := by
  cases a <;> simp_all [Arithmetic.val?, Arithmetic.eval]

-- A run never changes what c
-- does not write.
theorem Command.exec_frame {c : Command} {s s' : State}
    (h : Exec c s s') (y : String) (hy : c.writes y = false) :
    s' y = s y := by
  induction h with
  | skip => rfl
  | assign s x a =>
    simp only [Command.writes, beq_eq_false_iff_ne] at hy
    simp [State.set, hy]
  | seq s s1 s2 c1 c2 _ _ ih1 ih2 =>
    simp only [Command.writes, Bool.or_eq_false_iff] at hy
    rw [ih2 hy.2, ih1 hy.1]
  | ifTrue s s' b c1 c2 _ _ ih =>
    simp only [Command.writes, Bool.or_eq_false_iff] at hy
    exact ih hy.1
  | ifFalse s s' b c1 c2 _ _ ih =>
    simp only [Command.writes, Bool.or_eq_false_iff] at hy
    exact ih hy.2
  | whileFalse => rfl
  | whileTrue s s1 s2 b c _ _ _ ih1 ih2 =>
    rw [ih2 hy, ih1 hy]

theorem Env.agree_kill {E : Env} {s : State} (c : Command)
    (h : E.Agree s) : (E.kill c).Agree s := by
  intro x n hx
  simp only [Env.kill] at hx
  split at hx
  · simp at hx
  · exact h x n hx

-- What E.kill c knows survives
-- a run of c.
theorem Env.agree_kill_exec {E : Env} {c : Command}
    {s s' : State} (hs : (E.kill c).Agree s)
    (h : Exec c s s') : (E.kill c).Agree s' := by
  intro x n hx
  have hx' := hx
  simp only [Env.kill] at hx'
  split at hx'
  · simp at hx'
  · rename_i hw
    rw [Command.exec_frame h x (by simpa using hw)]
    exact hs x n hx

theorem Env.agree_merge {E1 E2 : Env} {s : State}
    (h : E1.Agree s ∨ E2.Agree s) :
    (E1.merge E2).Agree s := by
  intro x n hx
  simp only [Env.merge] at hx
  split at hx
  · rename_i he
    rcases h with h | h
    · exact h x n hx
    · exact h x n (he ▸ hx)
  · simp at hx

-- Peeling keeps every run.
theorem Command.exec_peel (c : Command) :
    ∀ (E : Env) {s s' : State}, Exec c s s' → E.Agree s →
      Exec (c.peel E).1 s s' ∧ (c.peel E).2.Agree s' := by
  induction c with
  | skip =>
    intro E s s' h hE
    cases h
    exact ⟨Exec.skip _, hE⟩
  | assign x a =>
    intro E s s' h hE
    cases h
    simp only [Command.peel]
    have hv : ((a.subst E).fold).eval s = a.eval s := by
      rw [Arithmetic.fold_eval, Arithmetic.eval_subst hE]
    refine ⟨?_, ?_⟩
    · have h := Exec.assign s x ((a.subst E).fold)
      rw [hv] at h
      exact h
    · intro y n hy
      simp only [Env.set] at hy
      split at hy
      · rename_i hyx
        subst hyx
        simp only [State.set]
        rw [← hv]
        exact Arithmetic.val?_eval hy s
      · rename_i hyx
        simp only [State.set, hyx]
        exact hE y n hy
  | seq c1 c2 ih1 ih2 =>
    intro E s s' h hE
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      have r1 := ih1 E h1 hE
      have r2 := ih2 _ h2 r1.2
      exact ⟨Exec.seq _ _ _ _ _ r1.1 r2.1, r2.2⟩
  | ifte b c1 c2 ih1 ih2 =>
    intro E s s' h hE
    have hb := Boolean.eval_subst_simp hE b
    simp only [Command.peel]
    split
    · rename_i heq
      rw [heq] at hb
      cases h with
      | ifTrue _ _ _ _ _ _ h1 => exact ih1 E h1 hE
      | ifFalse _ _ _ _ _ hf _ =>
        simp [Boolean.eval] at hb
        simp_all
    · rename_i heq
      rw [heq] at hb
      cases h with
      | ifTrue _ _ _ _ _ ht _ =>
        simp [Boolean.eval] at hb
        simp_all
      | ifFalse _ _ _ _ _ _ h2 => exact ih2 E h2 hE
    · cases h with
      | ifTrue _ _ _ _ _ ht h1 =>
        have r := ih1 E h1 hE
        exact ⟨Exec.ifTrue _ _ _ _ _ (hb.trans ht) r.1,
          Env.agree_merge (Or.inl r.2)⟩
      | ifFalse _ _ _ _ _ hf h2 =>
        have r := ih2 E h2 hE
        exact ⟨Exec.ifFalse _ _ _ _ _ (hb.trans hf) r.1,
          Env.agree_merge (Or.inr r.2)⟩
  | whil b c ih =>
    intro E s s' h hE
    -- The loop with K = E.kill c.
    have hloop : ∀ {s s' : State}, Exec (.whil b c) s s' →
        (E.kill c).Agree s →
        Exec (.whil ((b.subst (E.kill c)).simp)
          (c.peel (E.kill c)).1) s s' := by
      intro s s' h
      generalize hw : Command.whil b c = w at h
      induction h with
      | skip => cases hw
      | assign => cases hw
      | seq => cases hw
      | ifTrue => cases hw
      | ifFalse => cases hw
      | whileFalse s b' c' hf =>
        cases hw
        intro hK
        exact Exec.whileFalse _ _ _
          ((Boolean.eval_subst_simp hK b).trans hf)
      | whileTrue s s1 s2 b' c' ht h1 _ _ ih2 =>
        cases hw
        intro hK
        exact Exec.whileTrue _ _ _ _ _
          ((Boolean.eval_subst_simp hK b).trans ht)
          (ih _ h1 hK).1
          (ih2 rfl (Env.agree_kill_exec hK h1))
    have hK := Env.agree_kill c hE
    have hend : (E.kill c).Agree s' := by
      intro x n hx
      have hx' := hx
      simp only [Env.kill] at hx'
      split at hx'
      · simp at hx'
      · rename_i hw
        have hw' : (Command.whil b c).writes x = false := by
          simpa [Command.writes] using hw
        rw [Command.exec_frame h x hw']
        exact hK x n hx
    simp only [Command.peel]
    split
    · exact ⟨hloop h hK, hend⟩
    · refine ⟨?_, hend⟩
      cases h with
      | whileFalse _ _ _ hf =>
        exact Exec.ifFalse _ _ _ _ _
          ((Boolean.eval_subst_simp hE b).trans hf)
          (Exec.skip _)
      | whileTrue _ s1 _ _ _ ht h1 h2 =>
        exact Exec.ifTrue _ _ _ _ _
          ((Boolean.eval_subst_simp hE b).trans ht)
          (Exec.seq _ _ _ _ _ (ih E h1 hE).1
            (hloop h2 (Env.agree_kill_exec hK h1)))

-- Every run of c is a run of
-- c.cprop.
theorem Command.exec_cprop {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.cprop s s' :=
  (Command.exec_peel c _ h (by intro x n hx; simp at hx)).1
