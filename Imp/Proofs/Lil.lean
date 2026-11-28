import Imp.Source.Semantics
import Imp.Compiler.Lil

-- Loops in a loop keep every
-- run.

open Arithmetic Boolean Command

theorem Boolean.fuse_eval {b t f : Boolean} (h : b.fuse t = some f)
    (s : State) :
    f.eval s = (b.eval s && t.eval s) := by
  unfold Boolean.fuse at h
  split at h
  · split at h
    · rename_i a b' c d hc
      cases h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Boolean.eval] <;>
        by_cases h1 : a.eval s = b'.eval s <;>
        by_cases h2 : a.eval s ≤ b'.eval s <;>
        by_cases h3 : b'.eval s ≤ a.eval s <;>
        simp [h1, h2, h3] <;> omega
    · simp at h
  · split at h
    · rename_i a b' c d hc
      cases h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Boolean.eval] <;>
        by_cases h1 : a.eval s = b'.eval s <;>
        by_cases h2 : a.eval s ≤ b'.eval s <;>
        by_cases h3 : b'.eval s ≤ a.eval s <;>
        simp [h1, h2, h3] <;> omega
    · simp at h
  · simp at h

-- The three ways to be inside
-- the new loop: at its test,
-- at the first inner loop, at
-- the second.
theorem Command.exec_lil_loop {b t b1 b2 : Boolean} {p q : Command}
    (h1 : ∀ s, b1.eval s = (b.eval s && t.eval s))
    (h2 : ∀ s, b2.eval s = (b.eval s && !t.eval s))
    {s s' : State} (h : Exec (.whil b (.ifte t p q)) s s') :
    Exec (.whil b (.seq (.whil b1 p) (.whil b2 q))) s s' ∧
    Exec (.seq (.seq (.whil b1 p) (.whil b2 q))
      (.whil b (.seq (.whil b1 p) (.whil b2 q)))) s s' ∧
    Exec (.seq (.whil b2 q)
      (.whil b (.seq (.whil b1 p) (.whil b2 q)))) s s' := by
  generalize hw : Command.whil b (.ifte t p q) = w at h
  induction h with
  | whileFalse s _ _ hb =>
    cases hw
    have e1 : b1.eval s = false := by rw [h1, hb]; rfl
    have e2 : b2.eval s = false := by rw [h2, hb]; rfl
    refine ⟨Exec.whileFalse _ _ _ hb, ?_, ?_⟩
    · exact Exec.seq _ _ _ _ _
        (Exec.seq _ _ _ _ _ (Exec.whileFalse _ _ _ e1)
          (Exec.whileFalse _ _ _ e2))
        (Exec.whileFalse _ _ _ hb)
    · exact Exec.seq _ _ _ _ _ (Exec.whileFalse _ _ _ e2)
        (Exec.whileFalse _ _ _ hb)
  | whileTrue s s1 s2 _ _ hb hc _ _ ih =>
    cases hw
    obtain ⟨_, ih2, ih3⟩ := ih rfl
    cases hc with
    | ifTrue _ _ _ _ _ ht hp =>
      have e1 : b1.eval s = true := by rw [h1, hb, ht]; rfl
      have e2 : b2.eval s = false := by rw [h2, hb, ht]; rfl
      have A : Exec (.seq (.seq (.whil b1 p) (.whil b2 q))
          (.whil b (.seq (.whil b1 p) (.whil b2 q)))) s s2 := by
        cases ih2 with
        | seq _ m _ _ _ hm hT =>
          cases hm with
          | seq _ m1 _ _ _ hl1 hl2 =>
            exact Exec.seq _ _ _ _ _
              (Exec.seq _ _ _ _ _
                (Exec.whileTrue _ _ _ _ _ e1 hp hl1) hl2) hT
      have T : Exec (.whil b (.seq (.whil b1 p) (.whil b2 q))) s s2 := by
        cases A with
        | seq _ m _ _ _ hm hT => exact Exec.whileTrue _ _ _ _ _ hb hm hT
      exact ⟨T, A, Exec.seq _ _ _ _ _ (Exec.whileFalse _ _ _ e2) T⟩
    | ifFalse _ _ _ _ _ hf hq =>
      have e1 : b1.eval s = false := by rw [h1, hb, hf]; rfl
      have e2 : b2.eval s = true := by rw [h2, hb, hf]; rfl
      have B : Exec (.seq (.whil b2 q)
          (.whil b (.seq (.whil b1 p) (.whil b2 q)))) s s2 := by
        cases ih3 with
        | seq _ m _ _ _ hl2 hT =>
          exact Exec.seq _ _ _ _ _
            (Exec.whileTrue _ _ _ _ _ e2 hq hl2) hT
      have A : Exec (.seq (.seq (.whil b1 p) (.whil b2 q))
          (.whil b (.seq (.whil b1 p) (.whil b2 q)))) s s2 := by
        cases B with
        | seq _ m _ _ _ hl2 hT =>
          exact Exec.seq _ _ _ _ _
            (Exec.seq _ _ _ _ _ (Exec.whileFalse _ _ _ e1) hl2) hT
      have T : Exec (.whil b (.seq (.whil b1 p) (.whil b2 q))) s s2 := by
        cases A with
        | seq _ m _ _ _ hm hT => exact Exec.whileTrue _ _ _ _ _ hb hm hT
      exact ⟨T, A, B⟩
  | _ => cases hw

-- Rewriting a loop body.
theorem Command.exec_while_body' {b : Boolean} {c c' : Command}
    (hc : ∀ {s s'}, Exec c s s' → Exec c' s s')
    {s s' : State} (h : Exec (.whil b c) s s') :
    Exec (.whil b c') s s' := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse _ _ _ hb => cases hw; exact Exec.whileFalse _ _ _ hb
  | whileTrue _ _ _ _ _ hb h1 _ _ ih2 =>
    cases hw
    exact Exec.whileTrue _ _ _ _ _ hb (hc h1) (ih2 rfl)
  | _ => cases hw

-- Every run of c is a run of
-- c.lil.
theorem Command.exec_lil (c : Command) :
    ∀ {s s' : State}, Exec c s s' → Exec c.lil s s' := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro s s' h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih1 h1) (ih2 h2)
  | ifte b c1 c2 ih1 ih2 =>
    intro s s' h
    cases h with
    | ifTrue _ _ _ _ _ ht hx => exact Exec.ifTrue _ _ _ _ _ ht (ih1 hx)
    | ifFalse _ _ _ _ _ hf hy => exact Exec.ifFalse _ _ _ _ _ hf (ih2 hy)
  | whil b c ih =>
    intro s s' h
    have h' := Command.exec_while_body' ih h
    simp only [Command.lil]
    split
    · rename_i t p q hcl
      rw [hcl] at h'
      split
      · rename_i b1 b2 hf1 hf2
        refine (Command.exec_lil_loop (fun s => Boolean.fuse_eval hf1 s)
          (fun s => ?_) h').1
        rw [Boolean.fuse_eval hf2 s]
        simp [Boolean.eval]
      · exact h'
    · rename_i hne
      exact h'
  | skip => intro s s' h; exact h
  | assign => intro s s' h; exact h
